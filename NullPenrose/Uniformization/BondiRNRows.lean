module

public import NullPenrose.Uniformization.BondiRNBasis

/-!
# Coframe reconstruction on a subcritical comparison generator

A vanishing moment determines the intercept. The two normalized pairs
then recover the entire screen coframe. Conversely the explicit rows
give a globally continuous first jet, the comparison Jacobi equations
off the cuts and the required intercept.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix

variable {θ : Voltage} {a d r s : ℝ} {H : M2}

/-- The two connecting-field rows at fixed areal radius. -/
def frame (θ : Voltage) (a d : ℝ) (H : M2) (r : ℝ) : M2 :=
  Matrix.of ![
    g θ a (d^2) r • ((1:M2) 0 - sensitivity θ a (d^2) r • H 0),
    r • (Cangle θ a (d^2) r • (1:M2) 1 - Sangle θ a (d^2) r • H 1)]

lemma frame_first (j : Fin 2) :
    frame θ a d H r 0 j =
      g θ a (d^2) r * ((1:M2) 0 j - sensitivity θ a (d^2) r * H 0 j) := rfl

lemma frame_second (j : Fin 2) :
    frame θ a d H r 1 j =
      r * (Cangle θ a (d^2) r * (1:M2) 1 j - Sangle θ a (d^2) r * H 1 j) := rfl

/-- Linear combinations with prescribed asymptotic data. -/
def Basis.mode {q : ℝ → ℝ} {c : ℝ} (B : Basis q c) (x y : ℝ) : Solution q where
  val t := B.U.val t * x - B.V.val t * y
  vel t := B.U.vel t * x - B.V.vel t * y
  first t ht := ((B.U.first t ht).mul_const x).sub ((B.V.first t ht).mul_const y)
  second t ht := (((B.U.second t ht).mul_const x).sub
    ((B.V.second t ht).mul_const y)).congr_deriv (by ring)

lemma Basis.mode_tends {q : ℝ → ℝ} {c : ℝ} (B : Basis q c) (x y : ℝ) :
    Tendsto (fun t => (B.mode x y).val t - t * x) atTop (𝓝 (c * x - y)) := by
  have h := (B.growing.mul_const x).sub (B.bounded.mul_const y)
  rw [one_mul] at h
  refine h.congr' (.of_forall fun t => ?_)
  dsimp only [mode]
  ring

variable (N : Beam)

/-- The transverse potential after the electromagnetic square
vanishes. -/
lemma tidal_second : tidalRow N 1 = crossTide N.θ N.a (N.d^2) := by
  funext t
  rw [crossTide_eq]
  rfl

lemma row_basis (i : Fin 2) :
    ∃ B : Basis (tidalRow N i) N.c, ∀ j t,
      (B.mode ((1:M2) i j) (N.H i j)).val t = frame N.θ N.a N.d N.H (N.r t) i j := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · refine ⟨longitudinal (y := N.d^2) N.h,fun j t => ?_⟩
    rw [frame_first]
    simp only [Basis.mode,longitudinal,Beam.r,Beam.y,gY]
    ring
  rw [tidal_second]
  refine ⟨transverse N.h,fun j t => ?_⟩
  rw [frame_second]
  simp only [Basis.mode,transverse,angularGrow,angularBound,Beam.r,Beam.y]
  ring

/-- The full coframe is fixed, including the zero-impact directions. -/
def Reconstructed : Prop := ∀ s ≥ 0, N.M s = frame N.θ N.a N.d N.H (N.r s)

theorem reconstruct (hp : Polarized N) (hj : N.MatchedJacobi) (hm : N.moment = 0) :
    Reconstructed N := by
  have hi := (intercept_iff N hj).mp hm
  intro s hs
  ext i j
  obtain ⟨B,hB⟩ := row_basis N i
  obtain ⟨Y⟩ := piecewise N hp hj i j
  have he := B.recover Y (N.X.M_asym i j) hs
  rw [hi,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at he
  rw [he,← hB]
  dsimp only [Basis.mode]
  ring

theorem intercept_reconstructed (hr : Reconstructed N) :
    N.X.intercept = N.c • (1:M2) - N.H := by
  ext i j
  obtain ⟨B,hB⟩ := row_basis N i
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  refine tendsto_nhds_unique (N.X.M_asym i j) ((B.mode_tends _ _).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hB,← hr t ht]
  rfl

/-- The explicit fields solve the Jacobi system with no jumps.
No second jet of the prescribed data is used at a cut. -/
theorem matched_reconstructed (hp : Polarized N) (hr : Reconstructed N) :
    N.MatchedJacobi := by
  choose B hB using row_basis N
  let Y (i j : Fin 2) := (B i).mode ((1:M2) i j) (N.H i j)
  have hy (i j : Fin 2) (t : ℝ) (ht : 0 ≤ t) : (Y i j).val t = N.M t i j := by
    rw [hr t ht]
    exact hB i j t
  have hv (i j : Fin 2) (t : ℝ) (ht : 0 < t) (hn : t ∉ N.X.cuts) :
      N.Dm t i j = (Y i j).vel t := by
    refine (N.M_diff ht hn i j).unique (((Y i j).first t ht.le).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (hy i j s hs.le).symm
  refine ⟨⟨fun t => Matrix.of fun i j => (Y i j).vel t, fun i j => (Y i j).cont',
    fun t ht hn => Matrix.ext fun i j => hv i j t ht hn⟩,?_⟩
  intro t ht hn i j
  rw [forcing_row N hp ht hn i j,← hy i j t ht.le]
  refine ((Y i j).second t ht.le).congr_of_eventuallyEq ?_
  filter_upwards [N.domain_open.mem_nhds (show t ∈ N.Domain from ⟨ht,hn⟩)] with s hs
  exact hv i j s hs.1 hs.2

theorem reconstructed_iff (hp : Polarized N) :
    Reconstructed N ↔ N.moment = 0 ∧ N.MatchedJacobi := by
  constructor
  · intro h
    have hj := matched_reconstructed N hp h
    exact ⟨(intercept_iff N hj).mpr (intercept_reconstructed N h),hj⟩
  exact fun h => reconstruct N hp h.2 h.1

lemma frame_positive (hr : Reconstructed N) (hs : 0 ≤ s) :
    0 < (frame N.θ N.a N.d N.H (N.r s)).det := by
  rw [← hr s hs, N.M_det]
  exact N.ρ_pos hs

end Exterior

end NullPenrose.ShearedFit.RN
