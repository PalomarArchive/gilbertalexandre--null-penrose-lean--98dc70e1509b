module

public import NullPenrose.ShearedComplete.D3Jacobi

/-!
# Jacobi fields with data at null infinity

A normalized fundamental pair determines every scalar solution,
including solutions crossing finitely many interfaces. The linear
asymptote fixes the two Wronskians. This avoids a tail uniqueness
argument for the Jacobi equation.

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

/-- The two slots are value and derivative in affine parameter. -/
structure Solution (q : ℝ → ℝ) where
  val : ℝ → ℝ
  vel : ℝ → ℝ
  first : ∀ s ≥ 0, HasDerivAt val (vel s) s
  second : ∀ s ≥ 0, HasDerivAt vel (q s * val s) s

/-- A second-order equation across finitely many removable breaks. -/
structure Piecewise (q y : ℝ → ℝ) where
  cuts : Set ℝ
  finite : cuts.Finite
  vel : ℝ → ℝ
  cont : ContinuousOn y (Ici 0)
  cont' : ContinuousOn vel (Ici 0)
  first : ∀ s > 0, s ∉ cuts → HasDerivAt y (vel s) s
  second : ∀ s > 0, s ∉ cuts → HasDerivAt vel (q s * y s) s

variable {q y : ℝ → ℝ} {s : ℝ}

lemma Solution.cont (U : Solution q) : ContinuousOn U.val (Ici 0) :=
  fun _ hs => (U.first _ hs).continuousAt.continuousWithinAt

lemma Solution.cont' (U : Solution q) : ContinuousOn U.vel (Ici 0) :=
  fun _ hs => (U.second _ hs).continuousAt.continuousWithinAt

def Piecewise.bracket (Y : Piecewise q y) (U : Solution q) (s : ℝ) :=
  Y.vel s * U.val s - y s * U.vel s

lemma Piecewise.constant (Y : Piecewise q y) (U : Solution q) (hs : 0 ≤ s) :
    Y.bracket U s = Y.bracket U 0 := by
  refine finite_constant Y.finite hs
    (((Y.cont'.mul U.cont).sub (Y.cont.mul U.cont')).mono Icc_subset_Ici_self) ?_
  intro t ht hn
  refine ((((Y.second t ht.1 hn).mul (U.first t ht.1.le)).sub
    ((Y.first t ht.1 hn).mul (U.second t ht.1.le)))).congr_deriv ?_
  ring

structure Basis (q : ℝ → ℝ) (c : ℝ) where
  U : Solution q
  V : Solution q
  normalized : ∀ s ≥ 0, U.vel s * V.val s - U.val s * V.vel s = 1
  growing : Tendsto (fun t => U.val t - t) atTop (𝓝 c)
  bounded : Tendsto V.val atTop (𝓝 1)

namespace Basis

variable {c : ℝ} (B : Basis q c) (Y : Piecewise q y)

lemma coordinates (hs : 0 ≤ s) :
    y s = B.U.val s * Y.bracket B.V 0 - B.V.val s * Y.bracket B.U 0 := by
  rw [← Y.constant _ hs,← Y.constant _ hs,Piecewise.bracket,Piecewise.bracket]
  linear_combination -y s * B.normalized s hs

lemma intercept :
    Tendsto (fun t => y t - t * Y.bracket B.V 0) atTop
      (𝓝 (c * Y.bracket B.V 0 - Y.bracket B.U 0)) := by
  have ht := (B.growing.mul_const (Y.bracket B.V 0)).sub
    (B.bounded.mul_const (Y.bracket B.U 0))
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [B.coordinates Y ht]
  ring

include Y in
theorem recover {u v : ℝ}
    (h : Tendsto (fun t => y t - t * u) atTop (𝓝 v)) (hs : 0 ≤ s) :
    y s = B.U.val s * u + B.V.val s * (v - c * u) := by
  have ht := B.intercept Y
  have hi : Y.bracket B.V 0 = u := by
    have hd := (h.sub ht).div_atTop tendsto_id
    have he : Tendsto (fun _ : ℝ => Y.bracket B.V 0 - u) atTop (𝓝 0) := by
      refine hd.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      simp only [id_eq]
      field_simp
      ring
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)
  rw [hi] at ht
  rw [B.coordinates Y hs,hi,tendsto_nhds_unique h ht]
  ring

end Basis

section Beam
variable (N : Beam)

lemma intercept_of_matched (hj : N.MatchedJacobi) :
    N.X.intercept = N.c • (1:M2) + N.Cfar := by
  ext i j
  have h : Tendsto (fun s => N.Φ s i j) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [N.X.past,eventually_gt_atTop (0:ℝ)] with s hn hs
    rw [N.zeroFlux_of_matched hj s hs hn]
    rfl
  have he := tendsto_nhds_unique (N.Φ_tends i j) h
  rw [Beam.Φfar,Matrix.add_apply,Matrix.sub_apply] at he
  rw [Matrix.add_apply]
  linarith

theorem intercept_iff (hj : N.MatchedJacobi) :
    N.moment = 0 ↔ N.X.intercept = N.c • (1:M2) - N.H := by
  rw [intercept_of_matched N hj]
  constructor
  · intro h
    ext i j
    have hu := congrArg (fun M : M2 => M i j) h
    simp only [Beam.moment, Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.zero_apply] at hu
    simp only [Beam.Cfar,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    field_simp [N.L_pos.ne']
    linarith
  intro h
  ext i j
  have hu := congrArg (fun M : M2 => M i j) h
  simp only [Beam.Cfar, Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hu
  field_simp [N.L_pos.ne'] at hu
  rw [Beam.moment,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.zero_apply]
  linarith

def tidalRow (i : Fin 2) (s : ℝ) := if i = 0 then N.Λ s else - N.Λ s - 2*N.C s^2

/-- The angular dual of the radiative Maxwell part in the adapted frame. -/
def Polarized : Prop := ∀ s > 0, s ∉ N.X.cuts → N.t s = N.C s • N.M s 1

lemma forcing_row (hp : Polarized N) {s : ℝ} (hs : 0 < s) (hn : s ∉ N.X.cuts) (i j : Fin 2) :
    -(forcing (N.M s) (N.Λ s) (N.C s) (N.t s) i j) = tidalRow N i s * N.M s i j := by
  rw [hp s hs hn]
  fin_cases i <;> simp [forcing,tidalRow,insertRow]
  ring

lemma piecewise (hp : Polarized N) (hj : N.MatchedJacobi) (i j : Fin 2) :
    Nonempty (Piecewise (tidalRow N i) (fun s => N.M s i j)) := by
  obtain ⟨⟨B,hc,hb⟩,hd⟩ := hj
  refine ⟨N.X.cuts,N.X.finite,fun s => B s i j,N.M_cont i j,hc i j,?_,?_⟩
  · intro s hs hn
    rw [← hb s hs hn]
    exact N.M_diff hs hn i j
  intro s hs hn
  have ht := hd s hs hn i j
  rw [forcing_row N hp hs hn i j] at ht
  refine ht.congr_of_eventuallyEq ?_
  filter_upwards [N.domain_open.mem_nhds (show s ∈ N.Domain from ⟨hs,hn⟩)] with t hu
  rw [hb t hu.1 hu.2]

end Beam

end Exterior

end NullPenrose.ShearedFit.RN
