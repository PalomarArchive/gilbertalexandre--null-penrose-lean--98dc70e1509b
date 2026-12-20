module

public import NullPenrose.Characteristic.QuasilinearWaveForcing
public import NullPenrose.Characteristic.QuasilinearDomains
public import NullPenrose.Restart.CornerChart

/-!
# Compact supports and Cauchy solutions for flat corrections in a null slab
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Reduction
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}

variable {R : Reduced Plane F} {f g : Slice → F} {B : ℝ → Slice → F}
variable {U V L ε δ r : ℝ} {K : Set Plane} {φ : Point → ℝ} {P : Operator F}

theorem compact_in_cauchy_box {D : Set Slice} (hD : IsCompact D) (hr : 0 < r) :
    ∀ᶠ L in atTop, ∀ q ∈ D, ‖(encode L q).2‖ < r := by
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn ((encode 1).continuous.snd.continuousOn)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (M/r)] with L hL hr'
  intro q hq
  have hs : (encode L q).2 = L⁻¹ • (encode 1 q).2 := by
    funext i
    fin_cases i <;> simp [encode_apply,div_eq_mul_inv,mul_comm]
  rw [hs,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ hL]
  exact (hM q hq).trans_lt ((div_lt_iff₀ hr).mp hr')

theorem corner_box (h : Approximation R f g B U V K) (hr : 0 < r) :
    ∀ᶠ L in atTop, ∀ ε > 0, ∀ p : Point, B ε (decode L p) ≠ 0 → ‖p.2‖ < r := by
  obtain ⟨D,hD,hB⟩ := h.support
  filter_upwards [compact_in_cauchy_box hD hr,eventually_gt_atTop 0] with L hL hl
  intro ε hε p hp
  simpa only [encode_decode hl] using hL _ (hB ε hε hp).1

theorem corner_future (h : Approximation R f g B U V K) (hε : 0 < ε)
    (hp : B ε (decode L p) ≠ 0) : |L * p.2 0| ≤ p.1 := by
  obtain ⟨_,_,hs⟩ := h.support
  have hu : 0 ≤ (p.1-L*p.2 0)/2 := (hs ε hε hp).2.1.1
  have hv : 0 ≤ (p.1+L*p.2 0)/2 := (hs ε hε hp).2.2.1.1
  rw [abs_le]
  constructor <;> linarith

theorem corner_past (h : Approximation R f g B U V K)
    (hε : 0 < ε) (hp : p.1 ≤ 0) (L : ℝ) : B ε (decode L p) = 0 :=
  past_zero ((h.regular ε).continuous.comp (decode L).continuous)
    (fun _ hn => (abs_nonneg _).trans (corner_future h hε hn)) hp

theorem corner_exterior (h : Approximation R f g B U V K)
    (hε : 0 < ε) (hL : 0 < L) (hp : Propagation.exterior L p) (z : Axis → ℤ) :
    B ε (decode L (translate p z)) = 0 := by
  by_contra hn
  have he := abs_le.mp (corner_future h hε hn)
  simp only [translate,mul_add] at he
  rcases le_or_gt 0 (z 0) with hz | hz
  · have hz' : (0:ℝ) ≤ z 0 := by exact_mod_cast hz
    linarith [hp.1,mul_nonneg hL.le hz']
  have hz' : (z 0:ℝ) ≤ -1 := by exact_mod_cast (show z 0 ≤ -1 by omega)
  linarith [hp.2,mul_le_mul_of_nonneg_left hz' hL.le]

variable [FiniteDimensional ℝ F]

theorem Operator.Regular.corner_solve (h : P.Regular) (hA : Approximation R f g B U V K)
    (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (ht : (0:ℝ) ∈ Ioo a b) (hL : 0 < L) (hδ : 0 < δ)
    (hs : ∀ p ∈ Equation.box a b, ∀ y, Symmetric (P.C (p,y)))
    (hp : ∀ p ∈ Equation.box a b, Positive (P.C (p,u p)))
    (hx : ∀ ε > 0, ∀ p : Point, B ε (decode L p) ≠ 0 → ‖p.2‖ < 1/3) :
    ∃ ρ, ((P.perturbation u).periodize L).Hyperbolic a b ρ ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ w,
        (P.perturbation u).Interior L (fun p => φ p • B ε (decode L p)) a b 0 δ w ∧
        ∀ p ∈ region a b, ‖p.2‖ ≤ 1/4 →
          P.op (u+w) p = P.op u p + φ p • B ε (decode L p) := by
  apply h.solve_pullback hu (ht.1.trans ht.2) hL hδ hs hp _ hφ hA.regular hA.small _ ht
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    intro p hp
    rw [corner_past hA hε hp.2,smul_zero]
  filter_upwards [self_mem_nhdsWithin] with ε hε
  intro p hp
  have hz : B ε (decode L p) = 0 := by
    by_contra hn
    exact (hx ε hε p hn).not_ge hp
  rw [hz,smul_zero]

end NullPenrose.Characteristic.Quasilinear.Wave
