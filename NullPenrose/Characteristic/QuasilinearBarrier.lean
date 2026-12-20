module

public import NullPenrose.Characteristic.QuasilinearMultiplier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth cutoffs at causal barriers

Exponential time factors turn a one-sided linear speed estimate into
nonincreasing multipliers on either side of a characteristic face.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Point → Bilinear F} {A : Axis → Point → (F →L[ℝ] F)}
  {p : Point} {φ ψ : Point → ℝ} {C d : ℝ}

/-- Lower bound for the derivative of a phase in every energy direction. -/
def LowerSpeed (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (φ : Point → ℝ) (C : ℝ) (p : Point) : Prop :=
  ∀ z, -C * |φ p| * H p z z ≤ fderiv ℝ φ p (ray H A p z)

def cutoff (C d : ℝ) (φ : Point → ℝ) (p : Point) : ℝ :=
  Real.smoothTransition (d - discount C p * φ p)

theorem cutoff_nonneg (C d : ℝ) (φ : Point → ℝ) (p : Point) : 0 ≤ cutoff C d φ p :=
  Real.smoothTransition.nonneg _

theorem cutoff_pos : 0 < cutoff C d φ p ↔ discount C p * φ p < d := by
  refine ⟨fun h => ?_, fun h => Real.smoothTransition.pos_of_pos (sub_pos.mpr h)⟩
  exact sub_pos.mp (lt_of_not_ge fun hn =>
    h.ne' (Real.smoothTransition.zero_iff_nonpos.mpr hn))

theorem outside_pos : 0 < cutoff C 0 φ p ↔ φ p < 0 := by
  rw [cutoff_pos]
  exact ⟨fun hn => lt_of_not_ge fun he => hn.not_ge (mul_nonneg (discount_pos _ _).le he),
    mul_neg_of_pos_of_neg (discount_pos C p)⟩

theorem regular_cutoff (h : ContDiffAt ℝ 1 φ p) (C d : ℝ) :
    ContDiffAt ℝ 1 (cutoff C d φ) p :=
  Real.smoothTransition.contDiffAt.comp p
    (contDiffAt_const.sub ((regular_discount C).contDiffAt.mul h))

theorem admissible_cutoff (hφ : ContDiffAt ℝ 1 φ p)
    (hs : ∀ z, C * φ p * H p z z ≤ fderiv ℝ φ p (ray H A p z)) (d : ℝ) :
    Admissible H A (cutoff C d φ) 0 p := by
  intro z
  let f := fun q => d - discount C q * φ q
  have hf : DifferentiableAt ℝ f p :=
    ((regular_discount C).contDiffAt.mul hφ).differentiableAt one_ne_zero |>.const_sub _
  have hm : ContDiffAt ℝ 1 Real.smoothTransition (f p) := Real.smoothTransition.contDiffAt
  have h := ((hm.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt p hf.hasFDerivAt)
  rw [zero_mul, zero_mul, show fderiv ℝ (cutoff C d φ) p = _ from h.fderiv,
    smul_apply, smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
  unfold f
  rw [fderiv_const_sub, neg_apply, fderiv_fun_mul
    ((regular_discount C).differentiable one_ne_zero p) (hφ.differentiableAt one_ne_zero),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, derivative_discount]
  change -(discount C p * _ + φ p * (-C * discount C p * H p z z)) ≤ 0
  linarith only [mul_le_mul_of_nonneg_left (hs z) (discount_pos C p).le]

theorem LowerSpeed.outside (hs : LowerSpeed H A φ C p) (hφ : ContDiffAt ℝ 1 φ p)
    (hp : φ p < 0) : Admissible H A (cutoff C 0 φ) 0 p := by
  apply admissible_cutoff hφ
  intro z
  simpa only [abs_of_neg hp, neg_mul_neg] using hs z

theorem LowerSpeed.inside (hs : LowerSpeed H A φ C p) (hφ : ContDiffAt ℝ 1 φ p)
    (hp : 0 ≤ φ p) (d : ℝ) : Admissible H A (cutoff (-C) d φ) 0 p := by
  apply admissible_cutoff hφ
  intro z
  simpa only [abs_of_nonneg hp] using hs z

theorem Admissible.product (hφ : ContDiffAt ℝ 1 φ p) (hψ : ContDiffAt ℝ 1 ψ p)
    (hp : 0 ≤ φ p) (hq : 0 ≤ ψ p)
    (hf : Admissible H A φ 0 p) (hg : Admissible H A ψ 0 p) :
    Admissible H A (φ * ψ) 0 p := by
  intro z
  rw [fderiv_mul (hφ.differentiableAt one_ne_zero) (hψ.differentiableAt one_ne_zero),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, zero_mul, zero_mul]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hp (by simpa using hg z))
    (mul_nonpos_of_nonneg_of_nonpos hq (by simpa using hf z))

theorem narrow_pos : 0 < cutoff (-C) d φ p ↔ φ p < d * Real.exp (-C * p.1) := by
  rw [cutoff_pos, discount, neg_neg, ← lt_div_iff₀' (Real.exp_pos _)]
  simp [div_eq_mul_inv, Real.exp_neg, neg_mul]

end Propagation

end NullPenrose.Characteristic.Quasilinear
