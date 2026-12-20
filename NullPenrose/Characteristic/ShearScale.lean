module

public import NullPenrose.ShearedComplete.PolarCurrent

/-!
# Affine rescaling of a sheared null generator

The jump in the first derivative of the rotating shear is allowed.
Only the scalar part of the optical field is continuous across the seam.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Dilation

variable {f : ℝ} (hf : 0 < f)

include hf

lemma nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s / f := div_nonneg hs hf.le

lemma segment {T s : ℝ} (hs : s ∈ Icc 0 (f * T)) : s / f ∈ Icc 0 T :=
  ⟨nonneg hf hs.1, (div_le_iff₀ hf).mpr (by rw [mul_comm]; exact hs.2)⟩

lemma interior {T s : ℝ} (hs : s ∈ Ioo 0 (f * T)) : s / f ∈ Ioo 0 T :=
  ⟨div_pos hs.1 hf, (div_lt_iff₀ hf).mpr (by rw [mul_comm]; exact hs.2)⟩

lemma first {F : ℝ → ℂ} {z : ℂ} {s : ℝ} (h : HasDerivAt F z (s / f)) :
    HasDerivAt (fun t : ℝ => (f : ℂ) * F (t / f)) z s := by
  have h₁ := h.scomp s ((hasDerivAt_id' s).div_const f)
  refine ((h₁.const_mul (f : ℂ))).congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hf.ne']

omit hf in
lemma second {F : ℝ → ℂ} {z : ℂ} {s : ℝ} (h : HasDerivAt F z (s / f)) :
    HasDerivAt (fun t : ℝ => F (t / f)) (z / (f : ℂ)) s := by
  refine (h.scomp s ((hasDerivAt_id' s).div_const f)).congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

lemma scaled_twist (z w : ℂ) :
    starRingEnd ℂ ((f : ℂ) * z) * (w / (f : ℂ)) = starRingEnd ℂ z * w := by
  rw [map_mul, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr hf.ne']

omit hf in
lemma scaled_pair (z w : ℂ) :
    starRingEnd ℂ ((f : ℂ) * z) * w = (f : ℂ) * (starRingEnd ℂ z * w) := by
  rw [map_mul, Complex.conj_ofReal, mul_assoc]

omit hf in
lemma norm_scale (z : ℂ) : Complex.normSq ((f : ℂ) * z) = f^2 * Complex.normSq z := by
  rw [map_mul, Complex.normSq_ofReal, sq]

def ray (X : ShearRay) : ShearRay where
  T := f * X.T
  hT := mul_pos hf X.hT
  u := f * X.u
  hTu := by rw [← mul_add]; exact mul_pos hf X.hTu
  α s := (f : ℂ) * X.α (s / f)
  α₁ s := X.α₁ (s / f)
  α₂ s := X.α₂ (s / f) / (f : ℂ)
  β s := (f : ℂ) * X.β (s / f)
  β₁ s := X.β₁ (s / f)
  β₂ s := X.β₂ (s / f) / (f : ℂ)
  j s := X.j (s / f) / f^2
  hα _ hs := first hf (X.hα _ (nonneg hf hs))
  hα₁c := X.hα₁c.comp (continuous_id.div_const f).continuousOn (fun _ hs => nonneg hf hs)
  hα₂ _ hs := second (X.hα₂ _ (interior hf hs))
  hβ _ hs := first hf (X.hβ _ ⟨nonneg hf hs.1, (div_lt_iff₀ hf).mpr
    (by rw [mul_comm]; exact hs.2)⟩)
  hβc := continuousOn_const.mul
    (X.hβc.comp (continuous_id.div_const f).continuousOn (fun _ => segment hf))
  hβ₁c := X.hβ₁c.comp (continuous_id.div_const f).continuousOn (fun _ => segment hf)
  hβ₂ _ hs := second (X.hβ₂ _ (interior hf hs))
  hαtail _ hs := by
    rw [X.hαtail _ ((le_div_iff₀ hf).mpr (by rw [mul_comm]; exact hs))]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hf.ne']
  hβtail _ hs := by
    rw [X.hβtail _ ((le_div_iff₀ hf).mpr (by rw [mul_comm]; exact hs)), mul_zero]
  hβ₁tail _ hs := X.hβ₁tail _ ((lt_div_iff₀ hf).mpr (by rw [mul_comm]; exact hs))
  hdet _ hs := by
    rw [norm_scale, norm_scale]
    exact mul_lt_mul_of_pos_left (X.hdet _ (nonneg hf hs)) (sq_pos_of_pos hf)
  hcof _ hs := by
    rw [scaled_pair, scaled_pair, ← mul_sub, Complex.mul_im, X.hcof _ (interior hf hs),
      Complex.ofReal_im, zero_mul, mul_zero, add_zero]
  htwist _ hs := by
    rw [scaled_twist hf, scaled_twist hf, X.htwist _ (interior hf hs), norm_scale, norm_scale]
    congr 1
    field_simp
  hjc := (X.hjc.comp (continuous_id.div_const f).continuousOn
    (fun _ => segment hf)).div_const _
  hj0 _ := div_nonneg (X.hj0 _) (sq_nonneg _)
  hjtail _ hs := by
    rw [X.hjtail _ ((lt_div_iff₀ hf).mpr (by rw [mul_comm]; exact hs)), zero_div]

variable (X : ShearRay)

lemma α₂_cont (h : ContinuousOn X.α₂ (Icc 0 X.T)) :
    ContinuousOn (ray hf X).α₂ (Icc 0 (ray hf X).T) :=
  (h.comp (continuous_id.div_const f).continuousOn (fun _ => segment hf)).div_const _

lemma β₂_cont (h : ContinuousOn X.β₂ (Icc 0 X.T)) :
    ContinuousOn (ray hf X).β₂ (Icc 0 (ray hf X).T) :=
  (h.comp (continuous_id.div_const f).continuousOn (fun _ => segment hf)).div_const _

lemma det (s : ℝ) : (ray hf X).ρ s = f^2 * X.ρ (s / f) := by
  simp only [ShearRay.ρ, ray, norm_scale, mul_sub]

lemma radius (s : ℝ) : (ray hf X).r s = f * X.r (s / f) := by
  rw [ShearRay.r, det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hf.le]
  rfl

lemma matrix (s : ℝ) : E (ray hf X) s = f • E X (s/f) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, ray, ofPM] <;> ring

lemma velocity (s : ℝ) : E₁ (ray hf X) s = E₁ X (s/f) := rfl

omit hf in
lemma adj_smul (M : M2) : adj (f • M) = f • adj M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

lemma optical (s : ℝ) : expansion (ray hf X) s = f⁻¹ • expansion X (s / f) := by
  rw [expansion, det_E, det, velocity, matrix, adj_smul, Matrix.mul_smul, smul_smul,
    expansion, det_E, smul_smul, mul_inv]
  congr 1
  field_simp

end Dilation

end

end NullPenrose.ShearedFit
