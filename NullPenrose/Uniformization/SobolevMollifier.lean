module

public import NullPenrose.Uniformization.SobolevAngular

/-!
# Polynomial approximate identities on the sky

The nonnegative kernel (n+1)((1+x·y)/2)ⁿ has mass one. Its
convolutions approach the identity uniformly on continuous
functions and commute with angular momentum.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder Calderon
open scoped ContDiff


namespace Mollifier

def base (x y : V3) : ℝ := (1 + x ⬝ᵥ y) / 2

def kernel (n : ℕ) (x y : V3) : ℝ := (n + 1 : ℝ) * base x y ^ n

lemma comm (n : ℕ) (x y : V3) : kernel n x y = kernel n y x := by
  rw [kernel, kernel, base, base, dotProduct_comm]

lemma base_eq (x y : Sph) : base (pt x) (pt y) = 1 - ‖(y:Fit.E3)-x‖ ^ 2 / 4 := by
  rw [norm_sub_sq_sph, dotE_comm]
  change (1 + dotE x y) / 2 = _
  ring

lemma base_nonneg (x y : Sph) : 0 ≤ base (pt x) (pt y) := by
  rw [base_eq]
  nlinarith [norm_sub_le_two y x, norm_nonneg ((y:Fit.E3)-x)]

lemma nonneg (n : ℕ) (x y : Sph) : 0 ≤ kernel n (pt x) (pt y) :=
  mul_nonneg (by positivity) (pow_nonneg (base_nonneg x y) n)

lemma smooth (n : ℕ) (x : V3) : ContDiff ℝ ∞ (kernel n x) := by
  change ContDiff ℝ ∞ (fun y => (n + 1 : ℝ) * ((1 + dotLV x y) / 2) ^ n)
  fun_prop

lemma continuous (n : ℕ) :
    Continuous (fun z : Sph × Sph => kernel n (pt z.1) (pt z.2)) := by
  simp only [kernel, base, dotProduct]
  have h := continuous_pt.comp (continuous_fst (Y := Sph))
  have k := continuous_pt.comp (continuous_snd (X := Sph))
  fun_prop

lemma slice_cont (n : ℕ) (x : V3) : Continuous (fun y => kernel n x (pt y)) :=
  (smooth n x).continuous.comp continuous_pt

def radial (n : ℕ) (r : ℝ) := (n+1:ℝ) * (1-r^2/4)^n

lemma radial_cont (n : ℕ) : Continuous (radial n) := by unfold radial; fun_prop

lemma radial_nonneg (n : ℕ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 2) : 0 ≤ radial n r :=
  mul_nonneg (by positivity) (pow_nonneg (by nlinarith [hr.1, hr.2]) n)

lemma radial_integral (n : ℕ) : ∫ r in Icc (0:ℝ) 2, (r/2) * radial n r = 1 := by
  let f (r : ℝ) := -(1-r^2/4)^(n+1)
  have hd (r : ℝ) : HasDerivAt f ((r/2) * radial n r) r := by
    have h := (((((hasDerivAt_id' r).pow 2).div_const 4).const_sub 1).pow (n+1)).neg
    convert h using 1
    simp only [radial, Nat.cast_add, Nat.cast_one, Pi.pow_apply, Nat.cast_ofNat,
      Nat.add_sub_cancel, Nat.reduceSub]
    ring
  have hi : Continuous (fun r : ℝ => (r/2) * radial n r) :=
    (continuous_id.div_const _).mul (radial_cont n)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hi.intervalIntegrable _ _)]
  norm_num [f]

lemma mass (n : ℕ) (x : Sph) :
    ∫ y, kernel n (pt x) (pt y) ∂skyMeasure = 1 := by
  have h := lintegral_dist x (fun r => ENNReal.ofReal (radial n r))
    (radial_cont n).measurable.ennreal_ofReal
  have hk : (fun y : Sph => radial n ‖(y:Fit.E3)-x‖) =
      fun y => kernel n (pt x) (pt y) := by
    funext y
    rw [kernel, base_eq]
    rfl
  have h₁ : Continuous (fun r : ℝ => r / 2 * radial n r) :=
    (continuous_id.div_const _).mul (radial_cont n)
  have h₂ : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) 2)] (fun r => r / 2 * radial n r) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun r hr =>
      mul_nonneg (div_nonneg hr.1 (by norm_num)) (radial_nonneg n hr))
  have h₃ : 0 ≤ᵐ[skyMeasure] (fun y : Sph => radial n ‖(y:Fit.E3)-x‖) := by
    rw [hk]
    exact .of_forall (nonneg n x)
  have hi : Integrable (fun y : Sph => radial n ‖(y:Fit.E3)-x‖) skyMeasure := by
    rw [hk]
    exact integrable_of_cont (slice_cont n _)
  have he : (∫⁻ r in Icc (0:ℝ) 2, ENNReal.ofReal (r/2) * ENNReal.ofReal (radial n r)) =
      ∫⁻ r in Icc (0:ℝ) 2, ENNReal.ofReal (r/2 * radial n r) :=
    setLIntegral_congr_fun measurableSet_Icc fun r hr =>
      (ENNReal.ofReal_mul (div_nonneg hr.1 (by norm_num))).symm
  rw [he, ← ofReal_integral_eq_lintegral_ofReal
    (h₁.continuousOn.integrableOn_compact isCompact_Icc) h₂,
    ← ofReal_integral_eq_lintegral_ofReal hi h₃, radial_integral, hk] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (nonneg n x)) (by norm_num)).mp h

def poly (n : ℕ) (x : V3) : SF := ⟨_, slice_cont n x⟩

lemma poly_apply (n : ℕ) (x : V3) (y : Sph) : poly n x y = kernel n x (pt y) := rfl

lemma poly_smooth (n : ℕ) : ContDiff ℝ ∞ (poly n) := by
  let a (i : Fin 3) : SF := ⟨fun y => pt y i, (continuous_apply i).comp continuous_pt⟩
  have he : poly n = fun x : V3 =>
      (n + 1 : ℝ) • (((2:ℝ)⁻¹ • ((1:SF) + ∑ i, x i • a i)) ^ n) := by
    funext x
    ext y
    simp only [poly_apply, kernel, base, dotProduct, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.pow_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
      ContinuousMap.sum_apply, show ∀ i y, a i y = pt y i from fun _ _ => rfl]
    ring
  rw [he]
  fun_prop

lemma rot_kernel (n : ℕ) (i : Fin 3) (x y : V3) :
    rotD i (kernel n x) y =
      (n+1:ℝ) * (n * base x y ^ (n-1) * ((x ⬝ᵥ axis i y) / 2)) := by
  have hd := ((((dotLV x).hasFDerivAt (x := y)).const_add (1:ℝ)).mul_const ((2:ℝ)⁻¹))
  have hp := (hd.pow n).const_mul (n+1:ℝ)
  unfold rotD
  change fderiv ℝ (fun z => (n+1:ℝ) * ((1 + dotLV x z) / 2) ^ n) y _ = _
  simp only [div_eq_mul_inv]
  rw [hp.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [mul_comm (2:ℝ)⁻¹]
  rfl

lemma skew (n : ℕ) (i : Fin 3) (x y : V3) :
    rotD i (kernel n x) y = -rotD i (kernel n y) x := by
  have he : y ⬝ᵥ axis i x = -(x ⬝ᵥ axis i y) := by
    rw [dotProduct_comm y]
    exact (rotFam i).hskew x y
  rw [rot_kernel, rot_kernel, he, base, base, dotProduct_comm y x]
  ring

lemma poly_rot (n : ℕ) (i : Fin 3) (x : V3) (y : Sph) :
    (fderiv ℝ (poly n) x (axis i x)) y = -rotD i (kernel n x) (pt y) := by
  have hd := (ContinuousMap.evalCLM ℝ y).hasFDerivAt.comp x
    (((poly_smooth n).differentiable (by simp) x).hasFDerivAt)
  have he : (ContinuousMap.evalCLM ℝ y) ∘ (poly n) = kernel n (pt y) :=
    funext fun v => comm n v (pt y)
  rw [he] at hd
  rw [skew, neg_neg, rotD, hd.fderiv]
  rfl

end Mollifier

end

end NullPenrose.Uniformization.Sobolev
