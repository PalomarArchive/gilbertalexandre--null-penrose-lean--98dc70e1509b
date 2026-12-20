module

public import NullPenrose.Characteristic.ShearedOptical

/-!
# Pointwise Leibniz rule with a moving endpoint

The endpoint need not have zero trace. We compute the continuously
differentiable angular primitive and the divergence of that primitive.
This retains the local divergence term needed by an arbitrary observer.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open Screen

namespace Moving

variable {V : Base → V3} {T : V3 → ℝ}

def primitive (V : Base → V3) (T : V3 → ℝ) (x : V3) : V3 :=
  ∫ s in (0:ℝ)..T x, V (s, x)

def slice (V : Base → V3) (s : ℝ) (x : V3) : V3 := V (s, x)

def sliceD (V : Base → V3) (s : ℝ) (x : V3) : Endo :=
  (fderiv ℝ V (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ V3)

lemma slice_deriv (hV : ContDiff ℝ 1 V) (s : ℝ) (x : V3) :
    fderiv ℝ (slice V s) x = sliceD V s x := by
  ext v i
  exact congrFun (fderiv_slice ((hV.differentiable one_ne_zero) (s, x)) v) i

lemma sliceD_cont (hV : ContDiff ℝ 1 V) :
    Continuous fun p : V3 × ℝ => sliceD V p.2 p.1 :=
  ((hV.continuous_fderiv one_ne_zero).comp continuous_swap).clm_comp continuous_const

lemma regular (hV : ContDiff ℝ 1 V) : Regular univ (slice V) where
  continuous := (hV.continuous.comp continuous_swap).continuousOn
  diff s x _ := (contDiff_slice hV s).differentiable one_ne_zero x
  derivative := by simp_rw [slice_deriv hV]; exact (sliceD_cont hV).continuousOn

lemma fixed (hV : ContDiff ℝ 1 V) (a b : ℝ) (x : V3) :
    HasFDerivAt (fun y => ∫ s in a..b, V (s, y))
      (∫ s in a..b, sliceD V s x) x := by
  have h := regular hV
  have hl (a b : ℝ) (hab : a ≤ b) :
      HasFDerivAt (fun y => ∫ s in a..b, slice V s y)
        (∫ s in a..b, fderiv ℝ (slice V s) x) x := by
    simp only [intervalIntegral.integral_of_le hab]
    refine hasFDerivAt_integral_of_continuousOn_fderiv (F := fun y s => slice V s y)
      (univ_mem (f := 𝓝 x)) isCompact_Icc measurableSet_Ioc
      measure_Ioc_lt_top.ne Ioc_subset_Icc_self
      (h.continuous.mono (prod_mono_right (subset_univ _))) ?_
      (h.derivative.mono (prod_mono_right (subset_univ _)))
    exact fun s _ y hy => (h.diff s y hy).differentiableWithinAt
  simp_rw [← slice_deriv hV]
  rcases le_total a b with hab | hba
  · exact hl a b hab
  · simp_rw [intervalIntegral.integral_symm b a]
    exact (hl b a hba).neg

lemma endpoint (hV : ContDiff ℝ 1 V) (hT : ContDiff ℝ 1 T) (x : V3) :
    HasFDerivAt (fun y => ∫ s in T x..T y, V (s, y))
      ((fderiv ℝ T x).smulRight (V (T x, x))) x := by
  let C := V (T x, x)
  have he := endpoint_deriv (F := fun s y => V (s, y) - C) (univ_mem (f := 𝓝 x))
    (((hV.continuous.comp continuous_swap).sub continuous_const).continuousOn)
      hT (sub_self _)
  have hs := (((hT.differentiable one_ne_zero) x).hasFDerivAt.sub_const (T x)).smul_const C
  have hd := he.add hs
  rw [zero_add] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  have hc : Continuous (fun t => V (t, y)) :=
    hV.continuous.comp (continuous_id.prodMk continuous_const)
  rw [Pi.add_apply, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_add_cancel]

def primitiveD (V : Base → V3) (T : V3 → ℝ) (x : V3) : Endo :=
  (∫ s in (0:ℝ)..T x, sliceD V s x) + (fderiv ℝ T x).smulRight (V (T x, x))

theorem primitive_deriv (hV : ContDiff ℝ 1 V) (hT : ContDiff ℝ 1 T) (x : V3) :
    HasFDerivAt (primitive V T) (primitiveD V T x) x := by
  have hd := (fixed hV 0 (T x) x).add (endpoint hV hT x)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  have hc : Continuous (fun t => V (t, y)) :=
    hV.continuous.comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

theorem smooth (hV : ContDiff ℝ 1 V) (hT : ContDiff ℝ 1 T) :
    ContDiff ℝ 1 (primitive V T) := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨primitiveD V T, ?_, primitive_deriv hV hT⟩
  have h₁ : Continuous fun x => ∫ s in (0:ℝ)..T x, sliceD V s x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x s => sliceD V s x) (sliceD_cont hV) hT.continuous
  have h₂ : Continuous fun p : (V3 →L[ℝ] ℝ) × V3 => p.1.smulRight p.2 :=
    (ContinuousLinearMap.smulRightL ℝ V3 V3).continuous₂
  exact h₁.add (h₂.comp ((hT.continuous_fderiv one_ne_zero).prodMk
    (hV.continuous.comp (hT.continuous.prodMk continuous_id))))

theorem divergence (hV : ContDiff ℝ 1 V) (hT : ContDiff ℝ 1 T) (θ φ : ℝ) :
    let x := nVec θ φ
    divS (primitive V T) θ φ =
      (∫ s in (0:ℝ)..T x, jdiv V s θ φ) + tgrad T x ⬝ᵥ V (T x, x) := by
  dsimp only
  have hd : Continuous fun s => sliceD V s (nVec θ φ) :=
    (sliceD_cont hV).comp (continuous_const.prodMk continuous_id)
  rw [divS, (primitive_deriv hV hT _).fderiv, primitiveD,
    ← show ((∫ s in (0:ℝ)..T (nVec θ φ), sliceD V s (nVec θ φ)) (eθ θ φ) ⬝ᵥ eθ θ φ +
      (∫ s in (0:ℝ)..T (nVec θ φ), sliceD V s (nVec θ φ)) (eφ θ φ) ⬝ᵥ eφ θ φ) =
      (∫ s in (0:ℝ)..T (nVec θ φ), jdiv V s θ φ) from integral_div hd _ _ _ _,
    (frameS θ φ).dot_eq (tgrad T _) (V _), tgrad_tan _ _ (nVec_unit _ _),
    tgrad_dot_eθ, tgrad_dot_eφ]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  ring

lemma tangent (hV : ContDiff ℝ 1 V) {x : V3} (hT : 0 ≤ T x)
    (ht : ∀ s ∈ Icc 0 (T x), V (s, x) ⬝ᵥ x = 0) :
    primitive V T x ⬝ᵥ x = 0 := by
  have hc : Continuous fun s => V (s, x) :=
    hV.continuous.comp (continuous_id.prodMk continuous_const)
  rw [primitive, integral_dot (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le hT,
    setIntegral_congr_fun measurableSet_Ioc (fun s hs => ht s ⟨hs.1.le, hs.2⟩)]
  simp

end Moving

end

end NullPenrose.Characteristic.Momentum
