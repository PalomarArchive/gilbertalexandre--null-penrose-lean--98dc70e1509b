module

public import NullPenrose.ShearedComplete.RNTravel

/-!
# Affine and impact derivatives through the travel-time inverse
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

variable {θ : Voltage} {a y r s : ℝ}

lemma integral_partial {u v x : ℝ} {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc u v, ContDiffAt ℝ 2 F.uncurry (x,t))
    (hg : ∀ t ∈ uIcc u v, HasDerivAt (fun z => F z t) (G t) x) :
    HasDerivAt (fun z => ∫ t in u..v, F z t) (∫ t in u..v, G t) x := by
  obtain ⟨U,hU,hx,hc⟩ := smooth_tube hf
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (hU.mem_nhds hx) (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  refine h.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply (segment_diff_integrable hf)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  exact (hg t ht).hasFDerivAt.fderiv ▸ by simp

namespace Range

variable (h : Range θ a y)
include h

lemma travel_y (hr : 20*a/21 ≤ r) :
    HasDerivAt (fun v => travel θ a v r) (lker θ a y r / 2) y := by
  unfold lker
  rw [← intervalIntegral.integral_div]
  apply integral_partial (F := fun v t => 1 / D θ a v t)
  · intro t ht
    have ht' := (le_inf h.left.le hr).trans ht.1
    have hh := (h.smooth_D ht').comp (y,t)
      (show ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (a,p.1,p.2)) (y,t) by fun_prop)
    exact contDiffAt_const.div hh (D_pos h ht').ne'
  intro t ht
  have ht' := (le_inf h.left.le hr).trans ht.1
  have ht0 : t ≠ 0 := (lt_of_lt_of_le (by linarith [h.1] : 0 < 20*a/21) ht').ne'
  have hD := D_pos h ht'
  have hQ := Q_pos h ht'
  have hd := (((((hasDerivAt_id' y).mul_const (f θ a t)).div_const (t^2)).const_sub 1).sqrt
    hQ.ne').inv hD.ne'
  simp_rw [one_div]
  refine hd.congr_deriv ?_
  change -(_ / (2 * D θ a y t)) / D θ a y t ^ 2 = _
  field_simp

end Range

namespace Sub

variable (h : Sub θ a y)
include h

lemma D_pos (hs : 0 ≤ s) : 0 < D θ a y (R θ a y s) :=
  RN.D_pos h.range (h.above hs).le

lemma D_sq (hs : 0 ≤ s) :
    D θ a y (R θ a y s) ^ 2 = 1 - y * f θ a (R θ a y s) / R θ a y s ^ 2 :=
  RN.D_sq h.range (h.above hs).le

lemma diff_R (hs : 0 ≤ s) : HasDerivAt (R θ a y) (D θ a y (R θ a y s)) s := by
  have ht := (h.spec hs).2
  have hr := h.above hs
  have hc := (h.smooth_R hs).comp s
    (show ContDiffAt ℝ 2 (fun t : ℝ => (a,y,t)) s by fun_prop)
  have hd : DifferentiableAt ℝ (R θ a y) s := hc.differentiableAt (by norm_num)
  have he := hd.hasDerivAt.comp_of_eq (R θ a y s) (h.range.travel_diff hr) ht.symm
  have hi : HasDerivAt (R θ a y ∘ travel θ a y) 1 (R θ a y s) :=
    (hasDerivAt_id' _).congr_of_eventuallyEq (eventually_of_mem (lt_mem_nhds hr)
      fun t ht => h.range.inverse ht)
  have hu := he.unique hi
  have hp := h.D_pos hs
  refine hd.hasDerivAt.congr_deriv ?_
  field_simp at hu
  exact hu

lemma diff_y (hs : 0 ≤ s) :
    HasDerivAt (fun v => R θ a v s)
      (-(D θ a y (R θ a y s) * lker θ a y (R θ a y s) / 2)) y := by
  let r := R θ a y s
  let F (p : ℝ × ℝ) := R θ a p.1 p.2
  have hf := (h.smooth_R hs).comp (y,s)
    (show ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (a,p.1,p.2)) (y,s) by fun_prop)
  have hd : DifferentiableAt ℝ F (y,s) := hf.differentiableAt (by norm_num)
  have ht := (h.spec hs).2
  have hr := h.above hs
  have hx := hd.hasFDerivAt.comp_hasDerivAt_of_eq y
    ((hasDerivAt_id' y).prodMk (h.range.travel_y hr.le)) (by rw [ht])
  have he : HasDerivAt (F ∘ fun v => (v,travel θ a v r)) 0 y := by
    refine (hasDerivAt_const y r).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h.range.2.1 h.range.2.2] with v hv
    exact Range.inverse (a := a) (y := v) (θ := θ) ⟨h.ha,hv⟩ hr
  have hz := hx.unique he
  have hu := (hd.hasFDerivAt.comp_hasDerivAt_of_eq s
    ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s)) rfl).unique (h.diff_R hs)
  refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq y
    ((hasDerivAt_id' y).prodMk (hasDerivAt_const y s)) rfl).congr_deriv ?_
  rw [show ((1:ℝ),lker θ a y r / 2) = (1,(0:ℝ)) + (lker θ a y r / 2) • ((0:ℝ),1) by
    simp, map_add, map_smul, hu, smul_eq_mul] at hz
  change fderiv ℝ F (y,s) (1,0) = _
  dsimp [r] at hz
  linarith

end Sub

end RN


end

end NullPenrose.ShearedFit
