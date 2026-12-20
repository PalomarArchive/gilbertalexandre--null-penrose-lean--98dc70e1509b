module

public import NullPenrose.ShearedComplete.RNBarrier

/-!
# Joint smoothness of the canonical Reissner–Nordström ray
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

namespace Range

variable (h : Range θ a y)
include h

lemma left : 20*a/21 < a := by linarith [h.1]

lemma smooth_D (hr : 20*a/21 ≤ r) :
    ContDiffAt ℝ 2 (fun p : Triple => D θ p.1 p.2.1 p.2.2) (a,y,r) := by
  have hr0 : r ≠ 0 := (lt_of_lt_of_le (by linarith [h.1] : 0 < 20*a/21) hr).ne'
  refine ContDiffAt.sqrt ?_ (Q_pos h hr).ne'
  unfold Q f factor
  fun_prop (disch := simp [hr0])

lemma smooth_travel (hr : 20*a/21 ≤ r) :
    ContDiffAt ℝ 2 (fun p : Triple => travel θ p.1 p.2.1 p.2.2) (a,y,r) := by
  apply smooth_primitive (f := fun p t => 1 / D θ p.1 p.2.1 t) contDiffAt_fst contDiffAt_snd.snd
  intro t ht
  have ht' : 20*a/21 ≤ t := (le_inf h.left.le hr).trans ht.1
  have hd := (h.smooth_D ht').comp ((a,y,r),t)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  exact contDiffAt_const.div hd (D_pos h ht').ne'

lemma smooth_l (hr : 20*a/21 ≤ r) :
    ContDiffAt ℝ 2 (fun p : Triple => lker θ p.1 p.2.1 p.2.2) (a,y,r) := by
  apply smooth_primitive (f := fun p t => f θ p.1 t / (t^2 * D θ p.1 p.2.1 t^3))
    contDiffAt_fst contDiffAt_snd.snd
  intro t ht
  have ht' : 20*a/21 ≤ t := (le_inf h.left.le hr).trans ht.1
  have ht0 : t ≠ 0 := (lt_of_lt_of_le (by linarith [h.1] : 0 < 20*a/21) ht').ne'
  have hd := (h.smooth_D ht').comp ((a,y,r),t)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  refine ContDiffAt.div ?_ ((contDiffAt_snd.pow 2).mul (hd.pow 3))
    (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 3 (D_pos h ht').ne'))
  unfold f factor
  fun_prop (disch := simp [ht0])

lemma continuous_inv : ContinuousOn (fun r => 1 / D θ a y r) (Ici (20*a/21)) :=
  fun r hr => by
    have hd := (h.smooth_D hr).comp r
      (show ContDiffAt ℝ 2 (fun t : ℝ => (a,y,t)) r by fun_prop)
    exact (continuousAt_const.div hd.continuousAt (D_pos h hr).ne').continuousWithinAt

lemma travel_diff (hr : 20*a/21 < r) :
    HasDerivAt (travel θ a y) (1 / D θ a y r) r := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (h.continuous_inv.mono fun t (ht : t ∈ uIcc a r) =>
      (le_inf h.left.le hr.le).trans ht.1).intervalIntegrable
  · exact (h.continuous_inv.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr
  · exact h.continuous_inv.continuousAt (Ici_mem_nhds hr)

lemma mono : StrictMonoOn (travel θ a y) (Ici (20*a/21)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun r hr => ?_) ?_
  · exact ((h.smooth_travel hr).comp r
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)) |>.continuousAt).continuousWithinAt
  intro t ht
  rw [interior_Ici] at ht
  rw [(h.travel_diff ht).deriv]
  exact one_div_pos.mpr (D_pos h ht.le)

lemma inverse (hr : 20*a/21 < r) : R θ a y (travel θ a y r) = r := by
  let F (t : ℝ) := travel θ a y (max (20*a/21) t)
  have hF : travel θ a y r ∈ Set.range F := ⟨r,by simp [F,max_eq_right hr.le]⟩
  have he : travel θ a y (max (20*a/21) (R θ a y (travel θ a y r))) = travel θ a y r :=
    Function.invFun_eq hF
  have hx := h.mono.injOn (le_max_left _ _) hr.le he
  rcases max_choice (20*a/21) (R θ a y (travel θ a y r)) with e|e
  · exact False.elim (hr.ne (e.symm.trans hx))
  · exact e.symm.trans hx

end Range

namespace Sub

variable (h : Sub θ a y)
include h

lemma D_le (hr : a ≤ r) : D θ a y r ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  exact sub_le_self _ (div_nonneg (mul_nonneg h.hy (f_nonneg θ h.ha hr)) (sq_nonneg _))

lemma spec (hs : 0 ≤ s) : a ≤ R θ a y s ∧ travel θ a y (R θ a y s) = s := by
  have hc : ContinuousOn (travel θ a y) (Icc a (a+s)) :=
    fun _ hr => (h.range.travel_diff (h.range.left.trans_le hr.1)).continuousAt.continuousWithinAt
  have he : (∫ _t in a..a+s, (1:ℝ)) ≤ travel θ a y (a+s) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ ?_
    · refine (h.range.continuous_inv.mono fun t ht => ?_).intervalIntegrable
      rw [uIcc_of_le (show a ≤ a+s by linarith)] at ht
      exact h.range.left.le.trans ht.1
    · exact fun t ht => (one_le_div (D_pos h.range (h.range.left.le.trans ht.1))).mpr (h.D_le ht.1)
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc (show a ≤ a+s by linarith) hc
    (show s ∈ Icc (travel θ a y a) (travel θ a y (a+s)) from
      ⟨by simp [travel,hs],by simpa using he⟩)
  rw [← hr', h.range.inverse (h.range.left.trans_le hr.1)]
  exact ⟨hr.1,rfl⟩

lemma ge (hs : 0 ≤ s) : a ≤ R θ a y s := (h.spec hs).1

lemma gt (hs : 0 < s) : a < R θ a y s := by
  refine (h.ge hs.le).lt_of_ne fun he => ?_
  have ht := (h.spec hs.le).2
  rw [← he] at ht
  simp [travel] at ht
  exact hs.ne ht

lemma R_zero : R θ a y 0 = a := by
  simpa [travel] using h.range.inverse h.range.left

lemma pos (hs : 0 ≤ s) : 0 < R θ a y s := h.ha.trans_le (h.ge hs)

lemma above (hs : 0 ≤ s) : 20*a/21 < R θ a y s := h.range.left.trans_le (h.ge hs)

end Sub

namespace Sub

variable (h : Sub θ a y)
include h

lemma smooth_R (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => R θ p.1 p.2.1 p.2.2) (a,y,s) := by
  let x : Triple := (a,y,s)
  let r := R θ a y s
  let F : Triple × ℝ → ℝ := fun p => travel θ p.1.1 p.1.2.1 p.2 - p.1.2.2
  have hr := h.above hs
  have ht := (h.spec hs).2
  have hc := (h.range.smooth_travel hr.le).comp (x,r)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  have hF : ContDiffAt ℝ 2 F (x,r) := hc.sub contDiffAt_fst.snd.snd
  have hd : HasDerivAt (fun t => F (x,t)) (1 / D θ a y r) r :=
    (h.range.travel_diff hr).sub_const s
  have hi := partial_invertible hF hd (one_div_ne_zero (D_pos h.range hr.le).ne')
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let G := hF.implicitFunction hn hi
  have hG : ContDiffAt ℝ 2 G x := hF.contDiffAt_implicitFunction hn hi
  have hx : G x = r := hF.implicitFunction_apply_self hn hi
  have hR : ∀ᶠ p in 𝓝 x, 20*p.1/21 < G p :=
    (show ContinuousAt (fun p : Triple => 20*p.1/21) x by fun_prop).eventually_lt
      hG.continuousAt (by rw [hx]; exact hr)
  have hY : ∀ᶠ p in 𝓝 x, Range θ p.1 p.2.1 := by
    have ho : IsOpen {p : Triple | Range θ p.1 p.2.1} := by
      unfold Range limit2
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt (continuous_fst.pow 2).neg continuous_snd.fst).inter
          (isOpen_lt continuous_snd.fst ((continuous_fst.pow 2).div_const _)))
    exact ho.mem_nhds h.range
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hR, hY, hF.eventually_apply_implicitFunction hn hi] with p hp hpy heq
  have he : travel θ p.1 p.2.1 (G p) = p.2.2 := by
    change travel θ p.1 p.2.1 (G p) - p.2.2 = travel θ a y (R θ a y s) - s at heq
    rw [ht, sub_self] at heq
    exact sub_eq_zero.mp heq
  exact he ▸ hpy.inverse hp

end Sub

end RN


end

end NullPenrose.ShearedFit
