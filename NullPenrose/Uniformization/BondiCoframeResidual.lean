module

public import NullPenrose.ShearedComplete.D3Smooth

public import NullPenrose.Uniformization.BondiOrderSubstitution

/-!
# The transported residual coframe

The radial dilation is separated before transporting the tensor.
Conjugation by the observer's lift need be orthogonal only on the
sphere. The resulting extension and two angular derivatives remain
bounded on every compact ambient patch.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Order

open NullPenrose.ShearedFit
open scoped ContDiff

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ} {F : Base3 → Y} {G : Base3 → Z}

lemma pair (h : Order 0 k F) (g : Order 0 k G) : Order 0 k (fun z => (F z,G z)) := by
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using
    (h.linear (ContinuousLinearMap.inl ℝ Y Z)).add (g.linear (ContinuousLinearMap.inr ℝ Y Z))

variable [ProperSpace Y]

omit [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
lemma bounded_map {f : Y → Z} (h : Uniform 0 F) (hf : Continuous f) :
    Uniform 0 (f ∘ F) := by
  intro x
  obtain ⟨U,hU,C,_,R,hR,hb⟩ := h x
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Y) C).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨U,hU,max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),R,hR,?_⟩
  intro y hy r hr
  have ht : F (r,y) ∈ Metric.closedBall (0:Y) C := by simpa using hb y hy r hr
  simpa using (hM _ ht).trans (le_max_left M 1)

lemma smooth_map {f : Y → Z} (h : Order 0 k F) (hf : ContDiff ℝ k f) :
    Order 0 k (f ∘ F) := by
  induction k generalizing Z with
  | zero => exact ⟨hf.continuous.comp h.continuous,bounded_map h.value hf.continuous⟩
  | succ k ih =>
    refine ⟨hf.differentiable (by simp) |>.comp h.diff,bounded_map h.value hf.continuous,?_⟩
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hf
    rw [show fderiv ℝ (f ∘ F) = fun z => (fderiv ℝ f (F z)).comp (fderiv ℝ F z)
      from funext fun z => fderiv_comp z (hf.1 _) (h.diff z)]
    exact (ih h.lower hf.2.2).bilinear h.derivative (ContinuousLinearMap.compL ℝ Base3 Y Z)

end Order

namespace Transport

open Tensor RN
variable (O : Observer) (D : Gauge) (A : Base3 → End3)

def backwards (z : Base3) := (z.1,O.x z.2)

lemma backwards_smooth : ContDiff ℝ 2 (backwards O) :=
  contDiff_fst.prodMk (O.x_C2.comp contDiff_snd)

lemma backwards_escape (x : V3) : Tendsto (backwards O) (skyEnd x) (skyEnd (O.x x)) :=
  (radius_limit x).prodMk ((O.x_C2.continuous.tendsto x).comp (sky_limit x))

lemma backwards_order : Order 0 1 (fderiv ℝ (backwards O)) := by
  let P := ContinuousLinearMap.fst ℝ ℝ V3
  let Q := ContinuousLinearMap.snd ℝ ℝ V3
  let B := (ContinuousLinearMap.compL ℝ Base3 V3 V3).flip Q
  have hd : Order 0 1 (fun z => fderiv ℝ O.x z.2) :=
    Order.fixed (by simpa using O.x_C2.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2))
  have hl := (Order.constant (k := 1) P).linear ((ContinuousLinearMap.compL ℝ Base3 ℝ Base3)
    (ContinuousLinearMap.inl ℝ ℝ V3))
  have hr := (hd.linear B).linear ((ContinuousLinearMap.compL ℝ Base3 V3 Base3)
    (ContinuousLinearMap.inr ℝ ℝ V3))
  refine (hl.add hr).replace ?_ ?_
  · exact (backwards_smooth O).fderiv_right (by norm_num)
  intro z _
  have h := hasFDerivAt_fst.prodMk
    ((O.x_C2.differentiable (by norm_num) z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  refine h.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro u
  simp [P,B,Q]

lemma backwards_substitute {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : Base3 → Y} (h : Order 0 2 F) : Order 0 2 (F ∘ backwards O) :=
  h.shift ((backwards_smooth O).differentiable (by norm_num))
    (fun x => ⟨_,backwards_escape O x⟩) (backwards_order O)

def delay (y : V3) := D.intercept (O.x y)

def drift (z : Base3) :=
  D.fullRadius (backwards O z) - z.1 - delay O D z.2

def tiltOffset := coframeOffset A ∘ change O ∘ D.extension ∘ backwards O

def strain (z : Base3) :=
  let x := O.x z.2
  O.f x • (O.U x).comp ((tiltOffset O D A z).comp (dual (O.U x)))

def error (z : Base3) := drift O D z • ContinuousLinearMap.id ℝ V3 + strain O D A z

def adjError (z : Base3) := Tensor.adjugate z.2 (error O D A z)

lemma delay_smooth : ContDiff ℝ 2 (delay O D) :=
  D.intercept_smooth.comp O.x_C2

variable {D A} (hc : ContDiff ℝ 4 D.chart) (ha : ScaledOrder 1 5 A)
include hc

lemma drift_order : Order 0 2 (drift O D) :=
  backwards_substitute O (D.distance_order hc)

include ha

lemma tiltOffset_order : Order 0 2 (tiltOffset O D A) :=
  backwards_substitute O (D.substituted hc
    (((coframeOffset_order ha).transformed O).of_le (by decide)))

lemma strain_order : Order 0 2 (strain O D A) := by
  have hU : Order 0 2 (fun z => O.U (O.x z.2)) :=
    Order.fixed ((O.U_C2.comp O.x_C2).of_le (by norm_num))
  have hd : Order 0 2 (fun z => dual (O.U (O.x z.2))) :=
    Order.fixed ((smooth_dual (O.U_C2.comp O.x_C2)).of_le (by norm_num))
  have hf : Order 0 2 (fun z => O.f (O.x z.2)) :=
    Order.fixed ((O.f_C2.comp O.x_C2).of_le (by norm_num))
  let L := ContinuousLinearMap.compL ℝ V3 V3 V3
  exact hf.smul (hU.bilinear ((tiltOffset_order O hc ha).bilinear hd L) L)

lemma error_order : Order 0 2 (error O D A) :=
  ((drift_order O hc).smul (Order.constant _)).add (strain_order O hc ha)

lemma adjError_order : Order 0 2 (adjError O D A) := by
  have h : Order 0 2 (fun z : Base3 => z.2) := Order.fixed (f := id) contDiff_id
  have hL : ContDiff ℝ 2 (fun p : V3 × End3 => Tensor.adjugate p.1 p.2) :=
    smooth_adjugate contDiff_fst contDiff_snd
  exact (h.pair (error_order O hc ha)).smooth_map (by simpa using hL)

def residualData (O : Observer) (hc : ContDiff ℝ 4 D.chart) (ha : ScaledOrder 1 5 A) :
    RN.Residual where
  D := adjError O D A
  hD := by simpa using (adjError_order O hc ha).smooth
  bound := (adjError_order O hc ha).spatial_bounds

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
