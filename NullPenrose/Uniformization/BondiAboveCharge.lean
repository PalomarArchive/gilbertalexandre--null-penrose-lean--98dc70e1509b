module

public import NullPenrose.Uniformization.BondiAboveRays
public import NullPenrose.Uniformization.SachsGraphFocus
public import NullPenrose.Uniformization.BondiUndifferentiated
public import NullPenrose.ShearedComplete.CutExterior

/-!
# The net charge and the comparison theorem on the graph domain

Complete the observer inequality and its equality case without a radial
regularity condition on the electromagnetic field at infinity. The same
raw electromagnetic two-forms determine the charge and the null-frame
measurements in the rigidity statement.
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
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder NullPenrose.ChargedPenrose

namespace OnGraph

open Light

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X)
  (h : X.SolvesAbove p C a) (d : SkyFamily.Differentiated X)
  {W U : EM.TwoForm}

local notation "R" => data C O Y h d
local notation "D" => SkyFamily.affine C O Y h.solves d

lemma charge_integral (W U : EM.TwoForm) :
    (radiation O (D) W U).netCharge (R).toComplete = charge C U := by
  let G := initialFlux C U
  have hg := initialFlux_continuous C U
  have hF (ω : RN.Angle) : flux O (D) U (0,RN.sky ω) = G (pt (sourceAt O ω)) := by
    have hh : (D).tilted O 0 = C.radius :=
      funext (C.initial O (S := Y.expansion h.solves) d.toOrders.kappa)
    change graphFlux U ((D).tilted O 0) (O.x (RN.sky ω)) = _
    rw [hh,sourceAt_pt]
    rfl
  have hm : Avg (fun y => (D).radius O 0 y ^ 2 * G (pt ((Rest.sky O).symm y)))
      (∫ x, C.radius (pt x) ^ 2 * G (pt x) ∂skyMeasure) := by
    rw [weighted_average_iff O]
    have hi := integrable_of_cont (((C.smooth.continuous.comp continuous_pt).pow 2).mul
      (hg.comp continuous_pt))
    refine (Avg.of_int hi).congr (fun x => ?_) rfl
    rw [Gauge.radius,Homeomorph.symm_apply_apply,Gauge.R,Bundle.sectionRadius,Ray.radius_zero]
    change C.radius (pt x)^2 * G (pt x) = weight O x * ((C.origin O (pt x))^2 * G (pt x))
    rw [Cut.origin,weight,factor,mul_pow,←mul_assoc,inv_mul_cancel_left₀
      (sq_pos_of_pos (O.fpos _)).ne']
  have he := hm.eq
  rw [integral_skyMeasure hm.int.aestronglyMeasurable] at he
  change (∫ ω, ((rays C O Y h d).ray ω).ρ 0 * flux O (D) U (0,RN.sky ω) ∂skyProb) = _
  simp_rw [(rays C O Y h d).ray_density _ le_rfl,hF]
  exact he

lemma continuousData (W U : EM.TwoForm) :
    (radiation O (D) W U).ContinuousData (R) := by
  let H := rays C O Y h d
  have hr := SkyFamily.regular Y h.solves
  refine ⟨H.joint_connection hr,fun ω => ?_,H.joint_incoming hr,H.joint_mixed hr,
    H.optical_continuous,flux_continuous _ _ _,flux_continuous _ _ _⟩
  exact (H.joint_outgoing hr).comp (f := fun t => (ω,t))
    (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨trivial,ht⟩)

variable (he : Uniform 4 X.e.val)
  (hs : SourceAbove C (Y.expansion h.solves) (Radiation.fromFields X) W U)
  (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))

include he hs in
theorem fluxData : (radiation O (D) W U).FluxData (R) :=
  hs.fluxData (rays C O Y h d) (h.tilted O Y d le_rfl) (SkyFamily.regular Y h.solves)
    d.toOrders.matter.value he

include hp in
lemma marginal : (R).InitialPressure := by
  apply initial_pressure C O Y h d
  rw [Compact.graphPressure_eq]
  exact hp

variable {Q : ℝ} (hq : charge C U = Q) (hQ : 0 ≤ Q)
include d he hs hp hq hQ

theorem measured_bound :
    mCharged 0 Q C.areaRadius ≤ (action O (Rest.momentum Y.m)).1 := by
  have H := fluxData C O Y h d he hs
  rw [←area C O Y h d,←energy C O Y h d (SkyFamily.local_cross_above C O Y h d)]
  exact H.charged_bound (laws C O Y h d (SkyFamily.local_cross_above C O Y h d)) (marginal C O Y h d hp)
    ((charge_integral C O Y h d W U).trans hq).symm hQ

theorem measured_iff :
    (action O (Rest.momentum Y.m)).1 = mCharged 0 Q C.areaRadius ↔
      ∃ (θ : Voltage) (Z : Test θ) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧ RN.charge θ Z.a = Q ∧
        Exterior.ReissnerNordstrom (R).toComplete (radiation O (D) W U) Z ψ := by
  have H := fluxData C O Y h d he hs
  rw [←area C O Y h d,←energy C O Y h d (SkyFamily.local_cross_above C O Y h d)]
  exact H.charged_sheet (laws C O Y h d (SkyFamily.local_cross_above C O Y h d)) (marginal C O Y h d hp)
    (continuousData C O Y h d W U) hQ ((charge_integral C O Y h d W U).trans hq).symm

omit hq hQ

def Recovered (W U : EM.TwoForm) :=
  ∃ c k : ℝ, c^2 + k^2 = 1 ∧
    charge C (combine c k U W) = total C W U ∧ charge C (combine c (-k) W U) = 0 ∧
    ∃ O : Observer, (action O (Rest.momentum Y.m)).2 = 0 ∧
      ∃ (θ : Voltage) (Z : Test θ) (ψ : V3 → ℝ),
        Z.a = C.areaRadius ∧ RN.charge θ Z.a = total C W U ∧
        Exterior.ReissnerNordstrom (data C O Y h d).toComplete
          (radiation O (SkyFamily.affine C O Y h.solves d) (combine c (-k) W U) (combine c k U W)) Z ψ

theorem charged_bound :
    sqrt (‖(Rest.momentum Y.m).2‖^2 + (mCharged 0 (total C W U) C.areaRadius)^2) ≤
      (Rest.momentum Y.m).1 := by
  obtain ⟨c,k,hr,hq,_⟩ := normalize (charge C U) (charge C W)
  have hm : 0 < mCharged 0 (total C W U) C.areaRadius := mCharged_pos C.positive_area le_rfl
  have hb := optimize (Rest.momentum Y.m) (mul_pos two_pos hm)
    (fun O => mul_le_mul_of_nonneg_left (measured_bound C O Y h d he
      (hs.rotate hr) hp ((charge_combine _ _ _ _ _).trans hq) (Real.sqrt_nonneg _))
        (by norm_num))
  rwa [mul_div_cancel_left₀ _ (by norm_num)] at hb

theorem charged_bondi :
    let P := Rest.momentum Y.m
    let Q := total C W U
    let L := sqrt (‖P.2‖^2 + (mCharged 0 Q C.areaRadius)^2)
    ‖P.2‖ < P.1 ∧ L ≤ P.1 ∧ (P.1 = L ↔ Recovered C Y h d W U) ∧
      (C.areaRadius < Q → L < P.1) := by
  have hm : 0 < mCharged 0 (total C W U) C.areaRadius := mCharged_pos C.positive_area le_rfl
  have hb := charged_bound C Y h d he hs hp
  have ht : ‖(Rest.momentum Y.m).2‖ < (Rest.momentum Y.m).1 := by
    refine lt_of_lt_of_le ?_ hb
    rw [Real.lt_sqrt (norm_nonneg _)]
    exact lt_add_of_pos_right _ (sq_pos_of_pos hm)
  have hQ : 0 ≤ total C W U := Real.sqrt_nonneg _
  have hi := rest_iff (Rest.momentum Y.m) ht (mul_pos two_pos hm)
  rw [mul_div_cancel_left₀ _ (by norm_num)] at hi
  have hf : (Rest.momentum Y.m).1 = sqrt (‖(Rest.momentum Y.m).2‖^2 +
      (mCharged 0 (total C W U) C.areaRadius)^2) ↔ Recovered C Y h d W U := by
    rw [hi]
    constructor
    · rintro ⟨O,hO⟩
      obtain ⟨c,k,hr,hq,hw⟩ := normalize (charge C U) (charge C W)
      have hq' : charge C (combine c k U W) = total C W U :=
        (charge_combine _ _ _ _ _).trans hq
      exact ⟨c,k,hr,hq',(charge_combine _ _ _ _ _).trans hw,O,congrArg Prod.snd hO,
        (measured_iff C O Y h d he (hs.rotate hr) hp hq' hQ).mp (congrArg Prod.fst hO)⟩
    rintro ⟨c,k,hr,hq,-,O,hO,hg⟩
    exact ⟨O, Prod.ext ((measured_iff C O Y h d he (hs.rotate hr) hp hq hQ).mpr hg) hO⟩
  refine ⟨ht,hb,hf,fun hq => lt_of_le_of_ne hb ?_⟩
  intro hj
  obtain ⟨_,_,_,_,_,_,_,θ,Z,_,ha,hQ',_⟩ := hf.mp hj.symm
  apply hq.not_ge
  rw [←hQ',←ha]
  exact mul_le_of_le_one_left Z.ha.le θ.property.2

omit he hs
include h

lemma schwarzschild_observer :
    2 * (action O (Rest.momentum Y.m)).1 = C.areaRadius ↔
      ∃ (Z : Test uncharged) (ψ : V3 → ℝ), Exterior.Schwarzschild (R).toComplete Z ψ := by
  have hf := SkyFamily.local_cross_above C O Y h d
  have ht := (rays C O Y h d).rigidity (SkyFamily.regular Y h.solves)
    (laws C O Y h d hf) (marginal C O Y h d hp)
  rw [←energy C O Y h d hf,←area C O Y h d]
  exact ht.trans (exists_congr fun Z => Exterior.schwarzschild_sheet_iff
    (rays C O Y h d).optical_continuous Z)

lemma physical_bound : C.areaRadius ≤ 2 * (action O (Rest.momentum Y.m)).1 := by
  have hf := SkyFamily.local_cross_above C O Y h d
  rw [←energy C O Y h d hf,←area C O Y h d]
  exact (R).bound (laws C O Y h d hf) (marginal C O Y h d hp)

theorem uncharged_bondi :
    let P := Rest.momentum Y.m
    let L := sqrt (‖P.2‖^2 + (C.areaRadius/2)^2)
    ‖P.2‖ < P.1 ∧ L ≤ P.1 ∧ (P.1 = L ↔
      ∃ O : Observer, (action O P).2 = 0 ∧
        ∃ (Z : Test uncharged) (ψ : V3 → ℝ),
          Exterior.Schwarzschild (data C O Y h d).toComplete Z ψ) := by
  have hb := optimize (Rest.momentum Y.m) C.positive_area
    (fun O => physical_bound C O Y h d hp)
  have ht : ‖(Rest.momentum Y.m).2‖ < (Rest.momentum Y.m).1 := by
    refine lt_of_lt_of_le ?_ hb
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (Rest.momentum Y.m).2)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (lt_add_of_pos_right _ (sq_pos_of_pos (half_pos C.positive_area)))
  refine ⟨ht,hb,(rest_iff _ ht C.positive_area).trans ?_⟩
  refine exists_congr fun O => ?_
  rw [← schwarzschild_observer C O Y h d hp]
  constructor
  · intro ho
    exact ⟨congrArg Prod.snd ho,by rw [ho]; dsimp; ring⟩
  rintro ⟨ho,hq⟩
  exact Prod.ext (by dsimp; linarith) ho
end OnGraph

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
