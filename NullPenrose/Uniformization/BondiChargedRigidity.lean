module

public import NullPenrose.Uniformization.BondiRNSheet
public import NullPenrose.Uniformization.BondiSmoothEnd
public import NullPenrose.Characteristic.BondiDyonic

/-!
# Charged Bondi rigidity, including duality rotation

Every observer receives the same initial electric and magnetic
charges. The complete estimate applies after rotating their pair
to a single nonnegative electric charge. In a rest sky equality
is equivalent to the induced Reissner–Nordström sheet. In particular,
strict overcharge excludes equality, even at null infinity.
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

open NullPenrose.ChargedPenrose
open Luminosity NullPenrose.Potential.Schauder

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x)) (O : Observer)

namespace Light

variable {Q : ℝ} {A : RN.Radiation}

lemma continuousData (hv : Verified (data C O Y h d ha).toComplete A Q) :
    A.ContinuousData (data C O Y h d ha) := by
  let H := rays_of_fields C O Y h d ha
  have hr := SkyFamily.regular Y h
  refine ⟨H.joint_connection hr,fun ω => ?_,H.joint_incoming hr,H.joint_mixed hr,
    H.optical_continuous,hv.electric,hv.magnetic⟩
  exact (H.joint_outgoing hr).comp (f := fun t => (ω,t))
    (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨trivial,ht⟩)

variable (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))
  (hQ : 0 ≤ Q)

include hp hQ

theorem measured_observer (hv : Verified (data C O Y h d ha).toComplete A Q) :
    mCharged 0 Q C.areaRadius ≤ (action O (Rest.momentum Y.m)).1 := by
  let S := data C O Y h d ha
  obtain ⟨hl,he,hr,hp'⟩ := Compact.End.affine C Y h d ha O
  rw [←he,←hr]
  exact A.charged_bound S hv.regular hl (hp'.mpr hp) hQ hv.laws

theorem measured_observer_iff (hv : Verified (data C O Y h d ha).toComplete A Q) :
    (action O (Rest.momentum Y.m)).1 = mCharged 0 Q C.areaRadius ↔
      ∃ (θ : Voltage) (Z : Test θ) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧ RN.charge θ Z.a = Q ∧
        Exterior.ReissnerNordstrom (data C O Y h d ha).toComplete A Z ψ := by
  let S := data C O Y h d ha
  obtain ⟨hl,he,hr,hp'⟩ := Compact.End.affine C Y h d ha O
  have hc := continuousData C Y h d ha O hv
  have hq : A.InitialCharge S.toComplete Q := hv.initial
  rw [←he,←hr,A.charged_rigidity S hv.regular hl (hp'.mpr hp) hc hQ hq hv.laws]
  constructor
  · rintro ⟨θ,Z,hz⟩
    obtain ⟨ψ,hψ⟩ := (Exterior.reissner_nordstrom_iff hc.first A hv.regular).mp hz
    refine ⟨θ,Z,ψ,hz.rows.horizon.symm,?_,hψ⟩
    rw [←hz.rows.horizon]
    exact (hz.charge hc.electric hq).symm
  rintro ⟨θ,Z,ψ,-,-,hψ⟩
  exact ⟨θ,Z,(Exterior.reissner_nordstrom_iff hc.first A hv.regular).mpr ⟨ψ,hψ⟩⟩

theorem charged_invariant {F : Observer → RN.Radiation}
    (hf : ∀ O, Verified (data C O Y h d ha).toComplete (F O) Q) :
    sqrt (‖(Rest.momentum Y.m).2‖^2 + (mCharged 0 Q C.areaRadius)^2) ≤ (Rest.momentum Y.m).1 := by
  have hm : 0 < mCharged 0 Q C.areaRadius := mCharged_pos C.positive_area le_rfl
  have hb := optimize (Rest.momentum Y.m) (mul_pos two_pos hm)
    (fun O => mul_le_mul_of_nonneg_left
      (measured_observer C Y h d ha O hp hQ (hf O)) (by norm_num))
  rwa [mul_div_cancel_left₀ _ (by norm_num)] at hb

end Light

namespace Light

variable {W U : EM.TwoForm}

def Recovered (ha : ∀ x : Sph, a < C.radius (pt x)) (W U : EM.TwoForm) :=
  ∃ c k : ℝ, c^2+k^2=1 ∧
    charge C (combine c k U W) = total C W U ∧ charge C (combine c (-k) W U) = 0 ∧
    ∃ O : Observer, (action O (Rest.momentum Y.m)).2 = 0 ∧
      ∃ (θ : Voltage) (Z : Test θ) (ψ : V3 → ℝ),
        Z.a = C.areaRadius ∧ RN.charge θ Z.a = total C W U ∧
        Exterior.ReissnerNordstrom (data C O Y h d ha).toComplete
          (radiation O (SkyFamily.affine C O Y h d) (combine c (-k) W U) (combine c k U W)) Z ψ

lemma Recovered.le (hr : Recovered C Y h d ha W U) :
    total C W U ≤ C.areaRadius := by
  obtain ⟨_,_,_,_,_,_,_,θ,Z,_,ha,hq,_⟩ := hr
  rw [←hq,←ha]
  exact mul_le_of_le_one_left Z.ha.le θ.property.2

variable (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))
  (hs : Source (Y.expansion h) (Radiation.fromFields X) W U a)

include hp hs

theorem charged_rigidity :
    (Rest.momentum Y.m).1 = sqrt (‖(Rest.momentum Y.m).2‖^2 +
      (mCharged 0 (total C W U) C.areaRadius)^2) ↔ Recovered C Y h d ha W U := by
  have ht := (Compact.End.bound C Y h d ha hp).1
  have hQ : 0 ≤ total C W U := Real.sqrt_nonneg _
  have hm : 0 < mCharged 0 (total C W U) C.areaRadius := mCharged_pos C.positive_area le_rfl
  have he := rest_iff (Rest.momentum Y.m) ht (mul_pos two_pos hm)
  rw [mul_div_cancel_left₀ _ (by norm_num)] at he
  rw [he]
  constructor
  · rintro ⟨O,hO⟩
    obtain ⟨c,k,hc,he,hb⟩ := normalize (charge C U) (charge C W)
    have he' : charge C (combine c k U W) = total C W U :=
      (charge_combine _ _ _ _ _).trans he
    refine ⟨c,k,hc,he',(charge_combine _ _ _ _ _).trans hb,O,congrArg Prod.snd hO,?_⟩
    have hv := (hs.rotate hc).verified C O Y h d ha
    rw [he'] at hv
    exact (measured_observer_iff C Y h d ha O hp hQ hv).mp (congrArg Prod.fst hO)
  rintro ⟨c,k,hc,he,-,O,hO,hg⟩
  have hv := (hs.rotate hc).verified C O Y h d ha
  rw [he] at hv
  exact ⟨O,Prod.ext ((measured_observer_iff C Y h d ha O hp hQ hv).mpr hg) hO⟩

theorem charged_bondi :
    let P := Rest.momentum Y.m
    let Q := total C W U
    let L := sqrt (‖P.2‖^2 + (mCharged 0 Q C.areaRadius)^2)
    ‖P.2‖ < P.1 ∧ L ≤ P.1 ∧ (P.1 = L ↔ Recovered C Y h d ha W U) ∧
      (C.areaRadius < Q → L < P.1) := by
  obtain ⟨F,hF⟩ := hs.all_observers C Y h d ha
  have hb := charged_invariant C Y h d ha hp (Real.sqrt_nonneg _) hF
  have hr := charged_rigidity C Y h d ha hp hs
  refine ⟨(Compact.End.bound C Y h d ha hp).1,hb,hr,fun hq => lt_of_le_of_ne hb ?_⟩
  exact fun he => hq.not_ge ((hr.mp he.symm).le C Y h d ha)

end Light

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
