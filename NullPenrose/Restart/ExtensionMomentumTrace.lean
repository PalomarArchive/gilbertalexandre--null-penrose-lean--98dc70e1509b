module

public import NullPenrose.Restart.ExtensionMomentumAdjust
public import NullPenrose.Characteristic.LegPropagation

/-!
# An affine correction for the transverse Einstein trace
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData (gamma Directional)
open GaugeData.Leg

namespace ExtensionMomentum

variable {g : Coord → Mat} {w : Coord → ℝ} {p : Coord} {Ω : Set Coord}

namespace Frame

variable (F : Frame g Ω) (hw : ContDiff ℝ ∞ w)
include F hw

lemma joined : Joined 0 1 (ExtensionMomentum.adjust g 0 w) g Ω := by
  have F' := F.adjust (X := 0) contDiff_const hw
  refine ⟨F'.smooth, F.smooth, F.through, fun z hz => adjust_value _ _ _ (F.axis z hz),
    ?_, F.affine⟩
  intro z hz
  refine ⟨F'.jet hz, ?_, fun _ hk => F.tangent contDiff_const hw hz hk, ?_⟩
  · rw [adjust_value _ _ _ (F.axis z hz)]
    exact F.jet hz
  intro i hi
  rw [adjust_pd (X := 0) F.smooth contDiff_const hw (F.axis z hz)]
  simp [correction, not_v]

lemma incoming_change (hp : p ∈ Ω) :
    incoming 0 1 (ExtensionMomentum.adjust g 0 w) p = incoming 0 1 g p + w p := by
  have he (i : Index) (hi : i ∈ screen 0 1) (j : Index) (hj : j ∈ screen 0 1) :
      pdM (ExtensionMomentum.adjust g 0 w) p 0 i j = pdM g p 0 i j + w p * g p i j := by
    rw [adjust_pd (X := 0) F.smooth contDiff_const hw (F.axis p hp), ite_eq_left rfl,
      correction_angular _ _ _ hi hj]
  rw [incoming_eq, incoming_eq, GaugeData.Leg.expansion, GaugeData.Leg.expansion,
    adjust_value _ _ _ (F.axis p hp), trace_congr he,
    trace_add 0 1 (g p) (fun i j => pdM g p 0 i j),
    trace_smul 0 1 (g p) _ (fun i j => g p i j), (F.block p hp).trace_metric]
  ring

lemma incoming_mixed (hp : p ∈ Ω) :
    pd 1 (incoming 0 1 (ExtensionMomentum.adjust g 0 w)) p =
      pd 1 (incoming 0 1 g) p + pd 1 w p := by
  have F' := F.adjust (X := 0) contDiff_const hw
  exact (F.through p hp).equal (by decide : (1:Index) ≠ 0)
    (incoming_pd F'.smooth (F'.jet hp))
    ((incoming_pd F.smooth (F.jet hp)).add (Directional.of_smooth hw 1))
    (fun _ hz => F.incoming_change hw hz) hp

theorem trace (hp : p ∈ Ω) (a : Coord → Coord) (ν : ℝ) :
    cross (ExtensionMomentum.adjust g 0 w) a ν p =
      cross g a ν p + 2 * (pd 1 w p + theta g p * w p) := by
  have h := (F.joined hw).ricci_trace hp
  rw [F.incoming_change hw hp, F.incoming_mixed hw hp] at h
  have ht := F.adjust_theta (X := 0) contDiff_const hw hp
  unfold theta at ht
  rw [ht] at h
  have he (i j : Index) :
      EinsteinResidual (ExtensionMomentum.adjust g 0 w) a ν p i j -
        EinsteinResidual g a ν p i j =
      ricci (ExtensionMomentum.adjust g 0 w) p i j - ricci g p i j := by
    rw [EinsteinResidual, EinsteinResidual, adjust_value _ _ _ (F.axis p hp)]; ring
  rw [← show (fun i j => EinsteinResidual (ExtensionMomentum.adjust g 0 w) a ν p i j -
    EinsteinResidual g a ν p i j) = _ from funext fun i => funext (he i),
    trace_sub, adjust_value _ _ _ (F.axis p hp)] at h
  rw [cross, cross, adjust_value _ _ _ (F.axis p hp), theta]
  linarith only [h]

end Frame

end ExtensionMomentum
end NullPenrose.ShearedFit.RN.Pulse.Development
