module

public import NullPenrose.Restart.LongLegRealized
public import NullPenrose.Restart.CornerOpticalAtlas

/-!
# Closed stereographic windows and low-jet realization
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

open Metric Einstein

theorem common_box (i : Bool) (x : Plane) :
    x ∈ cover.common i i ↔ x 0 ∈ Icc (-(3/2)) (3/2) ∧ x 1 ∈ Icc (-(3/2)) (3/2) := by
  have he : cover.common i i = closedBall 0 (3/2) := by
    change angular i '' (Stereo.core i ∩ Stereo.core i) = _
    rw [inter_self,Stereo.core,image_image]
    simp only [angular_point,image_id']
  rw [he,mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 3/2)]
  simp only [Pi.zero_apply,Real.dist_eq,sub_zero,abs_le,Fin.forall_fin_two,mem_Icc]

theorem through_common (i : Bool) {V : ℝ} (hv : 0 < V)
    {p : Coord} (hp : p ∈ LegStrip 1 0 (Icc 0 V) (cover.common i i)) :
    Through 1 (LegStrip 1 0 (Icc 0 V) (cover.common i i)) p := by
  have hw : p 2 ∈ Icc (-(3/2)) (3/2) ∧ p 3 ∈ Icc (-(3/2)) (3/2) :=
    (common_box i _).mp hp.2.2
  intro k hk
  fin_cases k
  · apply (uniqueDiffOn_Icc hv (p 0) hp.2.1).mono
    intro t ht
    simp [LegStrip,fromChart,common_box,hp.1]
    exact ⟨ht,hw⟩
  · exact (hk rfl).elim
  · apply (uniqueDiffOn_Icc (by norm_num : -(3/2:ℝ) < 3/2) (p 2) hw.1).mono
    intro t ht
    simp [LegStrip,fromChart,common_box,hp.1]
    exact ⟨hp.2.1,ht,hw.2⟩
  apply (uniqueDiffOn_Icc (by norm_num : -(3/2:ℝ) < 3/2) (p 3) hw.2).mono
  intro t ht
  simp [LegStrip,fromChart,common_box,hp.1]
  exact ⟨hp.2.1,hw.1,ht⟩

namespace Data

variable (D : Data) {W : Set Plane} {V : ℝ} {B : GaugeData}
  {u : Slice → Value} (L : LegPatch 1 0 D.interval W D.metric D.potential)

theorem realized_of_fixed (i : Bool) (hv : 0 < V) (hu : ContDiff ℝ ∞ u)
    (h : ∀ p ∈ LegStrip 1 0 (Icc 0 V) (cover.common i i),
      Einstein.Fixed .u (L.fields i) u (fromChart p) ∧
      Einstein.Actual B D.ν u (fromChart p)) :
    D.Realized i (Einstein.metric u) (Einstein.potential u)
      (LegStrip 1 0 (Icc 0 V) (cover.common i i)) := by
  refine ⟨Einstein.metric_smooth hu,fun _ => metric_symm _,Einstein.potential_smooth hu,
    fun _ hp => hp.1,fun _ hp => D.interval_contains V hp.2.1,
    fun _ hp => through_common i hv hp,?_,?_,?_,?_,?_⟩
  · intro p hp
    simpa only [to_from,LegPatch.fields,metric_encode] using (h p hp).1.metric
  · intro p hp
    simpa only [to_from,LegPatch.fields,potential_encode] using (h p hp).1.potential
  · intro p hp k hk
    have he := (h p hp).1.shift k hk
    simp only [to_from,LegPatch.fields,metric_encode] at he
    exact he.trans (D.mixed i p k)
  · intro p hp
    have he := (h p hp).1.electric
    simp only [to_from,LegPatch.fields,potential_encode] at he
    refine he.trans ?_
    change pdA (D.potential i) p 1 0 = _
    rw [D.derivative i hp.1]
    rfl
  intro p hp
  simpa only [to_from] using (h p hp).2.physical

variable {O : Set ℝ} {G : MetricFamily} {A : PotentialFamily}
    {S : Stereo.Sources} {f w : Bool → Slice → Value} {d : ℝ}

theorem realized_from_pair (R : LegPatch 0 1 O W G A)
    (H : Stereo.Realized L R D.ν d V S f w) (hd : 0 < d) (hv : 0 < V) (i : Bool) :
    D.Realized i (Einstein.metric (w i)) (Einstein.potential (w i))
      (LegStrip 1 0 (Icc 0 V) (cover.common i i)) := by
  refine D.realized_of_fixed L (B := S.data i) i hv (H.physical.reduced.smooth i) ?_
  intro p hp
  have hz : fromChart p ∈ NullPenrose.Characteristic.Goursat.Transverse.slab d V
      (cover.common i i) :=
    ⟨show p 1 ∈ Icc 0 d by rw [hp.1];exact left_mem_Icc.mpr hd.le,hp.2.1,hp.2.2⟩
  exact ⟨(H.fixed i _ hz .u (by rw [to_from]; exact hp.1)).fixed,
    (H.physical.physical i _ hz).1⟩

end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
