module

public import NullPenrose.Restart.ExtensionNormalizeData

/-!
# Exact agreement on the open known side

The correction vanishes at every transverse coordinate over the known
leg, since every term removed from the fields is already zero there.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
    {G H : MetricFamily} {A T : PotentialFamily}
    {g g' : Coord → Mat} {a a' : Coord → Coord}
    {p : Coord} {i j : Bool} {b c : Index}

set_option maxHeartbeats 600000

namespace Adjust

lemma restore {M : Mat} (h : NullBlock 0 1 M) :
    screenPart M + dualPlane 0 = M := by
  ext r s
  rcases eq_or_ne r 0 with rfl|hr₀
  · simp [screenPart,dualPlane,not_u,h.transverse]; split <;> simp
  rcases eq_or_ne r 1 with rfl|hr₁
  · simp [screenPart,dualPlane,not_v,h.generator]; split <;> simp
  have hr := mem_screen.mpr ⟨hr₀,hr₁⟩
  rcases eq_or_ne s 0 with rfl|hs₀
  · rw [← h.symm.apply r 0]
    simp [screenPart,dualPlane,not_u,h.transverse,hr₁]
  rcases eq_or_ne s 1 with rfl|hs₁
  · rw [← h.symm.apply r 1]
    simp [screenPart,dualPlane,not_v,h.generator,hr₀]
  simp [screenPart,dualPlane,hr,hr₀,hr₁,mem_screen.mpr ⟨hs₀,hs₁⟩]

lemma metric_eq (h : NullBlock 0 1 (g (update p 0 0)))
    (ha : pdM g (update p 0 0) 0 1 1 = 0) : metric g p = g p := by
  rw [metric,rate,ha,mul_zero,freeze,add_assoc,restore h,sub_add_cancel]

lemma past_leg (hp : p ∈ Past O D) : update p 0 0 ∈ strip (O ∩ Iic 0) D := by
  have e : update p 0 0 = atPoint (angular p) (p 1) := by
    rw [replace_time]
    rw [← show update p (0:Index) 0 1 = p 1 by rfl,update_eq_self]
  rw [e]
  exact point_mem ⟨hp.1,hp.2.1.le⟩ hp.2.2

theorem agrees (s : GaugeExtension.UpperFields ν O D G A) :
    Agrees O D G A (fun i => metric (G i)) (fun i => potential (A i)) := by
  intro i q ht hv hx
  have hp := past_leg (O:=O) (D:=D) (p:=q) ⟨ht,hv,hx⟩
  refine ⟨(metric_eq (s.block i _ hp) (s.affine i _ hp)).symm,?_⟩
  change A i q = potential (A i) q
  rw [potential,freeze,(s.equations i _ hp).2,Pi.single_zero,sub_zero]


theorem block (hs : ∀ q, (g q).IsSymm) (hp : p 0 = 0)
    (hu : IsUnit (metric g p)) : NullBlock 0 1 (metric g p) where
  distinct := by decide
  unit := hu
  symm := symmetric hs p
  transverse r := by
    rw [on_leg hp]
    simp [screenPart,dualPlane,not_u]
    split <;> simp
  generator r := by
    rw [on_leg hp]
    simp [screenPart,dualPlane,not_v]
    split <;> simp

end Adjust

end Continuation

end NullPenrose.ShearedFit.RN.Pulse.Development
