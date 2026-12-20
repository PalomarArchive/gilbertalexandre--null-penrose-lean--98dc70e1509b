module

public import NullPenrose.Restart.ExtensionMomentumRicci

/-!
# The intrinsic Ricci terms depend only on the fields on the leg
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

variable {g g' : Coord → Mat} {p : Coord} {Ω : Set Coord} {i j k : Index}

namespace Frame

variable (F : Frame g Ω) (F' : Frame g' Ω) (h : EqOn g g' Ω) (hp : p ∈ Ω)
include F F' h hp

lemma partial_eq (hk : k ≠ 0) : pdM g p k = pdM g' p k := by
  ext i j
  exact (F.through p hp).partial hk (F.smooth i j) (F'.smooth i j)
    (fun _ hz => congrFun (congrFun (h hz) i) j) hp

lemma angular_eq (hk : k ∈ screen 0 1) (hi : i ≠ 0) (hj : j ≠ 0) :
    christoffel g p k i j = christoffel g' p k i j := by
  change gamma (g p)⁻¹ (pdM g p) k i j = gamma (g' p)⁻¹ (pdM g' p) k i j
  rw [← h hp]
  exact angular_same (F.jet hp) (fun _ hl => F.partial_eq F' h hp hl) hk hi hj

lemma contraction_eq (hk : k ≠ 0) :
    RadialChart.contraction (christoffel g p) k =
      RadialChart.contraction (christoffel g' p) k := by
  have he : christoffel g p = gamma (g p)⁻¹ (pdM g p) := rfl
  have he' : christoffel g' p = gamma (g' p)⁻¹ (pdM g' p) := rfl
  rw [he, he', (F.jet hp).ctrace, (F'.jet hp).ctrace, GaugeData.Leg.expansion,
    GaugeData.Leg.expansion, h hp, F.partial_eq F' h hp hk]

lemma gradient_eq (hi : i ≠ 0) :
    RadialChart.gradient (christoffel g) p 1 i =
      RadialChart.gradient (christoffel g') p 1 i := by
  have hd := Directional.sum (fun k => gamma_directional F.smooth (F.block p hp).unit i k k 1)
  have hd' := Directional.sum (fun k => gamma_directional F'.smooth (F'.block p hp).unit i k k 1)
  exact hd.pd_eq.trans (((F.through p hp).equal hi hd hd'
    (fun _ hz => F.contraction_eq F' h hz (by decide : (1:Index) ≠ 0)) hp).trans hd'.pd_eq.symm)

lemma angular_pd_eq (hk : k ∈ screen 0 1) (hi : i ≠ 0) :
    pd k (fun z => christoffel g z k 1 i) p = pd k (fun z => christoffel g' z k 1 i) p := by
  have hd := gamma_directional F.smooth (F.block p hp).unit k k 1 i
  have hd' := gamma_directional F'.smooth (F'.block p hp).unit k k 1 i
  exact hd.pd_eq.trans (((F.through p hp).equal (mem_screen.mp hk).1 hd hd'
    (fun _ hz => F.angular_eq F' h hz hk (by decide) hi) hp).trans hd'.pd_eq.symm)

theorem intrinsic_eq (hi : i ≠ 0) : intrinsic g p i = intrinsic g' p i := by
  have hv : (1:Index) ≠ 0 := by decide
  rw [intrinsic, intrinsic, F.gradient_eq F' h hp hi,
    Finset.sum_congr rfl (fun k hk => F.angular_pd_eq F' h hp (k := k) hk hi)]
  refine congrArg₂ (· - ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun k hk => ?_))
    (Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_)
  · rw [F.angular_eq F' h hp hk hv hi, F.contraction_eq F' h hp (mem_screen.mp hk).1]
  rw [F.angular_eq F' h hp hk hi (mem_screen.mp hl).1,
    F.angular_eq F' h hp hl hv (mem_screen.mp hk).1]

end Frame

end ExtensionMomentum
end NullPenrose.ShearedFit.RN.Pulse.Development
