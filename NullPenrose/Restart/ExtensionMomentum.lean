module

public import NullPenrose.Restart.ExtensionMomentumTangential
public import NullPenrose.Restart.ExtensionMomentumTrace
public import NullPenrose.Restart.ExtensionGaussCurrent

/-!
# The longitudinal and mixed Einstein equations after correction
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

variable {g : Coord → Mat} {X : Coord → Coord} {w : Coord → ℝ}
  {p : Coord} {Ω : Set Coord} {i : Index}

/-- The generator row of the added normal derivative. -/
def shift (X : Coord → Coord) (i : Index) (p : Coord) :=
  if i ∈ screen 0 1 then X p i else 0

lemma smooth_shift (hX : ContDiff ℝ ∞ X) (i : Index) : ContDiff ℝ ∞ (shift X i) := by
  unfold shift
  split_ifs
  · exact contDiff_pi.mp hX i
  exact contDiff_const

namespace Frame

variable (F : Frame g Ω) (hX : ContDiff ℝ ∞ X) (hw : ContDiff ℝ ∞ w)
include F

lemma adjust_on (X : Coord → Coord) (w : Coord → ℝ) :
    EqOn (ExtensionMomentum.adjust g X w) g Ω := fun _ hz => adjust_value _ _ _ (F.axis _ hz)

include hX hw
variable (hp : p ∈ Ω)
include hp

lemma adjust_shift (i : Index) :
    pdM (ExtensionMomentum.adjust g X w) p 0 1 i = pdM g p 0 1 i + shift X i p := by
  rw [adjust_pd F.smooth hX hw (F.axis p hp)]
  simp [correction, shift, not_v]

lemma adjust_shift_pd (i : Index) :
    pd 1 (fun z => pdM (ExtensionMomentum.adjust g X w) z 0 1 i) p =
      pd 1 (fun z => pdM g z 0 1 i) p + pd 1 (shift X i) p := by
  have hd := (Directional.of_smooth (p := p) (pdM_smooth F.smooth 0 1 i) 1).add
    (Directional.of_smooth (smooth_shift hX i) 1)
  exact (F.through p hp).equal (by decide : (1:Index) ≠ 0)
    (Directional.of_smooth (pdM_smooth (F.adjust hX hw).smooth 0 1 i) 1) hd
    (fun _ hz => F.adjust_shift hX hw hz i) hp

lemma generator_change (a : Coord → Coord) (ν : ℝ) (hi : i ≠ 0) :
    EinsteinResidual (ExtensionMomentum.adjust g X w) a ν p 1 i = EinsteinResidual g a ν p 1 i +
      (pd 1 (shift X i) p + theta g p * shift X i p) / 2 := by
  have F' := F.adjust hX hw
  rw [EinsteinResidual, EinsteinResidual, adjust_value _ _ _ (F.axis p hp),
    F'.ricci_generator hp hi, F.ricci_generator hp hi, F'.intrinsic_eq F (F.adjust_on X w) hp hi,
    F.adjust_shift_pd hX hw hp, F.adjust_shift hX hw hp, F.adjust_theta hX hw hp]
  ring

theorem focus (a : Coord → Coord) (ν : ℝ) :
    EinsteinResidual (ExtensionMomentum.adjust g X w) a ν p 1 1 =
      EinsteinResidual g a ν p 1 1 := by
  rw [F.generator_change hX hw hp a ν (by decide : (1:Index) ≠ 0),
    show shift X 1 = fun _ => 0 by funext; simp [shift, not_v],
    Profile.constant_derivative]
  ring

theorem momentum (a : Coord → Coord) (ν : ℝ) (i : Index) (hi : i ∈ screen 0 1) :
    EinsteinResidual (ExtensionMomentum.adjust g X w) a ν p 1 i =
      EinsteinResidual g a ν p 1 i + (pd 1 (fun z => X z i) p + theta g p * X p i) / 2 := by
  rw [F.generator_change hX hw hp a ν (mem_screen.mp hi).1,
    show shift X i = fun z => X z i by funext; simp [shift, hi]]

theorem gauss (a : Coord → Coord) :
    current4 (ExtensionMomentum.adjust g X w) (exterior a) p 1 =
      current4 g (exterior a) p 1 :=
  ExtensionGauss.invariant (F.adjust hX hw) F (F.adjust_on X w) a hp

/-- The two successive inhomogeneous transport equations suffice to
restore all constraints at this point. -/
theorem constraints (a : Coord → Coord) (ν : ℝ)
    (hf : EinsteinResidual g a ν p 1 1 = 0)
    (he : current4 g (exterior a) p 1 = 0)
    (hm : ∀ i ∈ screen 0 1,
      pd 1 (fun z => X z i) p + theta g p * X p i = -2 * EinsteinResidual g a ν p 1 i)
    (ht : pd 1 w p + theta g p * w p =
      -cross (ExtensionMomentum.adjust g X 0) a ν p / 2) :
    Constraints 0 1 (ExtensionMomentum.adjust (ExtensionMomentum.adjust g X 0) 0 w) a ν p := by
  have F' := F.adjust (w := 0) hX contDiff_const
  constructor
  · rw [F'.focus (X := 0) contDiff_const hw hp, F.focus (w := 0) hX contDiff_const hp, hf]
  · intro i hi
    rw [F'.momentum (X := 0) contDiff_const hw hp a ν i hi,
      F.momentum (w := 0) hX contDiff_const hp a ν i hi, hm i hi]
    simp only [Pi.zero_apply, Profile.constant_derivative]
    ring
  · change cross _ a ν p = 0
    rw [F'.trace hw hp, F.adjust_theta (w := 0) hX contDiff_const hp, ht]
    ring
  rw [F'.gauss (X := 0) contDiff_const hw hp, F.gauss (w := 0) hX contDiff_const hp, he]

end Frame

end ExtensionMomentum
end NullPenrose.ShearedFit.RN.Pulse.Development
