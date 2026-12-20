module

public import NullPenrose.Uniformization.BondiAboveJets

/-!
# Joint smoothness of the fields appearing under angular derivatives

The ambient inverse is a cofactor polynomial and so extends smoothly,
even where the angular variables leave the physical sphere.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Fields

open GeometricPullback

variable (X : Fields)

lemma inverse_smooth (i j : Idx) :
    ContDiff ℝ ∞ (fun z : ℝ × V3 =>
      Ambient.inverse (X.g.atRadius z.1 - sphere) i j z.2) := by
  have hp (k l : Idx) : ContDiff ℝ ∞ (fun z : ℝ × V3 => sphere k l z.2) := by
    unfold sphere
    fun_prop
  have hd (k l : Idx) := (X.g k l).smooth.sub (hp k l)
  exact contDiff_const.add (((ContDiff.sum fun k _ => hd k k).mul (hp i j)).sub (hd i j))

def lifted (W : Form) (i : Idx) : Coeff where
  val z := Ambient.up (X.g.atRadius z.1) (W.atRadius z.1) i z.2
  smooth := ContDiff.sum fun k _ => (X.inverse_smooth i k).mul (W k).smooth

lemma rate_smooth (i j : Idx) :
    ContDiff ℝ ∞ (fun z : ℝ × V3 =>
      Ambient.raise (X.g.atRadius z.1 - sphere) (X.g.dot.atRadius z.1) i j z.2 / 2) :=
  (ContDiff.sum fun k _ => (X.inverse_smooth k i).mul (X.g.dot j k).smooth).div_const _

def acceleration : Coeff where
  val := Function.uncurry X.kappa
  smooth := (contDiff_fst.div_const _).mul
    ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (X.rate_smooth i j).mul (X.rate_smooth j i)).add (contDiff_const.mul X.j.smooth))

lemma square_smooth (W : Form) :
    ContDiff ℝ ∞ (fun z : ℝ × V3 => ∑ i, (W i).val z * (X.lifted W i).val z) :=
  ContDiff.sum fun i _ => (W i).smooth.mul (X.lifted W i).smooth

end Luminosity.Fields

end NullPenrose.Uniformization.Bondi
end
