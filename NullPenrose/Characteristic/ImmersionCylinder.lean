module

public import NullPenrose.Characteristic.ImmersionExpansions

/-!
# Extending a parametrized light sheet along its other null normal
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- A map of the cylinder into ambient coordinates with a chosen
transversal. Immersion and nullness are used only along the sheet. -/
structure Cylinder (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : Base → E
  n : Base → E
  smooth_e : ContDiff ℝ 7 e
  smooth_n : ContDiff ℝ 7 n

namespace Cylinder
variable (S : Cylinder E)

def L (z : Base) := fderiv ℝ S.e z (1,0)
def angular (z : Base) (v : V3) := fderiv ℝ S.e z (0,v)

def extend : Map4 E where
  f := fun p => S.e (foot p) + p.2.1 • S.n (foot p)
  smooth := by
    have hf : ContDiff ℝ 7 foot := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
    exact (S.smooth_e.comp hf).add ((contDiff_fst.comp contDiff_snd).smul (S.smooth_n.comp hf))

lemma on_sheet (z : Base) : S.extend.f (atH z) = S.e z := by simp [extend,foot,atH]

lemma derivative_on (z : Base) (a : Event) :
    S.extend.D (atH z) a = fderiv ℝ S.e z (foot a) + a.2.1 • S.n z := by
  have ha := affine_deriv (atH z) a
  have hu : HasDerivAt (fun t => foot (affineLine (atH z) a t)) (foot a) 0 :=
    ha.fst.prodMk ha.snd.snd
  have hf : foot (affineLine (atH z) a 0) = z := by rw [affine_zero]; rfl
  have he := (S.smooth_e.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hu hf.symm
  have hn := (S.smooth_n.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hu hf.symm
  have ha' : HasDerivAt (fun t => (affineLine (atH z) a t).2.1) a.2.1 0 := ha.snd.fst
  have hd := he.add (ha'.smul hn)
  have hr := derivative (S.extend.smooth.of_le (by norm_num)) (atH z) a
  exact hr.unique (hd.congr_deriv (by simp [Function.comp_apply,affine_zero,foot,atH]))

lemma generator (z : Base) : S.extend.D (atH z) ell = S.L z := by
  rw [S.derivative_on,show ell.2.1 = 0 by rfl,zero_smul,add_zero]
  rfl

lemma transverse (z : Base) : S.extend.D (atH z) other = S.n z := by
  rw [S.derivative_on,show foot other = 0 by rfl,show other.2.1 = 1 by rfl,
    map_zero,one_smul,zero_add]

lemma screen (z : Base) (v : V3) : S.extend.D (atH z) (horizontal v) = S.angular z v := by
  rw [S.derivative_on,show (horizontal v).2.1 = 0 by rfl,zero_smul,add_zero]
  rfl

end Cylinder

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
