module

public import NullPenrose.ShearedComplete.FitUpgrade
public import NullPenrose.ShearedComplete.AtomTheorem
public import NullPenrose.ShearedComplete.D2Theorem

/-!
# Half-Hölder Hessians on data with graph crossings
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open AngularRegularity

namespace Atom

namespace Free

open AngularRegularity

variable (S : Free) {Z : Test uncharged} {ζ : ℂ}

lemma equations (hf : S.toComplete.Matched Z ζ) :
    Equations Z ζ S.u (S.atlas.total Probe.trace Z.a) (S.atlas.total Probe.twist Z.a) := by
  have he (ω : Angle) := S.beam_moment Z ω
  refine ⟨fun ω => ?_,fun ω => ?_⟩
  · exact (he ω).1.symm.trans (congrArg Complex.re (hf.plus ω))
  exact (he ω).2.symm.trans (congrArg Complex.im (hf.plus ω))

lemma improve_holder (hf : S.toComplete.Matched Z ζ) :
    ∃ Y, Improved S.toComplete Z ζ Y ∧ HolderField Y.b := by
  obtain ⟨m,_,F,G,hF,hG⟩ := S.atlas.both_admit one_pos
  exact AngularRegularity.holder hf (S.equations hf)
    (coefficients_kernel S.delay F G hF hG)

theorem fit_holder : ∃ (Z : Test uncharged) (ζ : ℂ), S.toComplete.Matched Z ζ ∧
    HolderField Z.b := by
  obtain ⟨_,ζ,hf⟩ := S.fit
  obtain ⟨Y,hy,hh⟩ := S.improve_holder hf
  exact ⟨Y,ζ,hy.2.2,hh⟩

end Free

namespace Sheet

variable (S : Sheet)

/-- At a finite collection of graph singularities, including intersections,
the fitted field admits a C² representative with half-Hölder Hessian on
the sky. The moment equations, radius, and complex constant are preserved. -/
theorem improve_holder {Z : Test uncharged} {ζ : ℂ} (hf : S.complete.Matched Z ζ) :
    ∃ Y, Improved S.complete Z ζ Y ∧ HolderField Y.b := by
  obtain ⟨B⟩ := S.exterior_exists
  exact B.free.improve_holder hf

theorem fit_holder : ∃ (Z : Test uncharged) (ζ : ℂ), S.complete.Matched Z ζ ∧
    HolderField Z.b := by
  obtain ⟨B⟩ := S.exterior_exists
  exact B.free.fit_holder

end Sheet

end Atom

theorem D2.Datum.fit_holder (S : D2.Datum) :
    ∃ (Z : Test uncharged) (ζ : ℂ), S.complete.Matched Z ζ ∧ HolderField Z.b :=
  S.layered.fit_holder

end RN


end

end NullPenrose.ShearedFit
