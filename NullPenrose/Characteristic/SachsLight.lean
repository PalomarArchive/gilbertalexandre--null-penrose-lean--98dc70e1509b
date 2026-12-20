module

public import NullPenrose.Characteristic.SachsResidual

/-!
# The complete charged comparison from a Bondi–Sachs spacetime

After identifying the luminosity variables by restriction of the spacetime
curvature, each affine observer receives a closed electric equation, a
residual dominant cone and a common conserved charge. All improper work
integrals and their value are conclusions.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky
open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.Characteristic.RotRay NullPenrose.NonzeroImpactAndBalance
open Tensor Horizon Horizon.Gaussian RN
open Collar (atH ell horizontal Tan)
open NullPenrose.ShearedSkyTransport (divZS)

namespace Rest.Affine.Transport

open Luminosity

namespace Light

variable {M : Sachs.Metric} {W U : EM.TwoForm} {a : ℝ}
  {X : Luminosity.Fields} {p : Ex} (Y : Smooth.Orders X) (h : X.Solves p a)
  (H : M.Restriction X a) (hs : Electromagnetic M W U X a)

include H hs

theorem Electromagnetic.source :
    Source (Y.expansion h) (Radiation.fromFields X) W U a := by
  refine ⟨hs.field,hs.companion,?_,?_,hs.radiative,hs.dual_radiative⟩
  · intro r hr x
    obtain ⟨u,v,F,ho,hd,_⟩ := hs.null r hr x
    exact hodge_screen (H.regular.start.trans hr) F ho hd (SkyFamily.geometry Y h x hr) rfl
  intro r hr x
  obtain ⟨u,v,F,ho,hd,he⟩ := hs.null r hr x
  exact energy.remaining H hr F ho hd h (SkyFamily.geometry Y h x hr) he

theorem Electromagnetic.verified (C : Cut)
    (d : SkyFamily.Differentiated X) (ha : ∀ x : Sph, a < C.radius (pt x)) :
    ∃ F : Observer → RN.Radiation,
      ∀ O, Verified (data C O Y h d ha).toComplete (F O) (total C W U) :=
  (hs.source Y h H).all_observers C Y h d ha

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
