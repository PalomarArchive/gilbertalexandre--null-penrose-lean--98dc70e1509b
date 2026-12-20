module

public import NullPenrose.Characteristic.BondiResidual

/-!
# Complete radiation laws in every Bondi rest sky

The charged comparison takes the very same affine sheet as the uncharged
comparison. It charges the original cut by the flux of the closed companion
form and measures the entire electric work from that single number.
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

def charge (C : Cut) (U : EM.TwoForm) :=
  ∫ x, C.radius (pt x) ^ 2 * initialFlux C U (pt x) ∂skyMeasure

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ} {W U : EM.TwoForm}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a)
  (d : SkyFamily.Differentiated X) (ha : ∀ x : Sph, a < C.radius (pt x))

local notation "D" => SkyFamily.affine C O Y h d
local notation "R" => data C O Y h d ha
local notation "A" => radiation O (D) W U

structure Verified (S : Complete) (F : RN.Radiation) (Q : ℝ) : Prop where
  regular : F.Regular
  electric : ContinuousOn F.electric (Ici 0 ×ˢ S2)
  magnetic : ContinuousOn F.magnetic (Ici 0 ×ˢ S2)
  initial : Q = ∫ ω, (S.X ω).ρ 0 * F.electric (0,RN.sky ω) ∂skyProb
  laws : ∀ {θ : Voltage} (Z : Test θ), F.Laws S Z Q

theorem Source.verified (hd : Source (Y.expansion h) (Radiation.fromFields X) W U a) :
    Verified (R).toComplete (A) (charge C U) := by
  let H := rays_of_fields C O Y h d ha
  have hc := C.covers O (S := Y.expansion h) d.toOrders.kappa ha
  have ht := regular O (D) W U H.chart hd.radiative
  have hv : (A).Closed (R).toComplete :=
    closed W U H hd.radiative (fun s hs x => hd.companion _ (hc.above hs.le x) x)
  have he : (A).netCharge (R).toComplete = charge C U := boost_flux C O Y h d ha U
  refine ⟨ht,flux_continuous O (D) U,flux_continuous O (D) W,he.symm,?_⟩
  intro θ Z
  rw [← he]
  exact hv.laws Z ht (fun ω _ hs _ => hd.cone ω H hs.le (hc.above hs.le (sourceAt O ω)))

end Light

end Rest.Affine.Transport

end

end NullPenrose.Uniformization.Bondi
