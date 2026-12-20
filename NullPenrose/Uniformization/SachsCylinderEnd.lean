module

public import NullPenrose.Uniformization.SachsCylinderCone

/-!
# Finite-integral Penrose bounds on a single spacetime sheet

The regularity and area hypotheses specify an exterior luminosity
foliation. The null constraints and mixed dominant inequality follow
from the metric and its Einstein tensor. Only distributional roundness
and one integral enter at infinity.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Foliation

open Jet
open Sachs.Metric (Dir Label)

variable {D : Cylinder} {a r : ℝ} {X : Fields} {L : D.Foliation a}

open scoped ContDiff

structure Exterior (X : Fields) (p : Ex) (a : ℝ) : Prop where
  round : ∀ i j (φ : Fit.E3 → ℝ), ContDiff ℝ ∞ φ →
    Tendsto (fun r => ∫ x : Sph,
      ((X.g i j).atPoint r x - sphere i j (pt x)) * φ (x:Fit.E3) ∂skyMeasure) atTop (𝓝 0)
  finite : IntegrableOn (Integral.energy X p.val) (Ioi a)

namespace Physical

variable {p : Ex} (H : L.Physical X) (E : Exterior X p a)
include H E

/-- No optical or matter balance equation is part of the hypotheses. -/
theorem solves (hd : D.Dominant) : X.Solves p a :=
  Integral.solves H.start (fun _ hr x =>
    ⟨H.symmetric hr x,H.normal hr x,H.area _ hr x,H.w_normal hr x,H.J_normal hr x,
     H.cone hr hd x⟩) (fun _ hr => H.connection_equation hr)
       (fun _ hr => H.luminosity_equation hr) E.round E.finite

open GeometricPullback

theorem bondi_penrose (hd : D.Dominant) :
    ∃ P : ℝ × Fit.E3, IntegrableOn (_root_.deriv X.normalized) (Ioi a) ∧
      Tendsto X.normalized atTop (𝓝 P) ∧
      ‖P.2‖ < P.1 ∧ Real.sqrt (‖P.2‖ ^ 2 + (D.areaRadius / 2) ^ 2) ≤ P.1 ∧
      (∃ e, X.AlignedFamily p e) ∧
      ∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P) := by
  have h := H.solves E hd
  obtain ⟨P,hb,hP,he,hf⟩ := H.represents.bondi_penrose h hd
  exact ⟨P,h.variation,hP,(H.represents.simple_bound h hP hd).1,hb,he,hf⟩

theorem charged_bondi_penrose {W V : EM.TwoForm} (hc : D.Charged W V) :
    ∃ P : ℝ × Fit.E3, IntegrableOn (_root_.deriv X.normalized) (Ioi a) ∧
      Tendsto X.normalized atTop (𝓝 P) ∧
      ‖P.2‖ < P.1 ∧
      Real.sqrt (‖P.2‖ ^ 2 + mCharged 0 (EM.initialCharge D.M W) D.areaRadius ^ 2) ≤ P.1 ∧
      (∃ e, X.AlignedFamily p e) ∧
      ∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P) := by
  have hd := charged_dominant hc
  have h := H.solves E hd
  obtain ⟨P,hb,hP,he,hf⟩ := H.represents.maxwell_bondi h hc H.matter
  exact ⟨P,h.variation,hP,(H.represents.simple_bound h hP hd).1,hb,he,hf⟩

end Physical

end Cylinder.Foliation

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
