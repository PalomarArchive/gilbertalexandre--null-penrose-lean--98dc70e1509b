module

public import NullPenrose.Characteristic.SkyObservable

/-!
# Charged four-momentum and its Lorentz covariance

The reciprocal boosts of the two physical normals cancel in each
electromagnetic measurement. A single Lorentz action therefore carries
all charged and uncharged momenta between two arbitrary skies.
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

namespace Affine

open EM Mobius

lemma Mobius.Relates.normalField {G : Geometry} {A B : Sky G} {C : Conformal}
    (h : Relates A B C.f) (W : TwoForm) {x : V3} (hx : x ∈ S2) :
    B.normalField W x = A.normalField W (C.f x) := by
  rw [Sky.normalField,Sky.normalField,h.outgoing hx,h.normal hx,← h.cut hx,
    map_smul,map_smul,smul_apply,smul_inv_smul₀ (C.pos x).ne']

def chargedScalar (G : Geometry) (W U : TwoForm) (τ ν : ℝ) : Mobius.Scalar G where
  val A x := A.fluxAt τ x + ν + (A.normalField W x ^ 2 + A.normalField U x ^ 2)
  continuous A := ((A.fluxAt_cont τ).add continuous_const).add
    (((A.normalField_C1 W).continuous.pow 2).add ((A.normalField_C1 U).continuous.pow 2))
  transform h _ hx := by rw [h.flux hx,h.normalField W hx,h.normalField U hx]

namespace Sky

variable {G : Geometry} (S : Sky G) (W U : TwoForm) (τ ν : ℝ)

def chargedAt (θ φ : ℝ) :=
  let x := nVec θ φ
  S.aspect τ ν θ φ + S.R x ^ 3 * (S.normalField W x ^ 2 + S.normalField U x ^ 2)

lemma polar_charged : (chargedScalar G W U τ ν).polar S = S.chargedAt W U τ ν := by
  funext θ φ
  dsimp only [chargedAt,Scalar.polar,Scalar.density,chargedScalar]
  rw [S.flux_polar,mul_add]
  rfl

lemma chargedAt_cont : C2 (S.chargedAt W U τ ν) :=
  (S.polar_charged W U τ ν) ▸ (chargedScalar G W U τ ν).polar_cont S

def chargedMomentum : Four := (SkyMomentum.energy (S.chargedAt W U τ ν),
  WithLp.ofLp (SkyMomentum.dipole (S.chargedAt W U τ ν)))

lemma momentum_charged :
    (chargedScalar G W U τ ν).momentum S = S.chargedMomentum W U τ ν := by
  rw [Scalar.momentum,S.polar_charged]
  rfl

lemma charged_observed {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    SkyMomentum.pair v t (S.chargedAt W U τ ν) =
      2 * SkyMomentum.energy (((Lorentz.observer hv t).relabel S).chargedAt W U τ ν) := by
  rw [← S.polar_charged,← Sky.polar_charged]
  exact (chargedScalar G W U τ ν).observed S hv t

end Sky

theorem Mobius.charged_covariance {G : Geometry} (A B : Sky G) :
    ∃ L : Lorentz,
      (∀ x ∈ S2, A.φ (L.O (Boost.act L.v L.t x)) = B.φ x) ∧
      (∀ τ ν, A.momentum τ ν = L.map (B.momentum τ ν)) ∧
      (∀ W U τ ν, A.chargedMomentum W U τ ν = L.map (B.chargedMomentum W U τ ν)) := by
  let C := Transition.change A B
  have h := Transition.compatible A B
  obtain ⟨L,hL⟩ := C.classification
  refine ⟨L,fun x hx => by rw [← (hL x hx).2]; exact h.label x hx,h.momentum hL,?_⟩
  intro W U τ ν
  rw [← A.momentum_charged,← B.momentum_charged]
  exact (chargedScalar G W U τ ν).covariance h hL

theorem Mobius.charged_mass {G : Geometry} (A B : Sky G) (W U : TwoForm) (τ ν : ℝ) :
    SkyMomentum.energy (A.chargedAt W U τ ν) ^ 2 - ‖SkyMomentum.dipole (A.chargedAt W U τ ν)‖ ^ 2 =
      SkyMomentum.energy (B.chargedAt W U τ ν) ^ 2 - ‖SkyMomentum.dipole (B.chargedAt W U τ ν)‖ ^ 2 := by
  have h := (chargedScalar G W U τ ν).invariant A B
  rwa [Scalar.momentum_sq,Scalar.momentum_sq,A.polar_charged,B.polar_charged] at h

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
