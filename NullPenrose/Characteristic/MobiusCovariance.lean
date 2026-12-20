module

public import NullPenrose.Characteristic.MobiusMomentum

/-!
# Möbius covariance of the terminal four-momentum

The transformation is fixed by the two skies and is independent of
both parameters in the flux. In particular the squared mass agrees
for every pair of skies on the same spacelike cut.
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

namespace Mobius

namespace Relates

variable {G : Geometry} {A B : Sky G} {C : Conformal}
    (h : Relates A B C.f) {L : Lorentz}
    (hL : ∀ x ∈ S2, C.k x = (Boost.fac L.v L.t x)⁻¹ ∧
      C.f x = L.O (Boost.act L.v L.t x))
include h hL

lemma weighted (τ ν : ℝ) {x : V3} (hx : x ∈ S2) :
    C.k x ^ 2 • A.weighted τ ν (C.f x) = L.map (B.weighted τ ν x) := by
  obtain ⟨hk,hf⟩ := hL x hx
  have he := L.cone_eq hx
  rw [← hf] at he
  rw [Sky.weighted,Sky.weighted,map_smul,he,h.aspect hx τ ν,hk,smul_smul,smul_smul]
  congr 1
  field_simp [(Boost.fac_pos L.v L.t x).ne']

theorem momentum (τ ν : ℝ) : A.momentum τ ν = L.map (B.momentum τ ν) := by
  rw [A.momentum_eq,B.momentum_eq,map_smul,
    ← L.map.integral_comp_comm (B.weighted_integrable τ ν),h.change (A.weighted_cont τ ν)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    h.weighted hL τ ν (nVec_dot_self ω.1 ω.2))

end Relates

theorem covariance {G : Geometry} (A B : Sky G) :
    ∃ L : Lorentz,
      (∀ x ∈ S2, A.φ (L.O (Boost.act L.v L.t x)) = B.φ x) ∧
      (∀ τ ν, A.momentum τ ν = L.map (B.momentum τ ν)) := by
  let C := Transition.change A B
  have h := Transition.compatible A B
  obtain ⟨L,hL⟩ := C.classification
  exact ⟨L,fun x hx => by rw [← (hL x hx).2]; exact h.label x hx,h.momentum hL⟩

theorem mass_invariant {G : Geometry} (A B : Sky G) (τ ν : ℝ) :
    normSq (A.momentum τ ν) = normSq (B.momentum τ ν) := by
  obtain ⟨L,_,he⟩ := covariance A B
  rw [he,L.invariant]

theorem mass_eq {G : Geometry} (A B : Sky G) (ν : ℝ) :
    A.energy ν ^ 2 - ‖A.dipole ν‖ ^ 2 = B.energy ν ^ 2 - ‖B.dipole ν‖ ^ 2 := by
  rw [← A.invariant_mass,← B.invariant_mass,mass_invariant A B]

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
