module

public import NullPenrose.Characteristic.CutMeasure

/-!
# The finite inequality from the original null cylinder

The initial area and every term of the final observation are evaluated
in the supplied spacetime. The hypotheses are two expansion signs
and the one-directional energy condition for its Einstein tensor.
The comparison signs and transport equations are derived.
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

open FiniteInequality
open NullPenrose.Uniformization (Exponent)

namespace Sky

variable {G : Geometry} (S : Sky G)

/-- The terminal scalar in the conformal parametrization. Its divergence
and norm use the inverse induced metric. -/
def flux (τ θ φ : ℝ) :=
  let x := nVec θ φ
  S.curvature θ φ + S.expansion S.outgoing θ φ * S.expansion S.normal θ φ / 2 +
    divS S.Z θ φ / S.R x ^ 2 + τ * (S.Z x ⬝ᵥ S.Z x) / S.R x ^ 2

def aspect (τ ν θ φ : ℝ) := S.R (nVec θ φ)^3 * (S.flux τ θ φ + ν)

theorem aspect_eq (ν : ℝ) : S.aspect (1/3) ν = S.measured ν := by
  funext θ φ
  dsimp only [aspect,flux,measured]
  rw [S.outgoing_expansion]
  field_simp [(S.R_pos (nVec θ φ)).ne']

def energy (ν : ℝ) := SkyMomentum.energy (S.aspect (1/3) ν)

def dipole (ν : ℝ) := SkyMomentum.dipole (S.aspect (1/3) ν)

end Sky

namespace Segment

variable (D : Segment) (S : Sky D.geometry) {ν : ℝ} (h : D.geometry.EnergyCondition ν)
include h

lemma aspect_normalized :
    S.aspect (1/3) ν = S.normalized.measured ν :=
  (S.aspect_eq _).trans (S.measured_eq (D.admissible h S))

theorem energy_integrable :
    Integrable (fun ω : ℝ × ℝ => S.aspect (1/3) ν ω.1 ω.2) skyProb := by
  rw [D.aspect_normalized S h]
  exact (D.admissible h S).energy_integrable

theorem dipole_integrable :
    Integrable (fun ω : ℝ × ℝ => S.aspect (1/3) ν ω.1 ω.2 •
      (WithLp.toLp 2 (nVec ω.1 ω.2) : FiniteInequality.E3)) skyProb := by
  rw [D.aspect_normalized S h]
  exact (D.admissible h S).dipole_integrable

theorem pair_integrable (v : V3) (t : ℝ) :
    Integrable (fun ω : ℝ × ℝ => Boost.fac v t (nVec ω.1 ω.2) *
      S.aspect (1/3) ν ω.1 ω.2) skyProb := by
  rw [D.aspect_normalized S h]
  exact (D.admissible h S).pair_integrable v t

theorem boosted (hν : 0 ≤ ν) (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * mν ν D.geometry.aC ≤ SkyMomentum.pair v t (S.aspect (1/3) ν) := by
  rw [D.aspect_normalized S h,← S.area]
  exact (D.admissible h S).boosted hν v hv t

theorem timelike (hν : 0 ≤ ν) : ‖S.dipole ν‖ < S.energy ν := by
  rw [Sky.energy,Sky.dipole,D.aspect_normalized S h]
  exact (D.admissible h S).timelike hν

theorem penrose (hν : 0 ≤ ν) :
    Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.geometry.aC ^ 2) ≤ S.energy ν := by
  rw [Sky.energy,Sky.dipole,D.aspect_normalized S h,← S.area]
  exact (D.admissible h S).penrose hν

theorem rigidity (hν : 0 ≤ ν) :
    S.energy ν = Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.geometry.aC ^ 2) ↔
      ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ S.normalized.Rest ν v t := by
  rw [Sky.energy,Sky.dipole,D.aspect_normalized S h,← S.area]
  exact (D.admissible h S).rigidity hν

omit h in
theorem near_round (α : Exponent) :
    ∃ ε > 0, ∀ D : Segment, ∀ r : ℝ, 0 ≤ r → r < ε → D.geometry.Close α r →
      ∀ ν : ℝ, 0 ≤ ν → D.geometry.EnergyCondition ν →
        ∃ S : Sky D.geometry,
          Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.geometry.aC ^ 2) ≤ S.energy ν ∧
          (S.energy ν = Real.sqrt (‖S.dipole ν‖ ^ 2 + mν ν D.geometry.aC ^ 2) ↔
            ∃ v : V3, ∃ t : ℝ, v ⬝ᵥ v = 1 ∧ S.normalized.Rest ν v t) := by
  obtain ⟨ε,hε,hu⟩ := Geometry.near_round α
  refine ⟨ε,hε,?_⟩
  intro D r hr hk hg ν hν he
  obtain ⟨S⟩ := hu D.geometry r hr hk hg
  exact ⟨S,D.penrose S he hν,D.rigidity S he hν⟩

end Segment

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
