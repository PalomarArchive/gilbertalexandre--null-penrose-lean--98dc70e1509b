module

public import NullPenrose.ShearedComplete.AffineQuartic
public import NullPenrose.ShearedComplete.AffineDipole
public import NullPenrose.Characteristic.SpacetimeSharpness

/-!
# Fixed-separation sharpness and quartic deficit on the measured sheets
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


namespace AffineSphere.Profile

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner


variable {T τ ε : ℝ}

def flat (hT : 0 < T) (hε : |ε| < 1) : Profile :=
  ⟨1,ε,T,one_pos,hε,hT⟩

variable (hT : 0 < T) (hε : |ε| < 1)

lemma flat_radius : (flat hT hε).S.aC = aCirc ε := by
  rw [initial_area,aCirc7 (flat hT hε).scale]
  exact one_mul _

lemma flat_energy (τ : ℝ) :
    ∫ ω, (flat hT hε).reading τ 0 ω ∂skyProb = twoEτ τ ε T := by
  rw [energy,avg_dens7 τ 0 (flat hT hε).scale (flat hT hε).time]
  simp [flat]

lemma flat_aspect (ω : ℝ × ℝ) :
    (flat hT hε).reading (1/3) 0 ω = P6 ε (nVec ω.1 ω.2 2) := by
  rw [measured,dens7_eq _ _ (flat hT hε).scale ((flat hT hε).large _).ne',
    dens6_eq (div_pos (flat hT hε).time (flat hT hε).scale)]
  simp [flat]

lemma flat_quartic :
    (∫ ω, (flat hT hε).reading (1/3) 0 ω ∂skyProb)^2 - (flat hT hε).S.aC^2 = 4*ε^4/5 := by
  rw [flat_radius,flat_energy,(tau_one_third_sharp.1 ε T).1,aCirc,area_avg,
    Real.sq_sqrt (by positivity)]
  ring


/-- The separation is prescribed before choosing the perturbation.
A single sheet gives the strict counterexample, the quartic excess and
the uniform fourth-order bound in the angular price expansion. -/
theorem fixed_separation (hT : 0 < T) (hτ : τ < 1/3) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ∃ P : Profile, P.T = T ∧ P.δ = 1 ∧ P.ε = ε ∧
        let E := ∫ ω, P.reading (1/3) 0 ω ∂skyProb
        let F := ∫ ω, P.reading τ 0 ω ∂skyProb
        Integrable (P.reading τ 0) skyProb ∧ Integrable (P.reading (1/3) 0) skyProb ∧
        F < P.S.aC ∧ P.S.aC < E ∧ E = 1+ε^2 ∧ E^2-P.S.aC^2 = 4*ε^4/5 ∧
        SkyMomentum.dipole (fun θ φ => P.reading (1/3) 0 (θ,φ)) = 0 ∧
        |F-E-(τ-1/3)*(6*ε^2/(1+T)^3)| ≤ C*ε^4 := by
  obtain ⟨ε₀,h₀,hsmall⟩ := tau_one_third_sharp.2 τ T hτ hT
  obtain ⟨C,hC,hcost⟩ := price_quartic hT
  refine ⟨min 1 ε₀,lt_min one_pos h₀,|τ-1/3| * C,mul_pos (abs_pos.mpr (sub_ne_zero.mpr hτ.ne)) hC,
    fun ε he hε => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hε
  let P := flat hT h₁
  refine ⟨P,rfl,rfl,rfl,P.integrable τ 0,P.integrable (1/3) 0,?_,?_,?_,
    flat_quartic hT h₁,?_,?_⟩
  · rw [flat_energy,flat_radius]; exact hsmall ε he h₂
  · rw [flat_energy,flat_radius]
    exact (tau_one_third_sharp.1 ε T).2 (abs_pos.mp he)
  · rw [flat_energy]; exact (tau_one_third_sharp.1 ε T).1
  · unfold P
    simp_rw [flat_aspect]
    exact flat_rest ε
  rw [flat_energy,flat_energy,(tau_one_third_sharp.1 ε T).1,twoEτ,add_sub_cancel_left,
    ←mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcost ε h₁.le) (abs_nonneg _)


open Horizon Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

theorem fixed_spacetime (hT : 0 < T) (hτ : τ < 1/3) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ∃ D : Segment, ContDiff ℝ (⊤ : ℕ∞) D.M.g ∧ (∀ x, D.T x = T) ∧
        D.Marginal ∧ D.NoFlux 0 ∧ D.geometry.EnergyCondition 0 ∧
        ∃ S : Sky D.geometry, Integrable (fun w : ℝ × ℝ => S.aspect τ 0 w.1 w.2) skyProb ∧
          let E := 2*S.energy 0
          let F := 2*(S.momentum τ 0).1
          F < D.geometry.aC ∧ D.geometry.aC < E ∧ E = 1+ε^2 ∧
          E^2-D.geometry.aC^2 = 4*ε^4/5 ∧ S.dipole 0 = 0 ∧
          |F-E-(τ-1/3)*(6*ε^2/(1+T)^3)| ≤ C*ε^4 := by
  obtain ⟨ε₀,h₀,C,hC,h⟩ := fixed_separation hT hτ
  refine ⟨ε₀,h₀,C,hC,fun ε he hε => ?_⟩
  obtain ⟨P,ht,-,-,hi,-,hp⟩ := h ε he hε
  refine ⟨P.spacetime 0,(P.extension 0).smooth,fun _ => ht,P.marginal 0,P.noFlux 0,
    P.energyCondition 0,P.sky 0,?_,?_⟩
  · simpa only [P.aspect] using hi
  have heq (a : ℝ) : 2*((P.sky 0).momentum a 0).1 =
      ∫ w, P.reading a 0 w ∂skyProb := by rw [P.momentum]; ring
  have hd : (P.sky 0).dipole 0 = SkyMomentum.dipole
      (fun θ φ => P.reading (1/3) 0 (θ,φ)) :=
    congrArg SkyMomentum.dipole (funext fun θ => funext fun φ => P.aspect _ _ θ φ)
  dsimp only
  rw [hd,P.area,heq,show 2*(P.sky 0).energy 0 = _ from heq (1/3)]
  exact hp

end AffineSphere.Profile


end

end NullPenrose.ShearedFit
