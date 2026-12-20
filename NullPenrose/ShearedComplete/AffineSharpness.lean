module

public import NullPenrose.ShearedComplete.AffineMeasured

/-!
# Sharpness on the original sheet at every cosmological constant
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


namespace AffineSphere

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner

namespace Profile

variable (P : Profile)

lemma density_cont (τ ν : ℝ) : Continuous (dens7 τ ν P.δ P.ε P.T) := by
  have ht := div_pos P.time P.scale
  have he : dens7 τ ν P.δ P.ε P.T = fun x =>
      P.δ * (P6 P.ε x + (τ - 1 / 3) *
      (9 * P.ε ^ 2 * (1 + P.ε * x) ^ 6 * (1 - x ^ 2) /
        (P.T/P.δ + (1 + P.ε * x) ^ 2) ^ 3)) + ν * (P.δ * (1 + P.ε * x)^2)^3 := by
    funext x
    rw [dens7_eq τ ν P.scale (P.large x).ne',dens6_eq ht]
  rw [he]
  unfold P6
  fun_prop (disch := intro x; positivity)

lemma integrable (τ ν : ℝ) : Integrable (P.reading τ ν) skyProb := by
  have hi := ZonalCaps.integrable_comp
    (f := fun x => dens7 τ ν P.δ P.ε P.T (x 2))
    ((P.density_cont τ ν).comp (continuous_apply _))
  exact hi.congr (Eventually.of_forall fun ω => (P.measured τ ν ω).symm)

lemma energy (τ ν : ℝ) :
    ∫ ω, P.reading τ ν ω ∂skyProb = FiniteInequality.avg (dens7 τ ν P.δ P.ε P.T) := by
  simp_rw [P.measured]
  exact ZonalCaps.zonal_mean_north (P.density_cont τ ν)

lemma initial_area :
    P.S.aC = √(FiniteInequality.avg fun x => r7 P.δ P.ε 0 x ^ 2) := by
  have he (ω : ℝ × ℝ) : √(skyBlock P.S.q ω 0).det = r7 P.δ P.ε 0 (cos ω.1)^2 := by
    change √(block (axes ω) (P.S.q (0,nVec ω.1 ω.2))).det = _
    rw [← det_block (axes_frame ω)]
    exact P.volume ω 0
  simp only [ScreenMetric.aC,he]
  exact congrArg Real.sqrt (ZonalCaps.zonal_mean_north (F:=fun x => r7 P.δ P.ε 0 x ^ 2)
    (by unfold r7; fun_prop))

/-- Every smaller coefficient fails even with a constant affine time
cut, zero null current and zero initial transverse expansion. -/
theorem sharp {τ ν : ℝ} (hν : 0 ≤ ν) (hτ : τ < 1/3) :
    ∃ P : Profile, Integrable (P.reading τ ν) skyProb ∧
      (∫ ω, P.reading τ ν ω ∂skyProb) < P.S.aC + ν*P.S.aC^3 ∧
      P.S.aC + ν*P.S.aC^3 < (∫ ω, P.reading (1/3) ν ω ∂skyProb) := by
  obtain ⟨h,h'⟩ := tau_one_third_sharp_pos_nu ν hν
  obtain ⟨δ,T,ε,hδ,hT,hε,hε',h₁⟩ := h τ hτ
  let P : Profile := ⟨δ,ε,T,hδ,hε',hT⟩
  refine ⟨P,P.integrable τ ν,?_⟩
  rw [P.energy,P.initial_area,P.energy]
  exact ⟨h₁,h' δ T ε hδ hT hε hε'⟩

end Profile

end AffineSphere

end

end NullPenrose.ShearedFit
