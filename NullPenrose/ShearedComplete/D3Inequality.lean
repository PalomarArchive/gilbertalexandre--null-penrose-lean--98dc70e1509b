module

public import NullPenrose.ShearedComplete.D3Matching
public import NullPenrose.ShearedComplete.D3Angular
public import NullPenrose.ShearedComplete.D3Equality

/-!
# Complete-ray square identity and equality for the abstract sheared cone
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


namespace Layered

variable (S : Layered)

/-- The fitted identity, valid for each solution of the moment equations.
The loss in the integrated gap is the squared norm of the anticonformal
part of the moment divided by the comparison length. -/
theorem squares (hl : S.toComplete.Laws) {Z : Test uncharged} {ζ : ℂ}
    (hf : S.toComplete.Matched Z ζ) :
    Integrable (S.toComplete.gap Z) skyProb ∧
    (∀ ω, IntegrableOn (S.toComplete.remainder Z ω) (Ioi 0)) ∧
    2*S.toComplete.energy - S.toComplete.area =
      (Z.a-S.toComplete.area)^2/(2*Z.a) + Z.a/2 * Complex.normSq ζ +
        ∫ ω, S.toComplete.lower ω + S.toComplete.gap Z ω ∂skyProb :=
  hf.squares hl S.cancellation

/-- The abstract sheared estimate on a complete end, including finitely
many clipped graph contributions. The datum contains no test vector,
first moment, integrability of the squares or Stokes assumption. -/
theorem bound (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure) :
    S.toComplete.area ≤ 2*S.toComplete.energy := by
  obtain ⟨_,_,hf⟩ := S.fit
  exact hf.bound hl S.cancellation hp

theorem iff_exact (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure) :
    2*S.toComplete.energy = S.toComplete.area ↔
      ∃ Z : Test uncharged, S.toComplete.Matched Z 0 ∧ Z.a = S.toComplete.area ∧
        (∀ x ∈ S2, S.p x = 0) ∧ ∀ᵐ ω ∂skyProb, S.toComplete.Exact Z ω := by
  constructor
  · intro he
    obtain ⟨Z,ζ,hf⟩ := S.fit
    obtain ⟨ha,hζ,hp₀,hE⟩ :=
      (S.toComplete.iff_exact Z hf hl S.cancellation hp).mp he
    exact ⟨Z,hζ ▸ hf,ha,hp₀,hE⟩
  · rintro ⟨Z,hf,ha,hp₀,hE⟩
    exact (S.toComplete.iff_exact Z hf hl S.cancellation hp).mpr ⟨ha,rfl,hp₀,hE⟩

end Layered

namespace D3Smooth

variable (S : D3Smooth)

theorem bound (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure) :
    S.toComplete.area ≤ 2*S.toComplete.energy :=
  S.layered.bound hl hp

theorem iff_exact (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure) :
    2*S.toComplete.energy = S.toComplete.area ↔
      ∃ Z : Test uncharged, S.toComplete.Matched Z 0 ∧ Z.a = S.toComplete.area ∧
        (∀ x ∈ S2, S.p x = 0) ∧ ∀ᵐ ω ∂skyProb, S.toComplete.Exact Z ω :=
  S.layered.iff_exact hl hp

end D3Smooth

end RN


end

end NullPenrose.ShearedFit
