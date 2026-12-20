module

public import NullPenrose.ShearedComplete.ResolutionCompetitors

/-!
# The unattained least upper bound at each finite angular resolution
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open scoped ContDiff

namespace Resolution

open ZonalCaps

/-- The same upper endpoint occurs in the full comparison class, which
allows arbitrary shear, and already among smooth pure electric examples. -/
theorem sharp_radius {ν Q R a₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q)
    (hQa : Q < a₀) (haR : a₀ < R) (N : ℕ) :
    let E := a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R)
    ∃ aplus ∈ Ioo a₀ R, aplus + ν * aplus ^ 3 = E ∧
      ∀ z : Bool, IsLUB (attainable ν Q E R N z) aplus ∧ aplus ∉ attainable ν Q E R N z := by
  dsimp only
  obtain ⟨a, ha, he, u, G, hev, ht⟩ := prop_chresolution_exact hν hQ hQa haR N
  refine ⟨a, ha, he, fun z => ?_⟩
  rw [← he]
  have ha' := (hQ.trans (hQa.trans ha.1)).le
  have hi : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Real.sqrt (smean fun x => u δ x ^ 2) ∈ attainable ν Q (a + ν * a ^ 3) R N z := by
    filter_upwards [hev] with δ hδ
    obtain ⟨hu, hg, _, hpt, _, _, hm⟩ := hδ
    obtain ⟨C, hν', hr, hu', hg'⟩ := Cuts.of_smooth ν (contDiff_infty.mp hu 2) hg.continuous
      (R := R) fun x hx => ⟨(hpt x hx).1, (hpt x hx).2.1⟩
    let A : Lens := ⟨C,by rwa [hu'],by rwa [hg']⟩
    rw [← hu', ← hν', ← hr]
    apply A.attains
    change ∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N →
      smean (fun x => C.G x * MvPolynomial.eval x f) =
        Q * smean (fun x => MvPolynomial.eval x f) ∧
      (∫ w, chDensity C.ν C.R C.u C.G w.1 w.2 * ChargedResolution.test f w ∂skyProb) =
        (a + C.ν*a^3) * smean (fun x => MvPolynomial.eval x f)
    rw [hu', hg', hν', hr]
    exact hm
  have hl : ∀ b ∈ attainable ν Q (a + ν * a ^ 3) R N z, b < a :=
    fun _ hb => ChargedPenrose.aC_lt_aplus hν ha' (attainable_lt hν hQ (hQ.trans (hQa.trans haR)) hb)
  refine ⟨⟨fun b hb => (hl b hb).le,fun y hy => ?_⟩,fun h => lt_irrefl a (hl a h)⟩
  exact le_of_tendsto ht (hi.mono fun _ hx => hy hx)

end Resolution

end

end NullPenrose.ShearedFit
