module

public import NullPenrose.ShearedComplete.BandAttained
public import NullPenrose.Restart.ShortLegTwoSided

/-!
# # Sharp physical radius with complete finite angular readings

All four choices, with or without initial marginality and with or
without the requirement of an open smooth electrovacuum neighborhood,
have the same strict and unattained supremum.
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
open ZonalCaps

namespace Resolution

open RN.Pulse.Development RN.RadialChart
open RN.Pulse.Development.GaugeData.Leg
open NullPenrose.Characteristic.Goursat NullPenrose.Characteristic.Goursat.Chart
open Stereo
open scoped ContDiff

theorem sharp_physical_radius {ν Q R a₀ : ℝ} (hν : 0 ≤ ν) (hQ : 0 < Q)
    (hQa : Q < a₀) (haR : a₀ < R) (N : ℕ) :
    let E := a₀ + ν * a₀ ^ 3 + Q ^ 2 * (1 / a₀ - 1 / R)
    ∃ aplus ∈ Ioo a₀ R, aplus + ν * aplus ^ 3 = E ∧
      ∀ z v : Bool, IsLUB (physical ν Q E R N z v) aplus ∧ aplus ∉ physical ν Q E R N z v := by
  dsimp only
  obtain ⟨a, ha, he, u, G, hev, ht⟩ := prop_chresolution_exact hν hQ hQa haR N
  refine ⟨a, ha, he, fun z v => ?_⟩
  rw [← he]
  have ha' := (hQ.trans (hQa.trans ha.1)).le
  have hi : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Real.sqrt (smean fun x => u δ x ^ 2) ∈ physical ν Q (a + ν * a ^ 3) R N z v := by
    filter_upwards [hev] with δ hδ
    obtain ⟨hu, hg, _, hpt, _, _, hm⟩ := hδ
    obtain ⟨C, hν', hr, hu', hg'⟩ := Cuts.of_smooth ν (contDiff_infty.mp hu 2) hg.continuous
      (R := R) fun x hx => ⟨(hpt x hx).1, (hpt x hx).2.1⟩
    let A : Lens := ⟨C,by rwa [hu'],by rwa [hg']⟩
    rw [← hu', ← hν', ← hr]
    refine A.physically_attained ?_ (fun _ _ hl hb => A.leg.two_sided hl hb) z v
    change ∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N →
      smean (fun x => C.G x * MvPolynomial.eval x f) =
        Q * smean (fun x => MvPolynomial.eval x f) ∧
      (∫ w, chDensity C.ν C.R C.u C.G w.1 w.2 * ChargedResolution.test f w ∂skyProb) =
        (a + C.ν*a^3) * smean (fun x => MvPolynomial.eval x f)
    rw [hu', hg', hν', hr]
    exact hm
  have hl : ∀ b ∈ physical ν Q (a + ν * a ^ 3) R N z v, b < a :=
    fun _ hb => ChargedPenrose.aC_lt_aplus hν ha' (physical_strict hν hQ (hQ.trans (hQa.trans haR)) hb)
  refine ⟨⟨fun b hb => (hl b hb).le,fun y hy => ?_⟩,fun h => lt_irrefl a (hl a h)⟩
  exact le_of_tendsto ht (hi.mono fun _ hx => hy hx)


end Resolution


end

end NullPenrose.ShearedFit
