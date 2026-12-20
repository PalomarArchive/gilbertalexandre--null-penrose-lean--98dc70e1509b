module

public import NullPenrose.Uniformization.FGScreenIdentification
public import NullPenrose.Uniformization.FGTerminalScale

/-!
# Matched AdS comparison on a common affine sheet

The original screen metric supplies the null constraints, and the terminal
normal pair is compared to the FG graph in an arbitrary positive gauge.
Compute the initial area using the derived angular change of variables.
A single sequence suffices for rigidity while the flux limits hold along
the full approach to the boundary.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.Characteristic.Momentum.Screen (Base)
open Rest AngularFlow

namespace LastCut
variable {A : Data} {B : A.Atlas} {G : A.GeneratorFlow 1} {O : Observer} {P : Sheet}
  {z : ℝ}

def backToSky (C : B.Coordinates z) (O : Observer) (G : A.GeneratorFlow 1) : Diffeo :=
  ((celestial O).comp (G.backward z)).comp C.diffeo.symm

lemma backToSky_oriented (C : B.Coordinates z) (O : Observer) (G : A.GeneratorFlow 1) :
    (backToSky C O G).Oriented :=
  ((celestial_oriented O).comp (G.oriented z)).comp C.oriented.symm

/-- The finite strip induces the measured FG cut at its endpoint and
describes the same physical sheet in the original common affine parameter.
The affine scale is a function of angle only. -/
structure Consistent (B : A.Atlas) (O : Observer) (G : A.GeneratorFlow 1) (P : Sheet)
    (z : ℝ) (S : ScreenMetric) (W : Base → V3) (e : Base → ℝ) (p₀ : V3 → ℝ) : Prop where
  regular : ContDiff ℝ 1 W
  matter : Continuous e
  initial : Continuous p₀
  dominant : S.Dominant W e
  trapped : ∀ x ∈ S2, 0 ≤ p₀ x
  match_cut : ∃ (C : B.Coordinates z) (σ : Scalar),
    Matching C S W (S.prescribed W e p₀ A.nu) σ ∧
      Nonempty (Rest.Screen.Identification P S W e p₀ (backToSky C O G))

/-- Flux limits and intrinsic rigidity on the original sheet. -/
def BoundaryLaw (A : Data) (P : Sheet) (S : ℝ → ScreenMetric)
    (W : ℝ → Base → V3) (e : ℝ → Base → ℝ) (p₀ : ℝ → V3 → ℝ) : Prop :=
    0 < P.horizon ∧ (∀ᶠ z in 𝓝[>] (0:ℝ), (S z).aC = P.horizon) ∧
    Integrable (aspect A) skyProb ∧ Integrable (fun w => aspect A w • dir w) skyProb ∧
    (∀ τ, atCoefficient A.L (aspect A) (fun z =>
      observable (S z) (W z) ((S z).prescribed (W z) (e z) (p₀ z) A.nu) A.L τ)) ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu P.horizon^2) ≤ A.boundaryEnergy ∧
    (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu P.horizon^2) ↔
      P.Schwarzschild P.horizon)

namespace Consistent

section One
variable {S : ScreenMetric} {W : Base → V3} {e : Base → ℝ} {p₀ : V3 → ℝ}
  (H : Consistent B O G P z S W e p₀)

include H

lemma strip : StripMatch B z P.horizon S W e p₀ := by
  obtain ⟨C,σ,hm,M⟩ := H.match_cut
  let p := S.prescribed W e p₀ A.nu
  have hp := S.prescribed_cont W e p₀ H.regular H.matter H.initial A.nu
  have h₀ : ∀ x ∈ S2, 0 ≤ p (0,x) := by
    intro x hx
    rw [show p (0,x) = p₀ x from S.prescribed_initial W e p₀ A.nu x]
    exact H.trapped x hx
  let R := M.some.induced H.regular H.matter hp H.dominant h₀ (S.prescribed_initial W e p₀ A.nu)
  have hr := R.horizon_eq (backToSky_oriented C O G)
  rw [S.induced_area] at hr
  exact ⟨H.regular,H.matter,H.initial,H.dominant,H.trapped,hr,C,σ,hm⟩

lemma horizon : 0 < P.horizon := H.strip.horizon ▸ S.aC_pos

lemma restriction (hc : Compatible B z P.horizon S W e (S.prescribed W e p₀ A.nu)) :
    ∃ (C : B.Coordinates z) (V : Physical),
      V.aC = P.horizon ∧ B.SameCut C V ∧ Nonempty (P.Restriction V (backToSky C O G)) := by
  obtain ⟨hW,he,hp,hd,h₀,_,ha,C,Hc⟩ := hc
  obtain ⟨C₀,_,_,⟨M⟩⟩ := H.match_cut
  have hm := M.relabel (F' := backToSky C O G) (fun _ => rfl)
  exact ⟨C,_,(S.induced_area _ _ _ _ _ _ _ _).trans ha,Hc,
    ⟨hm.induced hW he hp hd h₀ (S.prescribed_initial _ _ _ _)⟩⟩

end One

variable {S : ℝ → ScreenMetric} {W : ℝ → Base → V3} {e : ℝ → Base → ℝ} {p₀ : ℝ → V3 → ℝ}
  (hn : A.IsNull) (hj : B.AlignedJets)
  (hc : ∀ᶠ z in 𝓝[>] (0:ℝ), Consistent B O G P z (S z) (W z) (e z) (p₀ z))

include hn hc

lemma exhaustion_along {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] 0)) :
    ∃ (D : Exhaustion B P.horizon) (N : ℕ),
      (∀ n, D.z n = u (n+N)) ∧ Nonempty (D.OnSheet O G P) := by
  have hh : ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ (C : B.Coordinates z) (V : Physical),
      V.aC = P.horizon ∧ B.SameCut C V ∧ Nonempty (P.Restriction V (backToSky C O G)) := by
    filter_upwards [hc,StripMatch.compatible B hn] with z hz hm
    exact hz.restriction (hm hz.strip)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually hh)
  choose C V hV using (fun n => hN (n+N) (Nat.le_add_left _ _))
  let D : Exhaustion B P.horizon := ⟨fun n => u (n+N),hu.comp (tendsto_add_atTop_nat N),
    C,V,fun n => (hV n).1,fun n => (hV n).2.1⟩
  exact ⟨D,N,fun _ => rfl,⟨fun n => (hV n).2.2.some⟩⟩

include hj

/-- Intrinsic AdS comparison. The same physical metric and its mixed
stress are given in a fixed affine gauge. Each finite strip is identified
with it in the angular chart traced back along the actual FG null flow.
The cut pressure is evolved from its initial value. The theorem includes
the common horizon radius, every last-cut flux limit, the invariant mass
bound, and its two-way equality criterion in the fixed affine parameter. -/
theorem boundary (ho : AtRest A P.horizon O) : BoundaryLaw A P S W e p₀ := by
  have ha := hc.exists.choose_spec.horizon
  obtain ⟨hi,hv,ht,hp,hl⟩ :=
    StripMatch.boundary hn ha (hc.mono fun _ hz => hz.strip)
  obtain ⟨D,_,_,⟨H⟩⟩ := exhaustion_along hn hc (exists_seq_tendsto (𝓝[>] (0:ℝ))).choose_spec
  exact ⟨ha,hc.mono (fun _ hz => hz.strip.horizon),hi,hv,hl,ht,hp,H.equality_iff hj hn ha ho⟩

end Consistent

/-- Choose the angular charts, null flow and observer from the FG end.
Every family of physical strips matched to these coordinates obeys the
AdS comparison with the coefficient of the original metric. -/
theorem ads_boundary (hn : A.IsNull) :
    ∃ (B : A.Atlas) (G : A.GeneratorFlow 1),
      B.Classical ∧ B.AlignedJets ∧
      (∀ᶠ p in collar, fderiv ℝ G.toWall p (1,A.velocity p) = 0) ∧
      ∀ a, ∃ O, AtRest A a O ∧
      ∀ (P : Sheet) (S : ℝ → ScreenMetric) (W : ℝ → Base → V3)
        (e : ℝ → Base → ℝ) (p₀ : ℝ → V3 → ℝ),
        P.horizon = a →
        (∀ᶠ z in 𝓝[>] (0:ℝ), Consistent B O G P z (S z) (W z) (e z) (p₀ z)) →
        BoundaryLaw A P S W e p₀ := by
  obtain ⟨B,hB,hj⟩ := Data.atlas_controlled hn
  obtain ⟨G⟩ := Data.generatorFlow hn 1
  refine ⟨B,G,hB,hj,G.transported,fun a => ?_⟩
  obtain ⟨O,ho⟩ := at_rest A a
  refine ⟨O,ho,?_⟩
  intro P S W e p₀ ha hc
  subst a
  exact Consistent.boundary hn hj hc ho

end LastCut

end NullPenrose.Uniformization.FG
end
