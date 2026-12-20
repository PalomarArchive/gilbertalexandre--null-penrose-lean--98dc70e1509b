module

public import NullPenrose.ShearedComplete.AtomSplit

/-!
# Atom-free comparison with arbitrarily crossing angular graphs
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


namespace Atom


namespace Sheet

variable (S : Sheet)

theorem cancellation : S.complete.Cancellation := by
  obtain ⟨B⟩ := S.exterior_exists
  exact B.free.cancellation

def initial (ω : Angle) := (S.M ω 0).det
def aC := Real.sqrt (∫ ω, S.initial ω ∂skyProb)
def cost (ω : Angle) := ∫ s in Ioi (0:ℝ), S.price ω s
def lowerTerm (ω : Angle) := S.initial ω * S.p (sky ω)
def budget (ω : Angle) := S.u (sky ω) + S.lowerTerm ω + S.cost ω
def energy := (∫ ω, S.budget ω ∂skyProb) / 2

lemma initial_eq (ω : Angle) : S.initial ω = (S.complete.X ω).ρ 0 := by
  rw [show S.complete.X = S.X from rfl,S.X_ρ]
  rfl

lemma area_eq : S.aC = S.complete.area := by
  simp only [aC,initial_eq,Complete.area]

lemma lowerTerm_eq : S.lowerTerm = S.complete.lower := by
  ext ω
  rw [lowerTerm,S.initial_eq]
  rfl

lemma cost_eq : S.cost = S.complete.cost := by
  ext ω
  simp only [Complete.cost,S.price_eq,cost]

lemma budget_eq : S.budget =
    (fun ω => (S.complete.X ω).u + S.complete.lower ω + S.complete.cost ω) := by
  ext ω
  rw [budget,S.lowerTerm_eq,S.cost_eq]
  rfl


lemma area_integrable : Integrable S.initial skyProb := by
  simp_rw [show S.initial = fun ω => (S.complete.X ω).ρ 0 from funext S.initial_eq]
  exact (Complete.area_mean S.cancellation).1

lemma budget_integrable : Integrable S.budget skyProb := by
  rw [S.budget_eq]
  exact ((S.complete.mean_u).1.add (Complete.lower_integrable S.cancellation S.laws)).add
    S.laws.angular

lemma energy_eq : S.energy = S.complete.energy := by
  have hi := S.complete.mean_u.1
  have hl : Integrable S.complete.lower skyProb :=
    Complete.lower_integrable S.cancellation S.laws
  have h : Integrable (fun ω => (S.complete.X ω).u + S.complete.lower ω) skyProb := hi.add hl
  rw [energy,S.budget_eq]
  dsimp only
  rw [integral_add h S.laws.angular,integral_add hi hl,Complete.energy]
  ring

theorem fit : ∃ (Z : Test uncharged) (ζ : ℂ), S.complete.Matched Z ζ :=
  let ⟨B⟩ := S.exterior_exists
  B.free.fit

theorem bound (hp : ∀ x ∈ S2, 0 ≤ S.p x) : S.aC ≤ 2*S.energy := by
  rw [S.area_eq,S.energy_eq]
  obtain ⟨Z,ζ,hf⟩ := S.fit
  exact hf.bound S.laws S.cancellation hp

def integrand (Z : Test uncharged) (ω : Angle) :=
  S.lowerTerm ω + S.complete.connectionLoss Z ω + S.complete.greenLoss Z ω +
    Complex.normSq (minus (S.complete.beam Z ω).moment) / (S.complete.beam Z ω).L

lemma integrand_eq (Z : Test uncharged) :
    S.integrand Z = fun ω => S.complete.lower ω + S.complete.gap Z ω := by
  ext ω
  rw [integrand,S.lowerTerm_eq,S.complete.gap_eq Z ω (S.parts_integrable Z ω).1 (S.parts_integrable Z ω).2,
    Beam.loss]
  ring

theorem squares {Z : Test uncharged} {ζ : ℂ} (hf : S.complete.Matched Z ζ) :
    Integrable (S.integrand Z) skyProb ∧
    (∀ ω, 0 ≤ S.complete.connectionLoss Z ω ∧ 0 ≤ S.complete.greenLoss Z ω ∧
        0 ≤ Complex.normSq (minus (S.complete.beam Z ω).moment) / (S.complete.beam Z ω).L) ∧
    2*S.energy - S.aC =
      (Z.a-S.aC)^2/(2*Z.a) + Z.a/2 * Complex.normSq ζ + ∫ ω, S.integrand Z ω ∂skyProb := by
  obtain ⟨hi,-,he⟩ := hf.squares S.laws S.cancellation
  rw [S.integrand_eq,S.area_eq,S.energy_eq]
  exact ⟨(Complete.lower_integrable S.cancellation S.laws).add hi,
    fun ω => S.complete.losses_nonneg Z ω S.laws,he⟩



/-- Rigidity holds on every regular generator segment. Values of the
matter densities on the exceptional graphs play no role. -/
def Rigidity (Z : Test uncharged) (ω : Angle) :=
  (S.complete.beam Z ω).moment = 0 ∧ (S.complete.beam Z ω).MatchedJacobi ∧
  ∀ s ∈ S.openRay ω, S.j ω s = 0 ∧ S.e (s,sky ω) = 0 ∧ S.J ω s = 0 ∧
    S.complete.Aligned Z ω s

theorem equality_iff (hp : ∀ x ∈ S2, 0 ≤ S.p x)
    {Z : Test uncharged} {ζ : ℂ} (hf : S.complete.Matched Z ζ) :
    2*S.energy = S.aC ↔ Z.a = S.aC ∧ ζ = 0 ∧ (∀ x ∈ S2, S.p x = 0) ∧
        ∀ ω, S.Rigidity Z ω := by
  rw [S.energy_eq,S.area_eq]
  constructor
  · intro he
    obtain ⟨ha,rfl,hp₀,-⟩ := hf.gap_zero S.laws S.cancellation hp he
    obtain ⟨B⟩ := S.exterior_exists
    refine ⟨ha,rfl,hp₀,fun ω => ?_⟩
    have h := B.exact_all Z ω hp hf he
    exact ⟨h.1,h.2.1,S.branches ω h⟩
  rintro ⟨ha,hz,hp₀,h⟩
  refine (S.complete.iff_exact Z hf S.laws S.cancellation hp).mpr
    ⟨ha,hz,hp₀,Eventually.of_forall fun ω => ?_⟩
  exact ⟨(h ω).1,(h ω).2.1,(S.off_ae ω).mono (h ω).2.2⟩

end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
