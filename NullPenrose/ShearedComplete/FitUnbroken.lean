module

public import NullPenrose.ShearedComplete.FitSmooth

/-!
# # The unbroken case of the characteristic fit

Choose any positive level and take both branch restrictions from the
same coframe. All three traces agree. This realizes the infinite break
without prescribing a tail or imposing a vanishing endpoint value.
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


namespace D2

structure Unbroken where
  field : Piece
  G : V3 → Endo
  endCondition : EndCondition field G
  p : V3 → ℝ
  pressure : Continuous p
  constraint : ∀ ω s, 0 ≤ s → field.Constraint ω s
  momentum : ∀ ω s, 0 < s → field.MomentumLaw ω s

namespace Unbroken

variable (U : Unbroken)

def datum : Datum where
  T := fun _ => 1
  time := contDiff_const
  positive := fun _ _ => one_pos
  inside := U.field
  outside := U.field
  G := U.G
  endCondition := U.endCondition
  p := U.p
  pressure := U.pressure
  lower := fun ω s hs => U.constraint ω s hs.1
  upper := fun ω s hs => U.constraint ω s (zero_le_one.trans hs)
  incoming := fun ω s hs => U.momentum ω s hs.1
  outgoing := fun ω s hs => U.momentum ω s (one_pos.trans hs)
  transmission := fun _ => ⟨rfl,rfl,rfl⟩

lemma piece (ω : Angle) (s : ℝ) : U.datum.piece ω s = U.field := by
  unfold Datum.piece Datum.atPoint
  split <;> rfl

structure Smooth (U : Unbroken) : Prop where
  delay : ∀ x ∈ S2, ContDiffAt ℝ (⊤ : ℕ∞) U.datum.delayField x
  coframe : ∀ x ∈ S2, ∀ t ≥ 0, ContDiffAt ℝ (⊤ : ℕ∞) U.field.screen (t,x)
  angular : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ t in atTop, ∀ x ∈ S2,
    ‖iteratedFDeriv ℝ n (fun y => U.field.screen (t,y)) x‖ ≤ C


def area := √(∫ ω, (U.field.M ω 0).det ∂skyProb)
def budget (ω : Angle) :=
  Screen.tr (sky ω) (U.G (sky ω)) / 2 + (U.field.M ω 0).det * U.p (sky ω) +
    ∫ s in Ioi (0:ℝ), U.field.price ω s
def energy := (∫ ω, U.budget ω ∂skyProb) / 2

lemma budget_eq : U.datum.budget = U.budget := by
  funext ω
  rw [Datum.budget,Datum.cost]
  simp_rw [U.piece]
  rfl

lemma energy_eq : U.datum.energy = U.energy := by
  rw [Datum.energy,U.budget_eq]
  rfl

lemma budget_integrable : Integrable U.budget skyProb := by
  rw [← U.budget_eq]
  exact U.datum.budget_integrable

theorem bound (hp : ∀ x ∈ S2, 0 ≤ U.p x) : U.area ≤ 2*U.energy := by
  rw [← U.energy_eq]
  exact U.datum.bound hp

variable {U}

lemma Smooth.datum (h : U.Smooth) : U.datum.Smooth where
  time _ _ := contDiffAt_const
  delay := h.delay
  inside x hx t ht := h.coframe x hx t ht.1
  outside x hx t ht := h.coframe x hx t (zero_le_one.trans ht)
  angular := h.angular

theorem fit_exact (h : U.Smooth) :
    ∃ (Z : Test uncharged) (ζ : ℂ), U.datum.complete.Matched Z ζ ∧
      ContDiff ℝ (⊤ : ℕ∞) Z.b ∧ sSup ((fun x => √(Z.y x)) '' S2) < 3*√3*Z.a/2 :=
  Datum.fit_exact h.datum

end Unbroken

end D2

end RN


end

end NullPenrose.ShearedFit
