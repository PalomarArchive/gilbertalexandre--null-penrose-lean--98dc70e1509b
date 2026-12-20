module

public import NullPenrose.ShearedComplete.BondiSmoothRay
public import NullPenrose.ShearedComplete.BondiLifted

/-!
# Smooth comparison immersions from smooth optical intercepts

The radial extension of the observed impact leaves the induced metric,
normal connection and measured Maxwell form unchanged. The resulting
immersion is jointly smooth through the horizon.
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


namespace Exterior

variable {θ : Voltage} {Z : Test θ} {S : Complete} {p q : V3 → ℝ}
  {A : Radiation} {s : ℝ}

lemma lifted_components (Z : Test θ) (ω : Angle) (v : V3) :
    components Z.lifted ω v = components Z ω v := by
  rw [components_eq,components_eq,Z.lifted_angle]

lemma lifted_coframe (Z : Test θ) (ω : Angle) (s : ℝ) :
    coframe Z.lifted ω (Z.lifted.radius s (sky ω)) =
    coframe Z ω (Z.radius s (sky ω)) := by
  rw [coframe,coframe,Z.lifted_d,Z.lifted_H,
    Z.lifted_radius s (show sky ω ⬝ᵥ sky ω = 1 from nVec_dot_self _ _)]
  rfl

lemma lifted_voltage (Z : Test θ) (ω : Angle) (s : ℝ) :
    Z.lifted.φ₁ s (sky ω) = Z.φ₁ s (sky ω) := by
  have hx : sky ω ⬝ᵥ sky ω = 1 := nVec_dot_self _ _
  rw [Test.φ₁,Z.lifted_radius s hx,Test.y,Z.lifted_b hx]
  rfl

lemma lifted_projection (hp : Generates Z p) (hq : Generates Z.lifted q)
    (ω : Angle) (hs : 0 ≤ s) :
    projection Z.lifted q ω s = projection Z p ω s := by
  funext i
  rw [projection_eq hq ω hs,projection_eq hp ω hs,Z.lifted_d,Z.lifted_H]
  rfl

lemma Sheet.lifted (h : Sheet S Z p) (hq : Generates Z.lifted q) :
    Sheet S Z.lifted q := by
  have hp := h.potential
  refine ⟨hq,h.rows.lifted.isometric hq,h.marginal,?_⟩
  intro ω s hs i
  rw [lifted_components]
  refine (h.connection ω s hs i).congr_of_eventuallyEq ?_
  filter_upwards [le_mem_nhds hs] with t ht
  rw [paired_eq hq ω s i ht,paired_eq hp ω s i ht,lifted_projection hp hq ω ht,
    screen_eq hq ω ht,screen_eq hp ω ht,lifted_coframe,shift,shift,
    lifted_projection hp hq ω hs.le,lifted_coframe]


lemma ReissnerNordstrom.lifted (h : ReissnerNordstrom S A Z p)
    (hq : Generates Z.lifted q) : ReissnerNordstrom S A Z.lifted q := by
  have hp := h.potential
  have he (ω : Angle) (s : ℝ) (hs : 0 < s) :=
    (coulomb_iff hp h.rows ω hs.le _ _ _ _ _ _).mp
      ⟨h.maxwell ω s hs,h.electrovac ω s hs⟩
  suffices ha : ∀ ω s, 0 < s →
      Coulomb Z.lifted q ω s (components Z.lifted ω (A.star (s,sky ω)))
        (A.electric (s,sky ω)) (A.magnetic (s,sky ω)) ∧
      PureStress (coframe Z.lifted ω (Z.lifted.radius s (sky ω)))
        (components Z.lifted ω (A.star (s,sky ω))) (components Z.lifted ω (S.Jm (s,sky ω)))
        ((S.X ω).j s) (S.e (s,sky ω)) (A.electric (s,sky ω)) (A.magnetic (s,sky ω)) from
    ⟨h.toSheet.lifted hq,fun ω s hs => (ha ω s hs).1,fun ω s hs => (ha ω s hs).2⟩
  intro ω s hs
  apply (coulomb_iff hq h.rows.lifted ω hs.le _ _ _ _ _ _).mpr
  rw [lifted_components,lifted_components,lifted_voltage,displacementComponents,lifted_coframe,
    lifted_projection hp hq ω hs.le,Z.lifted_d,
    Z.lifted_radius s (show sky ω ⬝ᵥ sky ω = 1 from nVec_dot_self _ _)]
  exact he ω s hs

lemma Schwarzschild.lifted {Z₀ : Test uncharged} (h : Schwarzschild S Z₀ p)
    (hq : Generates Z₀.lifted q) : Schwarzschild S Z₀.lifted q :=
  ⟨h.toSheet.lifted hq,h.vacuum⟩


theorem ReissnerNordstrom.smooth_sheet (h : ReissnerNordstrom S A Z p)
    (ha : AmbientIntercept S ⊤) :
    ∃ q, ReissnerNordstrom S A Z.lifted q ∧
      ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) Z.lifted.b ∧
      ∀ x : V3, x ⬝ᵥ x = 1 → ∀ s ≥ 0,
        ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (sheet Z.lifted q)) (s,x) := by
  obtain ⟨q,hq,he⟩ := h.rows.lifted.potential_smooth ha
  have hb := h.rows.lifted_regular ha
  exact ⟨q,h.lifted he,hq,hb,fun _ hx _ hs => sheet_regular hq hb hx hs⟩

theorem Schwarzschild.smooth_sheet {Z₀ : Test uncharged} (h : Schwarzschild S Z₀ p)
    (ha : AmbientIntercept S ⊤) :
    ∃ q, Schwarzschild S Z₀.lifted q ∧
      ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) Z₀.lifted.b ∧
      ∀ x : V3, x ⬝ᵥ x = 1 → ∀ s ≥ 0,
        ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (sheet Z₀.lifted q)) (s,x) := by
  obtain ⟨q,hq,he⟩ := h.rows.lifted.potential_smooth ha
  have hb := h.rows.lifted_regular ha
  exact ⟨q,h.lifted he,hq,hb,fun _ hx _ hs => sheet_regular hq hb hx hs⟩

end Exterior

end RN


end

end NullPenrose.ShearedFit
