module

public import NullPenrose.Restart.CompanionChartAlgebra
public import NullPenrose.Restart.GaugeNaturalEquations

/-!
# Divergence and curl of a pulled-back angular covector
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)

namespace Companion

open GaugeData.Leg (angularDivergence angularTrace screen)

variable {i j : Bool} {p : Coord} {a b : Bool → Coord → ℝ}

/-- Extend the angular covector by zero in both null directions. -/
def angularForm (a b : Bool → Coord → ℝ) (i : Bool) (p : Coord) : Coord :=
  ![0,0,a i p,b i p]

lemma angularForm_diff (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (i : Bool) (p : Coord) (k : Index) :
    DifferentiableAt ℝ (fun q => angularForm a b i q k) p := by
  fin_cases k
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact (ha i).differentiable (by simp) p
  · exact (hb i).differentiable (by simp) p

lemma Covector.pull (hc : Covector a b) (h : p ∈ Stereo.domain i j) :
    angularForm a b i p = Rechart.pullOne (Φ i j) (angularForm a b j) p := by
  funext k
  fin_cases k
  · exact (LongLeg.radial_axes.flip.pull_one h (angularForm a b j)).symm
  · exact (LongLeg.radial_axes.pull_one h (angularForm a b j)).symm
  · simpa [angularForm, Rechart.pullOne_apply, Fin.sum_univ_four] using (hc h).1
  · simpa [angularForm, Rechart.pullOne_apply, Fin.sum_univ_four] using (hc h).2

lemma Covector.germ (hc : Covector a b) (h : p ∈ Stereo.domain i j) :
    angularForm a b i =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) (angularForm a b j) :=
  ((Stereo.domain_open i j).eventually_mem h).mono fun _ hz => hc.pull hz

/-- In two conformal dimensions the contracted angular Christoffel
symbols cancel. No assumption on dependence on the two null variables
is required. -/
lemma angular_connection (p : Coord) (k : Index) :
    christoffel Stereo.background p k 2 2 + christoffel Stereo.background p k 3 3 = 0 := by
  fin_cases k
  · change christoffel Stereo.background p 0 2 2 + christoffel Stereo.background p 0 3 3 = 0
    rw [LongLeg.radial_axes.flip.upper, LongLeg.radial_axes.flip.upper, zero_add]
  · change christoffel Stereo.background p 1 2 2 + christoffel Stereo.background p 1 3 3 = 0
    rw [LongLeg.radial_axes.upper, LongLeg.radial_axes.upper, zero_add]
  · simp [christoffel, background_inverse, dualTable, Fin.sum_univ_four]
    simp [Stereo.background, metricTable, Profile.constant_derivative]
    ring
  · simp [christoffel, background_inverse, dualTable, Fin.sum_univ_four]
    simp [Stereo.background, metricTable, Profile.constant_derivative]
    ring

lemma angular_div (a b : Bool → Coord → ℝ) (i : Bool) (p : Coord) :
    angularDivergence 1 0 bare p (Stereo.background p) (angularForm a b i p)
        (pdA (angularForm a b i) p) =
      (pd 2 (a i) p + pd 3 (b i) p) / σ (p 2) (p 3)^2 := by
  rw [angularDivergence, angularTrace, show screen 1 0 = {2,3} by decide]
  simp [background_inverse, dualTable]
  have h (k : Index) : christoffel Stereo.background p k 2 2 =
      -christoffel Stereo.background p k 3 3 := eq_neg_of_add_eq_zero_left (angular_connection p k)
  simp [GaugeData.Da, bare, h, neg_mul, Finset.sum_neg_distrib, angularForm, pdA]
  ring

theorem Covector.div (hc : Covector a b) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    Weight (fun i p => pd 2 (a i) p + pd 3 (b i) p) := by
  intro i j p h
  have he := LongLeg.radial_axes.angular_divergence (B := bare) (B' := bare) h
    (LongLeg.radial_axes.block p) (LongLeg.radial_axes.block (Φ i j p)) (background_eq h)
    (angularForm_diff ha hb i p) (angularForm_diff ha hb j (Φ i j p)) (hc.germ h) rfl rfl
  rw [angular_div, angular_div] at he
  dsimp only [factor]
  rw [div_pow]
  have h₁ := pow_ne_zero 2 (scale_pos (p 2) (p 3)).ne'
  have h₂ := pow_ne_zero 2 (scale_pos (Φ i j p 2) (Φ i j p 3)).ne'
  rw [div_mul_eq_mul_div, eq_div_iff h₂]
  rw [div_eq_div_iff h₁ h₂] at he
  linarith only [he]

theorem Covector.curl (hc : Covector a b) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    Alternating (fun i p => pd 2 (b i) p - pd 3 (a i) p) := by
  intro i j p h
  have he := congrFun (congrFun ((Stereo.change h).form
    (angularForm_diff ha hb i p) (angularForm_diff ha hb j (Φ i j p)) (hc.germ h)) 2) 3
  simp [Rechart.pull_apply, Fin.sum_univ_four, LongLeg.radial_axes.jac_row,
    LongLeg.radial_axes.flip.jac_row, exterior, angularForm] at he
  dsimp only [determinant]
  linarith only [he]

end Companion
end NullPenrose.ShearedFit.RN.Pulse.Development
