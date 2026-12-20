module

public import NullPenrose.Restart.LongLegOverlap

/-!
# Angular transformation laws for the companion leg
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

/-- Ratio of the two round area densities on the chart overlap. -/
def factor (i j : Bool) (p : Coord) :=
  (σ (p 2) (p 3) / σ (Φ i j p 2) (Φ i j p 3)) ^ 2

/-- Signed angular Jacobian. -/
def determinant (i j : Bool) (p : Coord) :=
  let J := jacMat (Φ i j) p
  J 2 2 * J 3 3 - J 2 3 * J 3 2

def ScalarLaw (a : Bool → Coord → ℝ) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j → a i p = a j (Φ i j p)

def Weight (a : Bool → Coord → ℝ) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j → a i p = factor i j p * a j (Φ i j p)

def Alternating (a : Bool → Coord → ℝ) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j → a i p = determinant i j p * a j (Φ i j p)

def Covector (a b : Bool → Coord → ℝ) :=
  ∀ ⦃i j p⦄, p ∈ Stereo.domain i j →
    (a i p = jacMat (Φ i j) p 2 2 * a j (Φ i j p) + jacMat (Φ i j) p 3 2 * b j (Φ i j p)) ∧
    (b i p = jacMat (Φ i j) p 2 3 * a j (Φ i j p) + jacMat (Φ i j) p 3 3 * b j (Φ i j p))

variable {i j : Bool} {p : Coord} {a b : Bool → Coord → ℝ}

lemma factor_pos (i j : Bool) (p : Coord) : 0 < factor i j p :=
  sq_pos_of_pos (div_pos (scale_pos _ _) (scale_pos _ _))

lemma factor_mul (i j : Bool) (p : Coord) :
    factor i j p * σ (Φ i j p 2) (Φ i j p 3) ^ 2 = σ (p 2) (p 3) ^ 2 := by
  rw [factor, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (scale_pos _ _).ne')]

lemma ScalarLaw.derivatives (ha : ScalarLaw a) (hs : ∀ i, ContDiff ℝ ∞ (a i))
    (h : p ∈ Stereo.domain i j) (k : Index) :
    pd k (a i) p = ∑ m, jacMat (Φ i j) p m k * pd m (a j) (Φ i j p) := by
  have he : a i =ᶠ[𝓝 p] fun z => a j (Φ i j z) :=
    ((Stereo.domain_open i j).eventually_mem h).mono fun _ hz => ha hz
  have h₁ := (hs i).differentiable (by simp) p
  have h₂ := (hs j).differentiable (by simp) (Φ i j p)
  rw [Gauge.pd_identify h₁, NullPenrose.Curvature.pd_congr he,
    NullPenrose.Curvature.pd_comp h₂ ((Stereo.smooth h).differentiableAt (by simp))]
  simp only [Gauge.pd_identify h₂, smul_eq_mul]

theorem ScalarLaw.gradient (ha : ScalarLaw a) (hs : ∀ i, ContDiff ℝ ∞ (a i)) :
    Covector (fun i => pd 2 (a i)) (fun i => pd 3 (a i)) := by
  intro i j p h
  simp [ha.derivatives hs h, Fin.sum_univ_four, LongLeg.radial_axes.jac_row,
    LongLeg.radial_axes.flip.jac_row]

end Companion
end NullPenrose.ShearedFit.RN.Pulse.Development
