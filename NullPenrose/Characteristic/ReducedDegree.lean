module

public import NullPenrose.Characteristic.ReducedSystem

/-!
# Affine and quadratic dependence on first derivative data
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

/-- Affine dependence along a line, by endpoint interpolation. -/
def LinearAlong (f : ℝ → ℝ) : Prop := ∀ t, f t = f 0 + t * (f 1 - f 0)

/-- Degree at most two along a line, by interpolation at `0, ±1`. -/
def QuadraticAlong (f : ℝ → ℝ) : Prop := ∀ t, f t =
    f 0 + t * ((f 1 - f (-1)) / 2) + t ^ 2 * ((f 1 + f (-1)) / 2 - f 0)

variable {f g : ℝ → ℝ}

namespace LinearAlong

lemma const (c : ℝ) : LinearAlong (fun _ => c) := by intro t; ring

lemma line (a b : ℝ) : LinearAlong (fun t => a + t*b) := by intro t; ring

lemma add (hf : LinearAlong f) (hg : LinearAlong g) :
    LinearAlong (fun t => f t + g t) := by
  intro t
  simp only [hf t, hg t]
  ring

lemma sub (hf : LinearAlong f) (hg : LinearAlong g) :
    LinearAlong (fun t => f t - g t) := by
  intro t
  simp only [hf t, hg t]
  ring

lemma neg (hf : LinearAlong f) : LinearAlong (fun t => -f t) := by
  intro t; simp only [hf t]; ring

lemma smul (hf : LinearAlong f) (c : ℝ) : LinearAlong (fun t => c * f t) := by
  intro t; simp only [hf t]; ring

lemma mul_const (hf : LinearAlong f) (c : ℝ) : LinearAlong (fun t => f t * c) := by
  intro t; simp only [hf t]; ring

lemma div (hf : LinearAlong f) (c : ℝ) : LinearAlong (fun t => f t / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

lemma sum {F : Index → ℝ → ℝ} (h : ∀ i, LinearAlong (F i)) :
    LinearAlong (fun t => ∑ i, F i t) := by
  intro t
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i t

lemma mul (hf : LinearAlong f) (hg : LinearAlong g) :
    QuadraticAlong (fun t => f t * g t) := by
  intro t
  simp only [hf t, hg t, hf (-1), hg (-1)]
  ring

lemma quadratic (hf : LinearAlong f) : QuadraticAlong f := by
  intro t; simp only [hf t, hf (-1)]; ring

end LinearAlong

namespace QuadraticAlong

lemma add (hf : QuadraticAlong f) (hg : QuadraticAlong g) :
    QuadraticAlong (fun t => f t + g t) := by
  intro t
  simp only [hf t, hg t]
  ring

lemma sub (hf : QuadraticAlong f) (hg : QuadraticAlong g) :
    QuadraticAlong (fun t => f t - g t) := by
  intro t
  simp only [hf t, hg t]
  ring

lemma neg (hf : QuadraticAlong f) : QuadraticAlong (fun t => -f t) := by
  intro t; simp only [hf t]; ring

lemma smul (hf : QuadraticAlong f) (c : ℝ) : QuadraticAlong (fun t => c * f t) := by
  intro t; simp only [hf t]; ring

lemma mul_const (hf : QuadraticAlong f) (c : ℝ) : QuadraticAlong (fun t => f t * c) := by
  intro t; simp only [hf t]; ring

lemma div (hf : QuadraticAlong f) (c : ℝ) : QuadraticAlong (fun t => f t / c) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_const _

lemma sum {F : Index → ℝ → ℝ} (h : ∀ i, QuadraticAlong (F i)) :
    QuadraticAlong (fun t => ∑ i, F i t) := by
  intro t
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => h i t


end QuadraticAlong

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
