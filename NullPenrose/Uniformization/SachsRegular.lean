module

public import NullPenrose.Uniformization.SachsDerivative

/-!
# The luminosity determinant and screen inverse

The inverse acts by zero in the radial direction of the ambient
three-space. The inverse used in the chart-free Sobolev connection
calculus acts by the identity there. We record both formulas and the
contractions they induce on the screen.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


namespace Sachs


/-- A smooth angular metric in luminosity gauge throughout an exterior. -/
structure RegularMetric (H : Tensor) (a : ℝ) : Prop where
  start : 0 < a
  symm : ∀ r > a, ∀ x : Sph, ∀ i j, (H i j).atPoint r x = (H j i).atPoint r x
  normal : ∀ r > a, ∀ x : Sph, ∀ j, ∑ i, pt x i * (H i j).atPoint r x = 0
  determinant : ∀ r > a, ∀ x : Sph, det2 (H.atRadius r) (pt x) = 2
  positive : ∀ r > a, ∀ x : Sph, ∀ v : V3, pt x ⬝ᵥ v = 0 → v ≠ 0 →
    0 < ∑ i, ∑ j, (H i j).atPoint r x * v i * v j

def co (H : Tensor) (r : ℝ) (x : Sph) (i j : Idx) := adj (H.atRadius r) i j (pt x)

def exponent : Ex := ⟨3,by norm_num⟩

namespace RegularMetric

variable {H : Tensor} {a r : ℝ} (h : RegularMetric H a)

include h

lemma covariant (hr : a < r) (p : Ex) :
    @Covariant (Sobolev.alpha p) (Sobolev.scale p) (H.sky p r) := by
  let s := Sobolev.scale p
  exact covariant_of_entries (H.sky_extends p r) (h.symm r hr) (h.normal r hr)

lemma unit_area (hr : a < r) (p : Ex) :
    @UnitArea (Sobolev.alpha p) (Sobolev.scale p) (H.sky p r) := by
  let s := Sobolev.scale p
  exact unit_area_of_entries (H.sky_extends p r) (h.covariant hr p) (h.determinant r hr)

lemma normal_last (hr : a < r) (x : Sph) (i : Idx) :
    ∑ j, pt x j * (H i j).atPoint r x = 0 := by
  simp only [h.symm r hr x i]
  exact h.normal r hr x i

lemma co_symm (hr : a < r) (x : Sph) (i j : Idx) : co H r x i j = co H r x j i := by
  have hh : H.atRadius r i j (pt x) = H.atRadius r j i (pt x) := h.symm r hr x i j
  simp only [co,adj,hh,sphere,eq_comm,mul_comm (pt x i)]

lemma co_normal (hr : a < r) (x : Sph) (j : Idx) :
    ∑ i, pt x i * co H r x i j = 0 := by
  let s := Sobolev.scale exponent
  exact (H.sky_extends exponent r).adj_normal (h.covariant hr exponent) x j

lemma co_normal_last (hr : a < r) (x : Sph) (i : Idx) :
    ∑ j, pt x j * co H r x i j = 0 := by
  simp only [h.co_symm hr x i]
  exact h.co_normal hr x i

omit h in
lemma inverse_eq (H : Tensor) (r : ℝ) (x : Sph) (i j : Idx) :
    Ambient.inverse (H.atRadius r-sphere) i j (pt x) = co H r x i j + pt x i * pt x j := by
  let s := Sobolev.scale exponent
  exact inverse_formula (H.sky_extends exponent r) x i j

lemma co_metric (hr : a < r) (x : Sph) (i j : Idx) :
    ∑ l, co H r x i l * (H j l).atPoint r x = sphere j i (pt x) := by
  let s := Sobolev.scale exponent
  have he := inverse_metric (h.covariant hr exponent) (h.unit_area hr exponent)
    ((H.sky_extends exponent r).sub extends_sphere) x j i
  have h₀ (l : Idx) : H.sky exponent r (j,l) x = (H j l).atPoint r x :=
    ((H.sky_extends exponent r).eq j l x).symm
  have h₁ (l : Idx) : (pt x l * pt x i) * (H j l).atPoint r x =
      pt x i * (pt x l * (H j l).atPoint r x) := by ring
  simp only [h₀,inverse_eq,add_mul,h₁,Finset.sum_add_distrib,← Finset.mul_sum,
    h.normal_last hr,mul_zero,add_zero,h.co_symm hr x _ i] at he
  exact he

lemma co_trace (hr : a < r) (x : Sph) :
    ∑ i, ∑ j, co H r x i j * (H i j).atPoint r x = 2 := by
  simp only [h.co_metric hr]
  have hu : ∑ l, pt x l * pt x l = 1 := pt_dot_self x
  simp [sphere,Finset.sum_sub_distrib,hu,Idx]
  norm_num

end RegularMetric

namespace Metric

variable (M : Metric)

/-- Coordinate assumptions at an actual point of spacetime. -/
structure Valid (z : Event) : Prop where
  radius : 0 < z.1
  lapse : 0 < M.Q.val z
  tangent : z.2.2 ⬝ᵥ M.shift z = 0
  symmetric : ∀ i j, (M.h i j).val z = (M.h j i).val z
  normal : ∀ j, ∑ i, z.2.2 i * (M.h i j).val z = 0
  area : (∑ i, ∑ j, ((M.h i i).val z * (M.h j j).val z -
    (M.h i j).val z * (M.h i j).val z)) = 2
  positive : ∀ v : V3, z.2.2 ⬝ᵥ v = 0 → v ≠ 0 → 0 < M.hForm z v v

/-- An open collar about the sheet in which the luminosity and
signature conditions hold, including on adjacent null sheets. -/
structure Regular (a : ℝ) : Prop where
  start : 0 < a
  collar : ∀ r > a, ∀ x : Sph, ∀ᶠ z in 𝓝 (point r x), z.2.2 ⬝ᵥ z.2.2 = 1 → M.Valid z

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a)
include h

lemma cut (hr : a < r) (x : Sph) : M.Valid (point r x) :=
  (h.collar r hr x).self_of_nhds (pt_dot_self x)

lemma metric : RegularMetric M.slice a :=
  ⟨h.start,fun _ hr x => (h.cut hr x).symmetric,fun _ hr x => (h.cut hr x).normal,
    fun _ hr x => (h.cut hr x).area,fun _ hr x => (h.cut hr x).positive⟩

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
