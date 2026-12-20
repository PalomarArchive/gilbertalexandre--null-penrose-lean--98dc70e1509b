module

public import NullPenrose.Characteristic.LegStress

/-!
# Changes of the Levi-Civita connection under the transverse jet correction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

/-- Half the derivative of the metric. Restricted to angular indices
this is the second form for either normal direction. -/
def form (H : Index → Mat) (k i j : Index) := H k i j / 2

def lift (u v : Index) (G : Mat) (Q : Index → Index → ℝ) (i j : Index) :=
  ∑ l ∈ screen u v, G⁻¹ i l * Q l j

/-- The two transverse jets match through weight zero. -/
structure Matched (u v : Index) (G : Mat) (H H₀ : Index → Mat) : Prop where
  left : BlockJet u v G H
  right : BlockJet u v G H₀
  tangent : ∀ k, k ≠ u → H k = H₀ k
  low : ∀ i, i ≠ u → H u v i = H₀ u v i

variable {u v i j k : Index} {G : Mat} {H H₀ : Index → Mat}

lemma trace_form (u v : Index) (G : Mat) (H : Index → Mat) (k : Index) :
    angularTrace u v G (form H k) = expansion u v G H k := by
  simp only [form, expansion, angularTrace, Finset.sum_div, mul_div_assoc]

namespace BlockJet

variable (L : BlockJet u v G H)
include L

lemma sym_form (x i j : Index) : form H x i j = form H x j i := by
  rw [form, form, (L.symmetric x).apply i j]

lemma ctrace (x : Index) : RadialChart.contraction (gamma G⁻¹ H) x =
    expansion u v G H x - H x u v := by
  rw [RadialChart.contraction, gamma_trace L.symm.inv]
  simp only [← Finset.sum_div]
  rw [L.contract (fun i j => H x i j), (L.symmetric x).apply u v, expansion]
  ring

lemma ctrace_v : RadialChart.contraction (gamma G⁻¹ H) v = expansion u v G H v := by
  rw [L.ctrace, L.along_u v L.distinct.symm, sub_zero]

lemma normal_u (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    gamma G⁻¹ H u i j = form H v i j := by
  rw [gamma, Matrix.of_apply, L.sum_u, L.along_v i (mem_screen.mp hi).1,
    L.along_v j (mem_screen.mp hj).1, form]
  ring

lemma normal_v (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    gamma G⁻¹ H v i j = form H u i j := by
  rw [gamma, Matrix.of_apply, L.sum_v, L.along_u i (mem_screen.mp hi).1,
    L.along_u j (mem_screen.mp hj).1, form]
  ring

lemma angular_normal (hk : k ∈ screen u v) (hi : i ∈ screen u v)
    (hj : j ∉ screen u v) :
    gamma G⁻¹ H k i j = lift u v G (form H j) k i := by
  rw [gamma, Matrix.of_apply, L.sum_screen hk, Finset.sum_div, lift]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(L.symmetric i).apply j l, (L.symmetric l).apply j i,
    L.tangent (mem_screen.mp hi).1 hj, L.tangent (mem_screen.mp hl).1 hj, form]
  ring

end BlockJet

namespace Matched

variable (M : Matched u v G H H₀)
include M

lemma trace_tangent (hi : i ≠ u) : RadialChart.contraction (gamma G⁻¹ H) i =
    RadialChart.contraction (gamma G⁻¹ H₀) i := by
  rw [M.left.ctrace, M.right.ctrace, expansion, expansion, M.tangent i hi]

lemma connection_u (hi : i ∈ screen u v) (j : Index) :
    gamma G⁻¹ H u i j = gamma G⁻¹ H₀ u i j := by
  simp only [gamma, Matrix.of_apply, M.left.sum_u, M.tangent i (mem_screen.mp hi).1,
    M.tangent v M.left.distinct.symm]
  by_cases h : j = u
  · rw [h, M.low i (mem_screen.mp hi).1]
  rw [M.tangent j h]

lemma connection_v (hi : i ∈ screen u v) (hj : j ∉ screen u v) :
    gamma G⁻¹ H v i j = gamma G⁻¹ H₀ v i j := by
  simp only [gamma, Matrix.of_apply, M.left.sum_v, M.tangent i (mem_screen.mp hi).1]
  by_cases h : j = u
  · rw [h, (M.left.symmetric u).apply u i, (M.right.symmetric u).apply u i]
    ring
  have he : j = v := by_contradiction fun hv => hj (mem_screen.mpr ⟨h,hv⟩)
  rw [he, M.tangent v M.left.distinct.symm, (M.left.symmetric u).apply v i,
    (M.right.symmetric u).apply v i, M.low i (mem_screen.mp hi).1]

lemma connection_angular (hk : k ∈ screen u v) (hi : i ≠ u) (hj : j ≠ u) :
    gamma G⁻¹ H k i j = gamma G⁻¹ H₀ k i j := by
  simp only [gamma, Matrix.of_apply, M.left.sum_screen hk]
  congr 1
  exact Finset.sum_congr rfl fun l hl =>
    by rw [M.tangent i hi, M.tangent j hj, M.tangent l (mem_screen.mp hl).1]

lemma normal_product (hi : i ∈ screen u v) (hj : j ∈ screen u v)
    (hk : k ∉ screen u v) {l : Index} (hl : l ∉ screen u v) :
    gamma G⁻¹ H k j l * gamma G⁻¹ H l i k =
      gamma G⁻¹ H₀ k j l * gamma G⁻¹ H₀ l i k := by
  have aux {x y z : Index} (hx : x ∉ screen u v) (hy : y ∈ screen u v)
      (hz : z ∉ screen u v) : gamma G⁻¹ H x y z = gamma G⁻¹ H₀ x y z := by
    by_cases h : x = u
    · rw [h, M.connection_u hy]
    rw [show x = v from by_contradiction fun he => hx (mem_screen.mpr ⟨h,he⟩),
      M.connection_v hy hz]
  rw [aux hk hj hl, aux hl hi hk]

end Matched

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
