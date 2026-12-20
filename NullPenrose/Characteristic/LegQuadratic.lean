module

public import NullPenrose.Characteristic.LegConnection

/-!
# The two quadratic Ricci contractions in angular components
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

/-- Compose two second forms using one angular inverse. -/
def pair (u v : Index) (G : Mat) (P Q : Index → Index → ℝ) (i j : Index) :=
  ∑ k ∈ screen u v, P i k * lift u v G Q k j

variable {u v i j k : Index} {G : Mat} {H H₀ : Index → Mat}

lemma pair_swap (L : BlockJet u v G H) (x y i j : Index) :
    pair u v G (form H x) (form H y) i j = pair u v G (form H y) (form H x) j i := by
  simp only [pair, lift, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [L.sym_form x i k, L.sym_form y l j, L.symm.inv.apply k l]
  ring

def crossPair (u v : Index) (Γ : Index → Mat) (i j : Index) :=
  ∑ k ∈ screen u v, (Γ u j k * Γ k i u + Γ v j k * Γ k i v)

lemma crossPair_eq (L : BlockJet u v G H) (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    crossPair u v (gamma G⁻¹ H) i j =
      pair u v G (form H v) (form H u) j i + pair u v G (form H v) (form H u) i j := by
  rw [pair_swap L v u i j, crossPair, pair, pair, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [L.normal_u hj hk, L.normal_v hj hk, L.angular_normal hk hi (not_u u v),
    L.angular_normal hk hi (not_v u v)]

def samePair (u v : Index) (Γ : Index → Mat) (i j : Index) :=
  (Γ u j u * Γ u i u + Γ u j v * Γ v i u) + (Γ v j u * Γ u i v + Γ v j v * Γ v i v) +
    ∑ k ∈ screen u v, ∑ l ∈ screen u v, Γ k j l * Γ l i k

lemma split_pair (h : u ≠ v) (Γ : Index → Mat) (i j : Index) :
    (∑ k, ∑ l, Γ k j l * Γ l i k) =
      samePair u v Γ i j + crossPair u v Γ i j + crossPair u v Γ j i := by
  rw [split h]
  simp only [split h (fun l => Γ _ j l * Γ l i _), samePair, crossPair,
    Finset.sum_add_distrib]
  simp only [mul_comm (Γ u i _), mul_comm (Γ v i _)]
  ring

namespace Matched

variable (M : Matched u v G H H₀)
include M

lemma samePair_eq (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    samePair u v (gamma G⁻¹ H) i j = samePair u v (gamma G⁻¹ H₀) i j := by
  have hu := not_u u v
  have hv := not_v u v
  rw [samePair, samePair, M.normal_product hi hj hu hu, M.normal_product hi hj hu hv,
    M.normal_product hi hj hv hu, M.normal_product hi hj hv hv]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k hk =>
    Finset.sum_congr rfl fun l hl => ?_)
  rw [M.connection_angular hk (mem_screen.mp hj).1 (mem_screen.mp hl).1,
    M.connection_angular hl (mem_screen.mp hi).1 (mem_screen.mp hk).1]

lemma pair_diff (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    (∑ k, ∑ l, gamma G⁻¹ H k j l * gamma G⁻¹ H l i k) -
      (∑ k, ∑ l, gamma G⁻¹ H₀ k j l * gamma G⁻¹ H₀ l i k) =
      2 * ((pair u v G (form H v) (form H u) i j + pair u v G (form H v) (form H u) j i) -
        (pair u v G (form H₀ v) (form H₀ u) i j + pair u v G (form H₀ v) (form H₀ u) j i)) := by
  rw [split_pair M.left.distinct, split_pair M.left.distinct, M.samePair_eq hi hj,
    crossPair_eq M.left hi hj, crossPair_eq M.left hj hi,
    crossPair_eq M.right hi hj, crossPair_eq M.right hj hi]
  ring

lemma theta_eq : expansion u v G H v = expansion u v G H₀ v := by
  rw [expansion, expansion, M.tangent v M.left.distinct.symm]

lemma form_v (i j : Index) : form H v i j = form H₀ v i j := by
  rw [form, form, M.tangent v M.left.distinct.symm]

lemma contraction_diff (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    (∑ k, gamma G⁻¹ H k i j * RadialChart.contraction (gamma G⁻¹ H) k) -
      (∑ k, gamma G⁻¹ H₀ k i j * RadialChart.contraction (gamma G⁻¹ H₀) k) =
      (expansion u v G H u - expansion u v G H₀ u - (H u u v - H₀ u u v)) * form H v i j +
        expansion u v G H v * (form H u i j - form H₀ u i j) := by
  have eq : (∑ k ∈ screen u v, gamma G⁻¹ H k i j * RadialChart.contraction (gamma G⁻¹ H) k) =
      ∑ k ∈ screen u v, gamma G⁻¹ H₀ k i j * RadialChart.contraction (gamma G⁻¹ H₀) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [M.connection_angular hk (mem_screen.mp hi).1 (mem_screen.mp hj).1,
      M.trace_tangent (mem_screen.mp hk).1]
  rw [split M.left.distinct, split M.left.distinct, eq, M.left.normal_u hi hj,
    M.right.normal_u hi hj, M.left.normal_v hi hj, M.right.normal_v hi hj,
    M.left.ctrace_v, M.right.ctrace_v, M.left.ctrace, M.right.ctrace, M.theta_eq, M.form_v]
  ring

lemma quadratic_diff (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    quadratic (gamma G⁻¹ H) i j - quadratic (gamma G⁻¹ H₀) i j =
      (expansion u v G H u - expansion u v G H₀ u - (H u u v - H₀ u u v)) * form H v i j +
        expansion u v G H v * (form H u i j - form H₀ u i j) -
      2 * ((pair u v G (form H v) (form H u) i j + pair u v G (form H v) (form H u) j i) -
        (pair u v G (form H₀ v) (form H₀ u) i j + pair u v G (form H₀ v) (form H₀ u) j i)) := by
  simp only [quadratic, Matrix.of_apply, Finset.sum_sub_distrib]
  rw [← M.contraction_diff hi hj, ← M.pair_diff hi hj]
  ring

end Matched

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
