module

public import NullPenrose.Restart.ExtensionFocusAlgebra

/-!
# The mixed Christoffel contractions on a general null block
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData (gamma Directional)
open GaugeData.Leg

namespace ExtensionMomentum

open ExtensionFocus

variable {u v i j k : Index} {G : Mat} {H H₀ : Index → Mat}

lemma angular_same (L : BlockJet u v G H) (he : ∀ x, x ≠ u → H x = H₀ x)
    (hk : k ∈ screen u v) (hi : i ≠ u) (hj : j ≠ u) :
    gamma G⁻¹ H k i j = gamma G⁻¹ H₀ k i j := by
  simp only [gamma, Matrix.of_apply, L.sum_screen hk]
  congr 1
  exact Finset.sum_congr rfl fun l hl =>
    by rw [he i hi, he j hj, he l (mem_screen.mp hl).1]

section
variable (L : BlockJet u v G H)
include L

lemma gamma_u (hi : i ≠ u) (hj : j ≠ u) :
    gamma G⁻¹ H u i j = H v i j / 2 := by
  rw [gamma, Matrix.of_apply, L.sum_u, L.along_v i hi, L.along_v j hj]
  ring

lemma gamma_v (hi : i ≠ u) :
    gamma G⁻¹ H v v i = H u v i / 2 := by
  rw [gamma, Matrix.of_apply, L.sum_v, L.along_u v L.distinct.symm, L.along_u i hi]
  ring

lemma gamma_mixed (hk : k ∈ screen u v) :
    gamma G⁻¹ H k v u = ∑ l ∈ screen u v, G⁻¹ k l * (H u v l / 2) := by
  rw [gamma, Matrix.of_apply, L.sum_screen hk, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(L.symmetric v).apply u l, L.along_u v L.distinct.symm, (L.symmetric u).apply v l,
    L.along_v l (mem_screen.mp hl).1]
  ring

lemma gamma_along (hk : k ∈ screen u v) (hi : i ≠ u) :
    gamma G⁻¹ H k v i = ∑ l ∈ screen u v, G⁻¹ k l * (H v i l / 2) := by
  rw [gamma, Matrix.of_apply, L.sum_screen hk, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(L.symmetric v).apply i l, (L.symmetric i).apply v l, L.along_v i hi,
    L.along_v l (mem_screen.mp hl).1]
  ring

lemma mixed_exchange (hi : i ≠ u) :
    (∑ k ∈ screen u v, gamma G⁻¹ H u i k * gamma G⁻¹ H k v u) =
      ∑ k ∈ screen u v, H u v k / 2 * gamma G⁻¹ H k v i := by
  have he (k : Index) (hk : k ∈ screen u v) :
      gamma G⁻¹ H u i k * gamma G⁻¹ H k v u =
        ∑ l ∈ screen u v, H v i k / 2 * (G⁻¹ k l * (H u v l / 2)) := by
    rw [gamma_u L hi (mem_screen.mp hk).1, gamma_mixed L hk, Finset.mul_sum]
  rw [Finset.sum_congr rfl he, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [gamma_along L hk hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L.symm.inv.apply k l]
  ring

variable (ha : H u v v = 0)
include ha

lemma middle_row (i : Index) (hk : k ∈ screen u v) :
    (∑ l, gamma G⁻¹ H k i l * gamma G⁻¹ H l v k) =
      H u v k / 2 * gamma G⁻¹ H k v i +
      ∑ l ∈ screen u v, gamma G⁻¹ H k i l * gamma G⁻¹ H l v k := by
  rw [split L.distinct, normal_affine L ha, mul_zero, zero_add,
    gamma_v L (mem_screen.mp hk).1, tangential L (i := k) (j := i), mul_comm]

/-- The nonscreen part of the second quadratic Ricci contraction is
exactly the inverse-metric derivative in the normal divergence. -/
theorem mixed_pair (hi : i ≠ u) :
    (∑ k, ∑ l, gamma G⁻¹ H k i l * gamma G⁻¹ H l v k) =
      (∑ k, H u v k * gamma G⁻¹ H k v i) +
      ∑ k ∈ screen u v, ∑ l ∈ screen u v, gamma G⁻¹ H k i l * gamma G⁻¹ H l v k := by
  have hx : (∑ k, H u v k * gamma G⁻¹ H k v i) =
      ∑ k ∈ screen u v, H u v k * gamma G⁻¹ H k v i := by
    rw [split L.distinct, normal_affine L ha, ha, zero_mul, mul_zero, zero_add, zero_add]
  rw [hx, split L.distinct]
  have hu : (∑ l, gamma G⁻¹ H u i l * gamma G⁻¹ H l v u) =
      ∑ k ∈ screen u v, H u v k / 2 * gamma G⁻¹ H k v i := by
    rw [split L.distinct, normal_affine L ha, screen_affine L ha,
      mixed_exchange L hi, mul_zero, zero_mul, zero_add, zero_add]
  have hv : (∑ l, gamma G⁻¹ H v i l * gamma G⁻¹ H l v v) = 0 := by
    simp [tangent_affine L ha]
  rw [hu, hv, Finset.sum_congr rfl (fun k hk => middle_row L ha i (k := k) hk),
    Finset.sum_add_distrib, add_zero, ← add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k _ => ?_)
  ring

end

end ExtensionMomentum
end NullPenrose.ShearedFit.RN.Pulse.Development
