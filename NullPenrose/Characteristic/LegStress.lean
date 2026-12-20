module

public import NullPenrose.Characteristic.LegSource

/-!
# Angular Maxwell stress does not depend on the free transverse components
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v : Index} {G F H : Mat}

lemma raised_square (G F : Mat) :
    (∑ i, ∑ j, F i j * raised G F i j) =
      ∑ i, ∑ j, G⁻¹ i j * (F * G⁻¹ * Fᵀ) i j := by
  have aux (A B : Mat) : (∑ i, ∑ j, A i j * B i j) = (A * Bᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have aux' (A B : Mat) : (∑ i, ∑ j, A i j * B i j) = (B * Aᵀ).trace := by
    rw [← aux]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [aux, aux', raised, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

lemma field_pair (L : NullBlock u v G) (F : Mat) (i j : Index) :
    (F * G⁻¹ * Fᵀ) i j = -(F i u * F j v) - F i v * F j u +
      angularTrace u v G (fun k l => F i k * F j l) := by
  rw [← L.contract (fun k l => F i k * F j l)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The first term is twice the squared electric scalar. The second
contracts the tangential two-form against both angular inverse metrics. -/
theorem trace_stress (L : NullBlock u v G) (h : ∀ i j, F i j = -F j i) :
    angularTrace u v G (fun i j => stress G F i j) =
      2 * (F u v)^2 + angularTrace u v G (fun i j =>
        angularTrace u v G (fun k l => F i k * F j l)) := by
  have hu : F u u = 0 := by linarith only [h u u]
  have hv : F v v = 0 := by linarith only [h v v]
  simp only [stress, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  rw [trace_smul, trace_sub u v G (fun i j => (F * G⁻¹ * Fᵀ) i j),
    trace_smul u v G _ (fun i j => G i j), L.trace_metric, raised_square,
    L.contract (fun i j => (F * G⁻¹ * Fᵀ) i j)]
  have he (i j : Index) : (F * G⁻¹ * Fᵀ) i j = 0 - F u i * F v j - F v i * F u j +
      angularTrace u v G (fun k l => F i k * F j l) := by
    rw [field_pair L, h i u, h j v, h i v, h j u]
    ring
  have hz : angularTrace u v G (fun _ _ => 0) = 0 := trace_zero (fun _ _ _ _ => rfl)
  have hx := L.trace_symm (fun i j => F u i * F v j)
  have hy : angularTrace u v G (fun i j => F v i * F u j) =
      angularTrace u v G (fun i j => F u i * F v j) := by
    rw [← hx]
    exact trace_congr fun _ _ _ _ => mul_comm _ _
  rw [field_pair L F u v, field_pair L F v u, hu, hv, h v u, hy]
  simp only [he, trace_add, trace_sub, hz, hy]
  ring

theorem trace_stress_eq (L : NullBlock u v G) (h : ∀ i j, F i j = -F j i)
    (h₀ : ∀ i j, H i j = -H j i) (he : F u v = H u v)
    (ha : ∀ i ∈ screen u v, ∀ j ∈ screen u v, F i j = H i j) :
    angularTrace u v G (fun i j => stress G F i j) =
      angularTrace u v G (fun i j => stress G H i j) := by
  rw [trace_stress L h, trace_stress L h₀, he]
  exact congrArg (_ + ·) (trace_congr fun i hi j hj => trace_congr fun k hk l hl =>
    by rw [ha i hi k hk, ha j hj l hl])

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
