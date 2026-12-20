module

public import NullPenrose.Characteristic.ReducedAxis

/-!
# Null component splitting for the two characteristic legs
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

/-- The two angular slots, independently of which axis is transverse. -/
def screen (u v : Index) : Finset Index := (Finset.univ.erase u).erase v

def angularTrace (u v : Index) (G : Mat) (F : Index → Index → ℝ) :=
  ∑ i ∈ screen u v, ∑ j ∈ screen u v, G⁻¹ i j * F i j

structure NullBlock (u v : Index) (G : Mat) : Prop where
  distinct : u ≠ v
  unit : IsUnit G
  symm : G.IsSymm
  transverse : ∀ i, G u i = if i = v then -1 else 0
  generator : ∀ i, G v i = if i = u then -1 else 0

variable {u v i j : Index} {G : Mat}

lemma mem_screen : i ∈ screen u v ↔ i ≠ u ∧ i ≠ v := by
  simp [screen, and_comm]

lemma cardinal (h : u ≠ v) : (screen u v).card = 2 := by
  have hm : v ∈ Finset.univ.erase u := by simp [h.symm]
  rw [screen, Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_univ u)]
  rfl

lemma split (h : u ≠ v) (f : Index → ℝ) :
    (∑ k, f k) = f u + f v + ∑ k ∈ screen u v, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hm : v ∈ Finset.univ.erase u := by simp [h.symm]
  rw [← Finset.add_sum_erase _ _ hm, ← add_assoc]
  rfl

lemma trace_add (u v : Index) (G : Mat) (F H : Index → Index → ℝ) :
    angularTrace u v G (fun i j => F i j + H i j) =
      angularTrace u v G F + angularTrace u v G H := by
  simp only [angularTrace, mul_add, Finset.sum_add_distrib]

lemma trace_sub (u v : Index) (G : Mat) (F H : Index → Index → ℝ) :
    angularTrace u v G (fun i j => F i j - H i j) =
      angularTrace u v G F - angularTrace u v G H := by
  simp only [angularTrace, mul_sub, Finset.sum_sub_distrib]

lemma trace_smul (u v : Index) (G : Mat) (c : ℝ) (F : Index → Index → ℝ) :
    angularTrace u v G (fun i j => c * F i j) = c * angularTrace u v G F := by
  simp only [angularTrace, Finset.mul_sum, mul_left_comm c]

lemma trace_congr {F H : Index → Index → ℝ}
    (he : ∀ i ∈ screen u v, ∀ j ∈ screen u v, F i j = H i j) :
    angularTrace u v G F = angularTrace u v G H :=
  Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [he i hi j hj]

lemma trace_zero {F : Index → Index → ℝ}
    (he : ∀ i ∈ screen u v, ∀ j ∈ screen u v, F i j = 0) :
    angularTrace u v G F = 0 :=
  Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => by rw [he i hi j hj, mul_zero]

namespace NullBlock

variable (L : NullBlock u v G)
include L

lemma inverse : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).mp L.unit)

lemma inv_u (i : Index) : G⁻¹ u i = if i = v then -1 else 0 := by
  have h := congrFun (congrFun L.inverse v) i
  simp only [Matrix.mul_apply, L.generator, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, neg_one_mul, Matrix.one_apply] at h
  simp only [@eq_comm Index v i] at h
  split_ifs at h ⊢ <;> linarith

lemma inv_v (i : Index) : G⁻¹ v i = if i = u then -1 else 0 := by
  have h := congrFun (congrFun L.inverse u) i
  simp only [Matrix.mul_apply, L.transverse, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, neg_one_mul, Matrix.one_apply] at h
  simp only [@eq_comm Index u i] at h
  split_ifs at h ⊢ <;> linarith

lemma screen_u (hi : i ∈ screen u v) : G⁻¹ i u = 0 := by
  rw [L.symm.inv.apply u i, L.inv_u, ite_eq_right (mem_screen.mp hi).2]

lemma screen_v (hi : i ∈ screen u v) : G⁻¹ i v = 0 := by
  rw [L.symm.inv.apply v i, L.inv_v, ite_eq_right (mem_screen.mp hi).1]

lemma sum_u (f : Index → ℝ) : ∑ k, G⁻¹ u k * f k = -f v := by
  simp [L.inv_u, ite_mul]

lemma sum_v (f : Index → ℝ) : ∑ k, G⁻¹ v k * f k = -f u := by
  simp [L.inv_v, ite_mul]

lemma sum_screen (hi : i ∈ screen u v) (f : Index → ℝ) :
    ∑ k, G⁻¹ i k * f k = ∑ k ∈ screen u v, G⁻¹ i k * f k := by
  rw [split L.distinct, L.screen_u hi, L.screen_v hi]
  simp

lemma contract (F : Index → Index → ℝ) :
    (∑ i, ∑ j, G⁻¹ i j * F i j) = -F u v - F v u + angularTrace u v G F := by
  rw [split L.distinct, L.sum_u, L.sum_v, sub_eq_add_neg]
  congr 1
  exact Finset.sum_congr rfl fun i hi => L.sum_screen hi (F i)

lemma trace_symm (F : Index → Index → ℝ) :
    angularTrace u v G (fun i j => F j i) = angularTrace u v G F := by
  rw [angularTrace, angularTrace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [L.symm.inv.apply i j]

lemma trace_metric : angularTrace u v G (fun i j => G i j) = 2 := by
  have hc (i : Index) (hi : i ∈ screen u v) : ∑ j ∈ screen u v, G⁻¹ i j * G i j = 1 := by
    rw [← L.sum_screen hi]
    have he : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp L.unit)
    have h := congrFun (congrFun he i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [L.symm.apply i j]) h
  rw [angularTrace, Finset.sum_congr rfl hc]
  simp [cardinal L.distinct]

end NullBlock

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
