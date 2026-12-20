module

public import NullPenrose.Characteristic.LegNormal

/-!
# The derivative of the angular trace and the shear terms
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v i j : Index} {G : Mat} {H : Index → Mat} {g : Coord → Mat} {p : Coord}

lemma BlockJet.angular_inverse (L : BlockJet u v G H) (hi : i ∈ screen u v)
    (hj : j ∈ screen u v) :
    dInv G⁻¹ H v i j =
      -∑ k ∈ screen u v, ∑ l ∈ screen u v, G⁻¹ i k * H v k l * G⁻¹ l j := by
  have he (l : Index) : (G⁻¹ * H v) i l * G⁻¹ l j =
      G⁻¹ j l * (∑ k ∈ screen u v, G⁻¹ i k * H v k l) := by
    rw [Matrix.mul_apply, L.sum_screen hi (fun k => H v k l), L.symm.inv.apply j l, mul_comm]
  rw [dInv, Matrix.neg_apply, Matrix.mul_apply]
  simp only [he]
  rw [L.sum_screen hj]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
  rw [L.symm.inv.apply j l, mul_comm]

lemma BlockJet.trace_inverse (L : BlockJet u v G H) :
    (∑ i ∈ screen u v, ∑ j ∈ screen u v, dInv G⁻¹ H v i j * form H u i j) =
      -2 * angularTrace u v G (pair u v G (form H v) (form H u)) := by
  rw [← L.trace_symm (pair u v G (form H v) (form H u)), angularTrace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he (j : Index) (hj : j ∈ screen u v) :
      dInv G⁻¹ H v i j * form H u i j =
      ∑ k ∈ screen u v, ∑ l ∈ screen u v,
        -(G⁻¹ i k * H v k l * G⁻¹ l j * form H u i j) := by
    rw [L.angular_inverse hi hj]
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_congr rfl he, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm, pair, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [lift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L.sym_form u i j]
  unfold form
  ring

def incoming (u v : Index) (g : Coord → Mat) (p : Coord) :=
  angularTrace u v (g p) (form (pdM g p) u)

lemma incoming_eq (u v : Index) (g : Coord → Mat) (p : Coord) :
    incoming u v g p = expansion u v (g p) (pdM g p) u :=
  trace_form u v (g p) (pdM g p) u

lemma dir_sum {F : Index → Coord → ℝ} {dF : Index → ℝ} {x : Index}
    (S : Finset Index) (h : ∀ i ∈ S, Directional p x (F i) (dF i)) :
    Directional p x (fun z => ∑ i ∈ S, F i z) (∑ i ∈ S, dF i) :=
  HasDerivAt.fun_sum (u := S) (fun i hi => h i hi)

/-- The variation of the inverse screen metric supplies exactly the
composition term in the derivative of the incoming expansion. -/
theorem incoming_derivative (hg : matrixSmooth g) (L : BlockJet u v (g p) (pdM g p)) :
    Directional p v (incoming u v g)
      (angularTrace u v (g p) (mixed u v g p) -
        2 * angularTrace u v (g p) (pair u v (g p) (form (pdM g p) v) (form (pdM g p) u))) := by
  have ht (i j : Index) : Directional p v (fun z => form (pdM g z) u i j)
      (mixed u v g p i j) := by
    rw [mixed_eq hg]
    exact (Directional.of_smooth (pdM_smooth hg u i j) v).div_const 2
  have hs : Gauge.Ctwo g p := fun i j => (hg i j).contDiffAt.of_le (by simp)
  have hd := dir_sum (screen u v) fun i _ => dir_sum (screen u v) fun j _ =>
    (inverse_pd hs L.unit v i j).mul (ht i j)
  simp only [Finset.sum_add_distrib, L.trace_inverse] at hd
  rw [sub_eq_add_neg, add_comm, ← neg_mul]
  exact hd

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
