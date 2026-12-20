module

public import NullPenrose.Characteristic.LegJoined

/-!
# Normal derivatives of the angular Christoffel coefficients on a leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v i j : Index} {G : Mat} {H : Index → Mat}
  {g g₀ : Coord → Mat} {p : Coord} {Ω : Set Coord}

lemma NullBlock.normal_gamma (N : NullBlock u v G) (H : Index → Mat) (i j : Index) :
    gamma (dInv G⁻¹ H u) H u i j = ∑ k, H u v k * gamma G⁻¹ H k i j := by
  have he (l : Index) : dInv G⁻¹ H u u l = ∑ k, H u v k * G⁻¹ k l := by
    simp only [dInv, Matrix.neg_apply, Matrix.mul_apply, N.sum_u (fun i => H u i _),
      neg_mul, Finset.sum_neg_distrib, neg_neg]
  simp only [gamma, Matrix.of_apply, he, Finset.sum_mul, Finset.sum_div, Finset.mul_sum,
    mul_div_assoc, mul_assoc]
  exact Finset.sum_comm

lemma normal_principal (hg : matrixSmooth g) (N : NullBlock u v (g p)) (i j : Index) :
    gamma (g p)⁻¹ ((metricJet g p).second u) u i j =
      mixed u v g p i j -
      (pd i (fun z => pdM g z u v j) p + pd j (fun z => pdM g z u v i) p) / 2 := by
  rw [gamma, Matrix.of_apply, N.sum_u, mixed_eq hg]
  have hs : Gauge.Ctwo g p := fun x y => (hg x y).contDiffAt.of_le (by simp)
  rw [second_commute hs u i, second_commute hs u j, second_commute hs u v]
  simp only [metricJet, pdM, Matrix.of_apply]
  ring

lemma normal_derivative (hg : matrixSmooth g) (N : NullBlock u v (g p)) (i j : Index) :
    pd u (fun z => christoffel g z u i j) p =
      (∑ k, pdM g p u v k * gamma (g p)⁻¹ (pdM g p) k i j) + mixed u v g p i j -
        (pd i (fun z => pdM g z u v j) p + pd j (fun z => pdM g z u v i) p) / 2 := by
  rw [(gamma_directional hg N.unit u u i j).pd_eq, ← N.normal_gamma, add_sub_assoc,
    ← normal_principal hg N]
  simp only [MetricJet.gammaDiff, Matrix.of_apply, Finset.sum_add_distrib, add_div]
  rfl

namespace Joined

variable (J : Joined u v g g₀ Ω) (hp : p ∈ Ω)
include J hp

lemma mixed_tangent (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    pd i (fun z => pdM g z u v j) p = pd i (fun z => pdM g₀ z u v j) p :=
  (J.through p hp).partial (mem_screen.mp hi).1 (pdM_smooth J.smooth u v j)
    (pdM_smooth J.reference u v j) (fun z hz =>
      (J.matching z hz).low j (mem_screen.mp hj).1) hp

lemma normal_pd (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    pd u (fun z => christoffel g z u i j) p - pd u (fun z => christoffel g₀ z u i j) p =
      (pdM g p u u v - pdM g₀ p u u v) * form (pdM g p) v i j +
        (mixed u v g p i j - mixed u v g₀ p i j) := by
  have M := J.matching p hp
  have N : NullBlock u v (g₀ p) := by rw [← J.same hp]; exact M.left.toNullBlock
  have he : (∑ k ∈ screen u v, pdM g p u v k * gamma (g p)⁻¹ (pdM g p) k i j) =
      ∑ k ∈ screen u v, pdM g₀ p u v k * gamma (g p)⁻¹ (pdM g₀ p) k i j := by
    exact Finset.sum_congr rfl fun k hk => by
      rw [M.low k (mem_screen.mp hk).1, M.connection_angular hk (mem_screen.mp hi).1
        (mem_screen.mp hj).1]
  rw [normal_derivative J.smooth M.left.toNullBlock, normal_derivative J.reference N,
    ← J.same hp, J.mixed_tangent hp hi hj, J.mixed_tangent hp hj hi,
    split N.distinct, split N.distinct, he, M.left.normal_u hi hj, M.right.normal_u hi hj,
    ← M.form_v, M.low v N.distinct.symm, J.affine p hp, (M.left.symmetric u).apply u v,
    (M.right.symmetric u).apply u v]
  ring

lemma divergence_diff (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    RadialChart.divergence (christoffel g) p i j -
      RadialChart.divergence (christoffel g₀) p i j =
      (pdM g p u u v - pdM g₀ p u u v) * form (pdM g p) v i j +
        2 * (mixed u v g p i j - mixed u v g₀ p i j) := by
  have M := J.matching p hp
  have he := Finset.sum_congr rfl (fun k hk => J.screen_pd hp hi hj (k := k) hk)
  simp only [RadialChart.divergence, Matrix.of_apply]
  rw [split M.left.distinct, split M.left.distinct, he, (J.generator_pd hp hi hj).1,
    (J.generator_pd hp hi hj).2]
  linarith only [J.normal_pd hp hi hj]

end Joined

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
