module

public import NullPenrose.Restart.GaugeContraction

/-!
# The Maxwell current and the cyclic identity in covariant coordinates
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function Finset
open NullPenrose.Curvature
namespace Gauge
open scoped ContDiff


variable {g F : Coord → Mat} {p : Coord}

lemma current_div (h : Regular g p) (hf : C1 F p) (j : Index) :
    current4 g F p j = div g F j p := by
  simp only [current4,div,D_apply,gamma_eq h,pd_identify (hf _ _),sum_add_distrib,inv,
    sub_add_eq_sub_sub]

lemma closed_cov (h : Regular g p) (hf : C1 F p) (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z)
    (hc : ClosedAt F p) (i j k : Index) :
    D g F i p j k + D g F j p k i + D g F k p i j = 0 := by
  have he (a b c : Index) :
      (∑ u, Γ g u a b p * F p u c) = -(∑ u, Γ g u b a p * F p c u) := by
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [gamma_symm h u a b,alt hF u c,mul_neg]
  have hr := hc i j k
  simp only [pd_identify (hf _ _)] at hr
  simp only [D_apply,he]
  linarith only [hr]

def up (g F : Coord → Mat) (p : Coord) : Mat := inv g p * F p * inv g p

lemma up_alt (h : Regular g p) (hF : (F p)ᵀ = -F p) :
    (up g F p)ᵀ = -up g F p := by
  simp only [up,transpose_mul,h.metricNear.inv_symm,hF,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_assoc]

lemma d_up (h : Regular g p) (hf : C1 F p) (a : Index) :
    dMat (up g F) a p = inv g p * D g F a p * inv g p -
      connection g a p * up g F p - up g F p * (connection g a p)ᵀ := by
  unfold up
  rw [dmat_mul (diff_mul h.metricNear.diffInv hf) h.metricNear.diffInv,
    dmat_mul h.metricNear.diffInv hf,h.dMat_inv_conn]
  unfold D connection
  noncomm_ring

lemma alt_contraction (A B : Mat) (hA : Aᵀ = A) (hB : Bᵀ = -B) :
    (∑ i, ∑ j, A i j * B i j) = 0 := by
  have hh : (∑ i, ∑ j, A i j * B i j) = -(∑ i, ∑ j, A i j * B i j) := by
    conv_lhs => rw [sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [symm_apply_of_transpose hA j i,
      show B j i = -B i j from congrFun (congrFun hB i) j,mul_neg]
  linarith only [hh]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
