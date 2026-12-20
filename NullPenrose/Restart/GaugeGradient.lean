module

public import NullPenrose.Restart.GaugeDouble

/-!
# The scalar wave operator in trace-connection divergence form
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

def drift (g : Coord → Mat) (p : Coord) (j : Index) : ℝ :=
  ∑ a, ∑ b, inv g p a b * Γ g j a b p

def wave (g : Coord → Mat) (f : Coord → ℝ) (p : Coord) : ℝ :=
  ∑ a, ∑ b, inv g p a b * pd a (pd b f) p

lemma δ_inv (h : Regular g p) (j : Index) :
    (∑ i, δ g i (fun z => inv g z i j) p) = -drift g p j := by
  have hd (i : Index) : pd i (fun z => inv g z i j) p =
      -((inv g p * (connection g i p)ᵀ) i j + (connection g i p * inv g p) i j) :=
    congrFun (congrFun (h.dMat_inv_conn i) i) j
  have ht : (∑ i, (connection g i p * inv g p) i j) =
      ∑ k, τ g k p * inv g p k j :=
    conn_trace g p (fun k => inv g p k j)
  simp only [δ,hd,sum_add_distrib,Finset.sum_neg_distrib,ht,neg_add_rev,add_assoc]
  simp only [drift,Matrix.mul_apply,transpose_apply,conn_apply]
  ring

lemma δ_prod {f k : Coord → ℝ} (hf : DifferentiableAt ℝ f p)
    (hk : DifferentiableAt ℝ k p) (i : Index) :
    δ g i (fun z => f z * k z) p = f p * pd i k p + δ g i f p * k p := by
  simp only [δ,pd_mul hf hk]
  ring

lemma δ_gradient (h : Regular g p) {f : Coord → ℝ} (hf : ContDiffAt ℝ 2 f p) :
    (∑ i, δ g i (fun z => ∑ j, inv g z i j * pd j f z) p) =
      wave g f p - ∑ j, drift g p j * pd j f p := by
  have hd (a : Index) := (contDiffAt_pd (m := 1) hf (by norm_num) a).differentiableAt (by norm_num)
  have he (i j : Index) := (h.metricNear.diffInv i j).fun_mul (hd j)
  simp only [δ_sum g (he _),δ_prod (h.metricNear.diffInv _ _) (hd _),sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [← Finset.sum_mul,δ_inv h,neg_mul,Finset.sum_neg_distrib]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
