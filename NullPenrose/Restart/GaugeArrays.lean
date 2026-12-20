module

public import NullPenrose.Restart.GaugeRicci

/-!
# Covariant differentiation of two-index arrays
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

abbrev C1 (A : Coord → Mat) (p : Coord) := ∀ i j, DifferentiableAt ℝ (fun z => A z i j) p

def connection (g : Coord → Mat) (a : Index) (p : Coord) : Mat :=
  connMat (chrArr g (inv g) p) a

def D (g A : Coord → Mat) (a : Index) (p : Coord) : Mat :=
  dMat A a p - (connection g a p)ᵀ * A p - A p * connection g a p

def tr (g A : Coord → Mat) (p : Coord) : ℝ := ((inv g p) * A p).trace

def div (g A : Coord → Mat) (j : Index) (p : Coord) : ℝ :=
  ∑ a, ∑ b, inv g p a b * D g A a p b j

lemma conn_apply (a i j : Index) : connection g a p i j = Γ g i a j p := rfl

lemma D_apply (A : Coord → Mat) (a i j : Index) :
    D g A a p i j = pd a (fun z => A z i j) p -
      (∑ k, Γ g k a i p * A p k j) - ∑ k, Γ g k a j p * A p i k := by
  simp only [D,dMat,Matrix.sub_apply,Matrix.of_apply,Matrix.mul_apply,transpose_apply,conn_apply]
  congr 1
  exact sum_congr rfl fun k _ => mul_comm _ _

lemma D_metric (h : Regular g p) (a : Index) : D g g a p = 0 := by
  unfold D connection
  rw [h.compat,add_sub_cancel_left,sub_self]

lemma D_transpose (g A : Coord → Mat) (a : Index) (p : Coord) :
    D g (fun z => (A z)ᵀ) a p = (D g A a p)ᵀ := by
  unfold D
  rw [transpose_sub,transpose_sub,transpose_mul,transpose_mul,transpose_transpose,
    sub_right_comm]
  rfl

variable {A B : Coord → Mat}

lemma diff_mul (hA : C1 A p) (hB : C1 B p) : C1 (fun z => A z * B z) p := by
  intro i j
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hA i k).fun_mul (hB k j)

lemma dmat_mul (hA : C1 A p) (hB : C1 B p) (a : Index) :
    dMat (fun z => A z * B z) a p = dMat A a p * B p + A p * dMat B a p := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,dMat,Matrix.of_apply]
  rw [pd_sum _ (fun k _ => (hA i k).fun_mul (hB k j))]
  simp only [pd_mul (hA _ _) (hB _ _),sum_add_distrib]

lemma D_prod (h : Regular g p) (hA : C1 A p) (hB : C1 B p) (a : Index) :
    D g (fun z => A z * inv g z * B z) a p =
      D g A a p * inv g p * B p + A p * inv g p * D g B a p := by
  unfold D connection
  rw [dmat_mul (diff_mul hA h.metricNear.diffInv) hB,dmat_mul hA h.metricNear.diffInv,
    h.dMat_inv_conn]
  noncomm_ring

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
