module

public import NullPenrose.Restart.GaugeArrays

/-!
# Traces, gradients and divergence in the coordinate frame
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

variable {A B : Coord → Mat}

lemma D_smul (hA : C1 A p) {f : Coord → ℝ} (hf : DifferentiableAt ℝ f p) (a : Index) :
    D g (fun z => f z • A z) a p = pd a f p • A p + f p • D g A a p := by
  have he : dMat (fun z => f z • A z) a p = pd a f p • A p + f p • dMat A a p := by
    ext i j
    simp only [dMat,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,of_apply,pd_mul hf (hA i j)]
  unfold D
  rw [he, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_sub]
  abel

lemma D_add (hA : C1 A p) (hB : C1 B p) (a : Index) :
    D g (fun z => A z + B z) a p = D g A a p + D g B a p := by
  ext i j
  simp only [D_apply, Matrix.add_apply,pd_add (hA i j) (hB i j),mul_add,sum_add_distrib]
  ring

lemma D_sub (hA : C1 A p) (hB : C1 B p) (a : Index) :
    D g (fun z => A z - B z) a p = D g A a p - D g B a p := by
  ext i j
  simp only [D_apply, Matrix.sub_apply,pd_sub (hA i j) (hB i j),mul_sub,sum_sub_distrib]
  ring

lemma D_congr (he : A =ᶠ[𝓝 p] B) (a : Index) : D g A a p = D g B a p := by
  have hd : dMat A a p = dMat B a p := by
    ext i j
    exact pd_congr (he.mono fun _ h => by rw [h]) a
  unfold D
  rw [hd, he.self_of_nhds]

lemma alt (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z) (i j : Index) :
    F p i j = -F p j i := congrFun (congrFun hF.self_of_nhds j) i

lemma D_alternating (hF : ∀ᶠ z in 𝓝 p, (F z)ᵀ = -F z) (hf : C1 F p) (a : Index) :
    (D g F a p)ᵀ = - D g F a p := by
  have he : (fun z => (F z)ᵀ) =ᶠ[𝓝 p] (fun z => (-1:ℝ) • F z) := by
    filter_upwards [hF] with z hz
    simp [hz]
  rw [← D_transpose,D_congr he,D_smul hf (differentiableAt_const _),pd_eventually_const
    (Filter.Eventually.of_forall fun _ => rfl)]
  simp

lemma diff_tr (h : Regular g p) (hA : C1 A p) : DifferentiableAt ℝ (tr g A) p :=
  by
    change DifferentiableAt ℝ (fun z => ∑ i, (inv g z * A z) i i) p
    exact DifferentiableAt.fun_sum fun i _ => diff_mul h.metricNear.diffInv hA i i

lemma pd_trace (h : Regular g p) (hA : C1 A p) (a : Index) :
    pd a (tr g A) p = (inv g p * D g A a p).trace := by
  have ht : pd a (tr g A) p = (dMat (fun z => inv g z * A z) a p).trace :=
    pd_sum Finset.univ (fun i _ => diff_mul h.metricNear.diffInv hA i i) a
  rw [ht,dmat_mul h.metricNear.diffInv hA,h.dMat_inv_conn]
  let X := connection g a p
  change ((-(inv g p * Xᵀ + X * inv g p)) * A p + inv g p * dMat A a p).trace =
    (inv g p * (dMat A a p - Xᵀ * A p - A p * X)).trace
  rw [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub,Matrix.mul_sub,trace_add,trace_neg,
    trace_add,trace_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc X, Matrix.trace_mul_comm X]
  ring

lemma tr_apply (h : Regular g p) (A : Mat) :
    (inv g p * A).trace = ∑ i, ∑ j, inv g p i j * A i j := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (· * A i j) (symm_apply_of_transpose h.metricNear.inv_symm j i)

lemma inverse_sum (h : Regular g p) (v : Coord) (j : Index) :
    (∑ a, ∑ b, inv g p a b * (v a * g p b j)) = v j := by
  have he (a : Index) : (∑ b, inv g p a b * g p b j) = (1:Mat) a j :=
    congrFun (congrFun h.metricNear.inv_mul a) j
  simp_rw [mul_left_comm (inv g p _ _) (v _),← Finset.mul_sum,he]
  simp [Matrix.one_apply]

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
