module

public import NullPenrose.Restart.GaugeTrace

/-!
# Covariant divergence of metric multiples and linear combinations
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

lemma diff_add (hA : C1 A p) (hB : C1 B p) : C1 (fun z => A z + B z) p :=
  fun i j => (hA i j).add (hB i j)

lemma div_add (hA : C1 A p) (hB : C1 B p) (i : Index) :
    div g (fun z => A z + B z) i p = div g A i p + div g B i p := by
  simp only [div,D_add hA hB,Matrix.add_apply,mul_add,sum_add_distrib]

lemma diff_sub (hA : C1 A p) (hB : C1 B p) : C1 (fun z => A z - B z) p :=
  fun i j => (hA i j).sub (hB i j)

lemma div_sub (hA : C1 A p) (hB : C1 B p) (i : Index) :
    div g (fun z => A z - B z) i p = div g A i p - div g B i p := by
  simp only [div,D_sub hA hB,Matrix.sub_apply,mul_sub,sum_sub_distrib]

lemma diff_smul (hA : C1 A p) {f : Coord → ℝ} (hf : DifferentiableAt ℝ f p) :
    C1 (fun z => f z • A z) p := fun i j => hf.mul (hA i j)

lemma diff_transpose (hA : C1 A p) : C1 (fun z => (A z)ᵀ) p := fun i j => hA j i

lemma div_const (hA : C1 A p) (c : ℝ) (i : Index) :
    div g (fun z => c • A z) i p = c * div g A i p := by
  simp only [div,D_smul hA (differentiableAt_const c),pd_eventually_const
    (Filter.Eventually.of_forall fun _ => rfl),zero_smul,zero_add,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_left_comm c]

lemma div_metric (h : Regular g p) {f : Coord → ℝ} (hf : DifferentiableAt ℝ f p) (i : Index) :
    div g (fun z => f z • g z) i p = pd i f p := by
  simp only [div,D_smul h.metricNear.diff hf,D_metric h,smul_zero,add_zero,Matrix.smul_apply,
    smul_eq_mul]
  exact inverse_sum h (fun a => pd a f p) i

lemma div_congr (he : A =ᶠ[𝓝 p] B) (j : Index) : div g A j p = div g B j p := by
  simp only [div,D_congr he]

lemma tr_transpose (h : Regular g p) (A : Mat) :
    (inv g p * Aᵀ).trace = (inv g p * A).trace := by
  rw [← Matrix.trace_transpose (inv g p * Aᵀ),transpose_mul,transpose_transpose,
    h.metricNear.inv_symm,Matrix.trace_mul_comm]

lemma tr_metric (h : Regular g p) : (inv g p * g p).trace = 4 := by
  rw [h.metricNear.inv_mul]
  norm_num

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
