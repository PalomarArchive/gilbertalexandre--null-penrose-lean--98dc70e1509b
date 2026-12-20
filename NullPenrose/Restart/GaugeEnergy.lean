module

public import NullPenrose.Restart.GaugeCurrent

/-!
# Covariant derivative and trace of the Maxwell square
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

def square (g F : Coord → Mat) (p : Coord) := F p * inv g p * (F p)ᵀ

lemma diff_square (h : Regular g p) (hf : C1 F p) : C1 (square g F) p :=
  diff_mul (diff_mul hf h.metricNear.diffInv) (diff_transpose hf)

lemma D_square (h : Regular g p) (hf : C1 F p) (a : Index) :
    D g (square g F) a p = D g F a p * inv g p * (F p)ᵀ +
      F p * inv g p * (D g F a p)ᵀ := by
  rw [← D_transpose]
  exact D_prod h hf (diff_transpose hf) a

lemma tr_pair (g F : Coord → Mat) (p : Coord) (A : Mat) :
    (inv g p * (F p * inv g p * Aᵀ)).trace =
      ∑ i, ∑ j, up g F p i j * A i j := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,transpose_apply,up]

lemma tr_pair_swap (h : Regular g p) (A B : Mat) :
    (inv g p * (A * inv g p * Bᵀ)).trace = (inv g p * (B * inv g p * Aᵀ)).trace := by
  conv_lhs =>
    rw [← Matrix.trace_transpose,transpose_mul,transpose_mul,transpose_mul,
      transpose_transpose,h.metricNear.inv_symm,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma pd_square (h : Regular g p) (hf : C1 F p) (j : Index) :
    pd j (tr g (square g F)) p =
      2 * ∑ a, ∑ b, up g F p a b * D g F j p a b := by
  rw [pd_trace h (diff_square h hf),D_square h hf,Matrix.mul_add,trace_add,
    tr_pair_swap h (D g F j p),tr_pair, two_mul]

def energy (g F : Coord → Mat) (p : Coord) : Mat :=
  (2:ℝ) • (square g F p - ((1/4:ℝ) * tr g (square g F) p) • g p)

lemma diff_energy (h : Regular g p) (hf : C1 F p) : C1 (energy g F) p :=
  diff_smul (diff_sub (diff_square h hf) (diff_smul h.metricNear.diff
    ((differentiableAt_const _).mul (diff_tr h (diff_square h hf))))) (differentiableAt_const _)

lemma stress_energy (h : Regular g p) :
    RadialChart.stress (g p) (F p) = energy g F p := by
  have he : RadialChart.raised (g p) (F p) = up g F p := by
    change inv g p * F p * (inv g p)ᵀ = _
    rw [h.metricNear.inv_symm]; rfl
  rw [RadialChart.stress,energy,tr,show inv g p * square g F p =
    inv g p * (F p * inv g p * (F p)ᵀ) from rfl,tr_pair,he]
  simp only [mul_comm _ (up g F p _ _),one_div,← div_eq_inv_mul]
  rfl

lemma tr_energy (h : Regular g p) : (inv g p * energy g F p).trace = 0 := by
  simp only [energy,Matrix.mul_smul,Matrix.mul_sub,trace_smul,trace_sub,tr_metric h,
    smul_eq_mul,tr]
  ring

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
