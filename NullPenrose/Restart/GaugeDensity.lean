module

public import NullPenrose.Restart.GaugeCurrent

/-!
# The trace connection and divergence of a raised two-form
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

def δ (g : Coord → Mat) (a : Index) (f : Coord → ℝ) (p : Coord) : ℝ :=
  pd a f p + τ g a p * f p

lemma conn_trace (g : Coord → Mat) (p : Coord) (f : Coord) :
    (∑ a, ∑ k, connection g a p a k * f k) = ∑ k, τ g k p * f k := by
  simp only [τ,Finset.sum_mul,conn_apply]
  rw [sum_comm]

lemma current_up (h : Regular g p) (hf : C1 F p) (hF : (F p)ᵀ = -F p) (j : Index) :
    (∑ a, δ g a (fun z => up g F z a j) p) = ∑ k, inv g p j k * div g F k p := by
  have ht : (∑ a, (connection g a p * up g F p) a j) =
      ∑ k, τ g k p * up g F p k j :=
    conn_trace g p (fun k => up g F p k j)
  have hs : (∑ a, (up g F p * (connection g a p)ᵀ) a j) = 0 := by
    have hh := alt_contraction (Matrix.of fun a b => Γ g j a b p) (up g F p)
      (by ext i l; exact gamma_symm h j l i) (up_alt h hF)
    simp only [Matrix.mul_apply,transpose_apply,conn_apply,Matrix.of_apply] at *
    simpa only [mul_comm] using hh
  have hd (a : Index) : pd a (fun z => up g F z a j) p =
      (inv g p * D g F a p * inv g p) a j - (connection g a p * up g F p) a j -
        (up g F p * (connection g a p)ᵀ) a j :=
    congrFun (congrFun (d_up h hf a) a) j
  simp only [δ,hd,sum_add_distrib,sum_sub_distrib,ht,hs,sub_zero,sub_add_cancel]
  simp only [Matrix.mul_apply,div,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
  rw [symm_apply_of_transpose h.metricNear.inv_symm k j,mul_comm,Finset.mul_sum]

lemma tau_diff (h : Regular g p) (a : Index) : DifferentiableAt ℝ (τ g a) p :=
  DifferentiableAt.fun_sum fun _ _ => h.diff_christoffel _ _ _

lemma δ_diff (h : Regular g p) {f : Coord → ℝ} (hf : ContDiffAt ℝ 2 f p) (a : Index) :
    DifferentiableAt ℝ (δ g a f) p :=
  ((contDiffAt_pd (m := 1) hf (by norm_num) a).differentiableAt (by norm_num)).add
    ((tau_diff h a).mul (hf.differentiableAt (by norm_num)))

lemma δ_comm (h : Regular g p) {f : Coord → ℝ} (hf : ContDiffAt ℝ 2 f p) (a b : Index) :
    δ g a (δ g b f) p = δ g b (δ g a f) p := by
  have hd := hf.differentiableAt (by norm_num)
  have he (i : Index) := (contDiffAt_pd (m := 1) hf (by norm_num) i).differentiableAt (by norm_num)
  unfold δ
  simp only [pd_add (he _) ((tau_diff h _).fun_mul hd),pd_mul (tau_diff h _) hd,
    pd_comm hf a b,tau_closed h a b]
  ring

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
