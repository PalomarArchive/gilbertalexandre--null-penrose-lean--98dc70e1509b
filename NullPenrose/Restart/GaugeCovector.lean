module

public import NullPenrose.Restart.GaugeBianchi

/-!
# The gauge covector and the lower order connection coefficients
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

variable {C : Coord → Coord} {ν : ℝ} {Υ : Coord → ℝ}

abbrev Two (C : Coord → Coord) (p : Coord) := ∀ i, ContDiffAt ℝ 2 (fun z => C z i) p

def grad (C : Coord → Coord) (p : Coord) (a i : Index) := pd a (fun z => C z i) p

def cov (g : Coord → Mat) (p : Coord) (x : Coord) (y : Index → Coord) (i j : Index) :=
  y i j - ∑ k, Γ g k i j p * x k

def G (g : Coord → Mat) (C : Coord → Coord) (p : Coord) : Mat :=
  Matrix.of (cov g p (C p) (grad C p))

lemma diff_cov (h : Regular g p) (hc : Two C p) : C1 (G g C) p := by
  intro i j
  exact ((contDiffAt_pd (m := 1) (hc j) (by norm_num) i).differentiableAt (by norm_num)).sub
    (DifferentiableAt.fun_sum fun k _ => (h.diff_christoffel k i j).fun_mul
      ((hc k).differentiableAt (by norm_num)))

lemma cov_identify (h : Regular g p) (hc : Two C p) (i j : Index) :
    covDeriv g C p i j = G g C p i j := by
  simp only [covDeriv,G,Matrix.of_apply,cov,grad,gamma_eq h,
    pd_identify ((hc _).differentiableAt (by norm_num))]

lemma ric_source (h : Regular g p) (hc : Two C p) (he : ReducedAt g F ν C Υ p) :
    Ric g p = source g F ν (G g C) p := by
  ext i j
  have hd := he.einstein i j
  rw [ricci_identify h,stress_energy h,cov_identify h hc,cov_identify h hc] at hd
  simp only [Ric,Matrix.of_apply,source,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.transpose_apply,hd]
  ring

def lower (g : Coord → Mat) (p : Coord) (x : Coord) (y : Index → Coord)
    (a i j : Index) : ℝ :=
  (∑ k, (pd a (Γ g k i j) p * x k + Γ g k i j p * y a k)) +
    (∑ k, Γ g k a i p * cov g p x y k j) +
    ∑ k, Γ g k a j p * cov g p x y i k

lemma D_cov (h : Regular g p) (hc : Two C p) (a i j : Index) :
    D g (G g C) a p i j =
      pd a (pd i (fun z => C z j)) p - lower g p (C p) (grad C p) a i j := by
  have d1 (k : Index) := (hc k).differentiableAt (by norm_num)
  have d2 := (contDiffAt_pd (m := 1) (hc j) (by norm_num) i).differentiableAt (by norm_num)
  have ds (k : Index) := (h.diff_christoffel k i j).fun_mul (d1 k)
  rw [D_apply]
  simp only [G,Matrix.of_apply,cov,grad,lower,Γ,pd_sub d2 (DifferentiableAt.fun_sum
    fun k _ => ds k),pd_sum _ (fun k _ => ds k),pd_mul (h.diff_christoffel _ _ _) (d1 _)]
  ring

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
