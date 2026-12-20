module

public import NullPenrose.Restart.GaugeDerivatives

/-!
# Compatibility of the two Ricci formulas and the connection trace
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

def τ (g : Coord → Mat) (i : Index) (p : Coord) := ∑ k, Γ g k k i p

variable (h : Regular g p)
include h

lemma gamma_symm (k i j : Index) : Γ g k i j p = Γ g k j i p := h.chrArr_symm k i j

lemma gamma_pd_symm (a k i j : Index) : pd a (Γ g k i j) p = pd a (Γ g k j i) p :=
  h.dchrArr_symm a k i j

lemma tau_pd (a i : Index) : pd a (τ g i) p = ∑ k, pd a (Γ g k k i) p :=
  pd_sum _ (fun _ _ => h.diff_christoffel _ _ _) _

lemma contraction_pd (a i : Index) :
    RadialChart.pd a (fun q => RadialChart.contraction (RadialChart.christoffel g q) i) p =
      pd a (τ g i) p := by
  have he : (fun q => RadialChart.contraction (RadialChart.christoffel g q) i) =ᶠ[𝓝 p] τ g i :=
    h.eventually.mono fun _ hh => sum_congr rfl fun k _ => gamma_eq hh k k i
  have hd : DifferentiableAt ℝ (τ g i) p :=
    DifferentiableAt.fun_sum fun k _ => h.diff_christoffel k k i
  rw [pd_identify (hd.congr_of_eventuallyEq he),pd_congr he]

lemma formula (i j : Index) :
    ricci g (inv g) i j p =
      (∑ k, pd k (Γ g k i j) p) - pd j (τ g i) p +
      ∑ k, (Γ g k i j p * τ g k p - ∑ l, Γ g k j l p * Γ g l i k p) := by
  have hd (k) : pd k (Γ g k j i) p = pd k (Γ g k i j) p := gamma_pd_symm h _ _ _ _
  have ht : (∑ k, Γ g k i j p * τ g k p) =
      ∑ k, ∑ l, Γ g k k l p * Γ g l j i p := by
    simp only [τ,Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      rw [gamma_symm h l j i,mul_comm]
  have hs (k l) : Γ g l k i p = Γ g l i k p := gamma_symm h _ _ _
  simp only [ricci,riemann, ← show Γ g = christoffel g (inv g) from rfl,hd,hs,
    sum_sub_distrib,sum_add_distrib,tau_pd h,ht]
  ring

lemma ricci_identify (i j : Index) :
    RadialChart.ricci g p i j = ricci g (inv g) i j p := by
  rw [formula h]
  simp only [RadialChart.ricci,Matrix.add_apply,Matrix.sub_apply,RadialChart.gradient,
    RadialChart.divergence,RadialChart.quadratic,Matrix.of_apply,contraction_pd h,
    gamma_pd h,gamma_eq h]
  simp only [τ,RadialChart.contraction,gamma_eq h]

lemma tau_closed (i j : Index) : pd i (τ g j) p = pd j (τ g i) p := by
  have he := h.ricci_symm i j
  rw [formula h,formula h] at he
  have hq : (∑ k, ∑ l, Γ g k j l p * Γ g l i k p) =
      ∑ k, ∑ l, Γ g k i l p * Γ g l j k p := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  simp only [sum_sub_distrib,hq,fun k => gamma_pd_symm h k k j i,
    fun k => gamma_symm h k j i] at he
  linarith

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
