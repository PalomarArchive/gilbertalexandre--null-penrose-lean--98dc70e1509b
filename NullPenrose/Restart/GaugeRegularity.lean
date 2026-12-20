module

public import NullPenrose.Restart.GaugeSmooth

/-!
# Joint smoothness of the wave system coefficients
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

lemma regular_at (hg : SmoothAt g p) (hs : ∀ᶠ z in 𝓝 p, (g z)ᵀ = g z)
    (hu : IsUnit (g p)) : Regular g p := by
  refine ⟨fun i j => (hg i j).of_le (by simp),
    fun i j => (inv_smooth hg hu i j).of_le (by simp),?_,hs⟩
  have hc : ContinuousAt (fun z => (g z).det) p := by
    unfold ContinuousAt
    simp only [Matrix.det_apply']
    exact tendsto_finsetSum _ fun σ _ => tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun i _ => (hg (σ i) i).continuousAt.tendsto)
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at hu
  filter_upwards [hc.eventually_ne hu] with z hz using
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz)

lemma lift_base (x : Errors) {v : Coord → ℝ} (hv : ContDiffAt ℝ ∞ v p) :
    ContDiffAt ℝ ∞ (fun q : Coord × Errors => v q.1) (p,x) := by
  have h : ContDiffAt ℝ ∞ Prod.fst (p,x) := contDiffAt_fst
  exact hv.comp (p,x) h

lemma dx (x : Errors) (j : Index) :
    ContDiffAt ℝ ∞ (fun q : Coord × Errors => q.2.1 j) (p,x) := by fun_prop

lemma dy (x : Errors) (i j : Index) :
    ContDiffAt ℝ ∞ (fun q : Coord × Errors => q.2.2.1 i j) (p,x) := by fun_prop

lemma du (x : Errors) (j : Index) :
    ContDiffAt ℝ ∞ (fun q : Coord × Errors => q.2.2.2 j) (p,x) := by fun_prop

variable (hg : SmoothAt g p) (hi : SmoothAt (inv g) p) (x : Errors)
include hg hi

lemma cov_smooth (a b : Index) :
    ContDiffAt ℝ ∞ (fun q : Coord × Errors => cov g q.1 q.2.1 q.2.2.1 a b) (p,x) := by
  unfold cov
  exact ContDiffAt.sub (dy x a b) (ContDiffAt.sum fun k _ =>
    (lift_base x (gamma_smooth hg hi k a b)).mul (dx x k))

lemma lower_smooth (a b j : Index) :
    ContDiffAt ℝ ∞ (fun q : Coord × Errors => lower g q.1 q.2.1 q.2.2.1 a b j) (p,x) := by
  have he (k i l : Index) : ContDiffAt ℝ ∞ (fun q : Coord × Errors => Γ g k i l q.1) (p,x) :=
    lift_base x (gamma_smooth hg hi k i l)
  have hd (k : Index) : ContDiffAt ℝ ∞ (fun q : Coord × Errors => pd a (Γ g k b j) q.1) (p,x) :=
    lift_base x (pd_smooth (gamma_smooth hg hi k b j) a)
  unfold lower
  exact ((ContDiffAt.sum fun k _ => ((hd k).mul (dx x k)).add
    ((he k b j).mul (dy x a k))).add (ContDiffAt.sum fun k _ =>
      (he k a b).mul (cov_smooth hg hi x k j))).add
    (ContDiffAt.sum fun k _ => (he k a j).mul (cov_smooth hg hi x b k))

theorem RHS_smooth (hf : SmoothAt F p) (j : Index) :
    ContDiffAt ℝ ∞
      (fun q : Coord × Errors => RHS g F q.1 j q.2.1 q.2.2.1 q.2.2.2) (p,x) := by
  have hv (a b : Index) : ContDiffAt ℝ ∞ (fun q : Coord × Errors => inv g q.1 a b) (p,x) :=
    lift_base x (hi a b)
  have hu (k : Index) :
      ContDiffAt ℝ ∞ (fun q : Coord × Errors => (inv g q.1 * (F q.1)ᵀ) k j) (p,x) := by
    simp only [Matrix.mul_apply,transpose_apply]
    exact ContDiffAt.sum fun l _ => (hv k l).mul (lift_base x (hf j l))
  unfold RHS minor
  exact (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    (hv a b).mul (((lower_smooth hg hi x a b j).add (lower_smooth hg hi x a j b)).sub
      (lower_smooth hg hi x j a b))).add (contDiffAt_const.mul
        (ContDiffAt.sum fun k _ => ContDiffAt.mul (du x k) (hu k)))

theorem coupling_smooth (hf : SmoothAt F p) :
    ContDiffAt ℝ ∞ (fun q : Coord × Errors => coupling g F q.1 q.2) (p,x) :=
  contDiffAt_pi.mpr fun j => RHS_smooth hg hi x hf j

end Gauge

end NullPenrose.ShearedFit.RN.Pulse.Development
