module

public import NullPenrose.Restart.CornerActualLegJets

/-!
# Subtraction of two metric jets after a common change of coordinates
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein

open Stereo Quasilinear.Wave

variable {g h : Spacetime → Mat} {F : Spacetime → Spacetime} {p : Spacetime}
    {i : Index}

theorem pdM_deriv {A : Mat}
    (hd : HasDerivAt (g ∘ update p i) A (p i)) : pdM g p i = A := by
  ext j k
  exact ((Einstein.component j k).hasFDerivAt.comp_hasDerivAt (p i) hd).deriv

theorem derivative_slice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Spacetime → X} (hg : DifferentiableAt ℝ f p) (i : Index) :
    HasDerivAt (f ∘ update p i) (fderiv ℝ f p (e i)) (p i) := by
  have hp : DifferentiableAt ℝ f (update p i (p i)) := by rwa [update_eq_self]
  simpa only [update_eq_self,e] using
    hp.hasFDerivAt.comp_hasDerivAt (p i) (hasDerivAt_update p i (p i))

theorem pdM_direction (hg : DifferentiableAt ℝ g p) (i : Index) :
    pdM g p i = fderiv ℝ g p (e i) := pdM_deriv (derivative_slice hg i)

theorem pdM_sub (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p) (i : Index) :
    pdM (g - h) p i = pdM g p i - pdM h p i := by
  rw [pdM_direction hg,pdM_direction hh]
  exact pdM_deriv ((derivative_slice hg i).sub (derivative_slice hh i))

theorem pull_difference (hf : ContDiffAt ℝ ∞ F p)
    (hg : DifferentiableAt ℝ g (F p)) (hh : DifferentiableAt ℝ h (F p))
    (he : g (F p) = h (F p)) (i : Index) :
    pdM (pullMetric F g) p i - pdM (pullMetric F h) p i =
      Rechart.pull (jacMat F p) (fderiv ℝ (g - h) (F p) (jacMat F p *ᵥ e i)) := by
  have ht : ContDiffAt ℝ ∞ (fun z => (jacMat F z)ᵀ) p :=
    Normalized.smooth_matrix fun a b => contDiffAt_jacMat hf (by simp) b a
  have h₁ := derivative_slice (ht.differentiableAt (by simp)) i
  have h₂ := derivative_slice ((Normalized.jacobian_contDiff hf).differentiableAt (by simp)) i
  have hf' := hf.differentiableAt (by simp)
  have hk := derivative_slice (((hg.sub hh).comp p hf')) i
  have hm := (h₁.mul hk).mul h₂
  have hsub : pullMetric F g - pullMetric F h = pullMetric F (g-h) := by
    funext z
    simp only [Pi.sub_apply,pullMetric,Matrix.mul_sub,Matrix.sub_mul]
  have he' : (g-h) (F p) = 0 := sub_eq_zero.mpr he
  have dif (m : Spacetime → Mat) (hm : DifferentiableAt ℝ m (F p)) :
      DifferentiableAt ℝ (pullMetric F m) p :=
    ((ht.differentiableAt (by simp)).mul (hm.comp p hf')).mul
      ((Normalized.jacobian_contDiff hf).differentiableAt (by simp))
  rw [← pdM_sub (dif _ hg) (dif _ hh),hsub,differential hf']
  apply pdM_deriv
  simpa only [Pi.mul_apply,Function.comp_apply, update_eq_self, he', Matrix.mul_zero,Matrix.zero_mul,zero_add,
    add_zero,fderiv_comp _ (hg.sub hh) hf',ContinuousLinearMap.comp_apply, Rechart.pull] using! hm

theorem pair_component (M : Mat) (i j : Index) : pair M (e i) (e j) = M i j := by
  simp [e,RadialChart.pair,Matrix.mulVec,dotProduct,Pi.single_apply]

theorem pull_pair (J M : Mat) (v w : Spacetime) :
    pair (Rechart.pull J M) v w = pair M (J *ᵥ v) (J *ᵥ w) := by
  rw [RadialChart.pair,RadialChart.pair,Rechart.pull,← mulVec_mulVec,
    ← mulVec_mulVec,dotProduct_mulVec v,vecMul_transpose]

theorem pull_component (J M : Mat) (i j : Index) :
    Rechart.pull J M i j = pair M (J *ᵥ e i) (J *ᵥ e j) := by
  rw [← pair_component (Rechart.pull J M) i j,pull_pair]

theorem derivative_eq (hg : DifferentiableAt ℝ g p) (hh : DifferentiableAt ℝ h p)
    (he : ∀ i, i ≠ 1 → pdM g p i = pdM h p i) (v : Spacetime) :
    fderiv ℝ (g-h) p v = v 1 • (pdM g p 1 - pdM h p 1) := by
  have hv : v = ∑ i, v i • e i := by
    ext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hv,map_sum]
  rw [Finset.sum_eq_single (1:Index)]
  · rw [map_smul,← pdM_direction (hg.sub hh),pdM_sub hg hh]
  · intro j _ hj
    rw [map_smul,← pdM_direction (hg.sub hh),pdM_sub hg hh,he j hj,sub_self,smul_zero]
  simp

namespace Agreement

variable {z w : Bool → Slice → Value} {s₀ : ℝ} {l : Sphere → ℝ} {j : Bool}
    (he : Agreement z w s₀ l j p)

include he

theorem value : metric (z j) p = pullMetric (old s₀ l j) (metric (w j)) p := by
  have h := congrArg (fun A => A (fun _ => (0 : Spacetime))) (he 0).1
  simpa only [iteratedFDeriv_zero_apply] using! h

theorem maxwell : exterior (potential (z j)) p =
    pullMetric (old s₀ l j) (exterior (potential (w j))) p := by
  have h := congrArg (fun A => A (fun _ => (0 : Spacetime))) (he 0).2
  simpa only [iteratedFDeriv_zero_apply] using! h

theorem derivative (hg : Gauge.SmoothAt (metric (z j)) p)
    (hf : ContDiffAt ℝ ∞ (old s₀ l j) p)
    (hw : Gauge.SmoothAt (metric (w j)) (old s₀ l j p)) (i : Index) :
    pdM (metric (z j)) p i = pdM (pullMetric (old s₀ l j) (metric (w j))) p i := by
  have h := congrArg (fun A => A (fun _ => e i)) (he 1).1
  rw [pdM_direction ((Normalized.smooth_matrix hg).differentiableAt (by simp)),
    pdM_direction ((Normalized.pull_smooth hf
      (Normalized.smooth_matrix hw)).differentiableAt (by simp))]
  simpa only [iteratedFDeriv_one_apply] using! h

end Agreement


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
