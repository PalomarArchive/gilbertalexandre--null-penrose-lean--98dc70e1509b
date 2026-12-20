module

public import NullPenrose.Restart.CornerActualCongrUnique
public import NullPenrose.Restart.GaugeNaturalDerivative

/-!
# The affine geodesic equation in overlapping coordinates
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Chart.TransverseFamily

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat pair)
open Matrix
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature

variable {g g' : Spacetime → Mat} {Φ : Spacetime → Spacetime} {p : Spacetime}

theorem differential (hΦ : DifferentiableAt ℝ Φ p) (v : Spacetime) :
    jacMat Φ p *ᵥ v = fderiv ℝ Φ p v := by
  have he : v = ∑ a : Slot, v a • (Pi.single a 1 : Spacetime) := by
    ext b
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [he,map_sum]
  ext a
  simp only [mulVec,dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by
    rw [jacMat_apply_eq hΦ,mul_comm]

theorem pair_pull (hΦ : DifferentiableAt ℝ Φ p) (hg : g p = Rechart.pull (jacMat Φ p)
    (g' (Φ p))) (v w : Spacetime) :
    pair (g' (Φ p)) (fderiv ℝ Φ p v) (fderiv ℝ Φ p w) = pair (g p) v w := by
  rw [← differential hΦ,← differential hΦ,hg,Rechart.pull,RadialChart.pair,RadialChart.pair,
    ← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec v,vecMul_transpose]

theorem combine (g : Spacetime → Mat) (Φ : Spacetime → Spacetime) (p v : Spacetime) :
    ∑ a, v a • pullConnHat Φ g (Gauge.inv g) a p =
      connection g (Φ p) (jacMat Φ p *ᵥ v) := by
  simp only [pullConnHat,connection,Finset.smul_sum,smul_smul,mulVec,dotProduct,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]

theorem change_connection (h : Rechart.Change Φ g g' p) (v : Spacetime) :
    changeMetric (jacMat Φ) p v =
      jacMat Φ p * connection g p v -
      connection g' (Φ p) (jacMat Φ p *ᵥ v) * jacMat Φ p := by
  rw [← combine]
  simp only [changeMetric,h.second,smul_sub,Finset.sum_sub_distrib,connection,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,Gauge.connection]

theorem transform_acceleration (h : Rechart.Change Φ g g' p) (v : Spacetime) :
    changeMetric (jacMat Φ) p v *ᵥ v +
      jacMat Φ p *ᵥ (-transport g p v v) =
      -transport g' (Φ p) (jacMat Φ p *ᵥ v) (jacMat Φ p *ᵥ v) := by
  rw [change_connection h,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,mulVec_neg]
  unfold transport
  abel

variable {γ W : ℝ → Spacetime} {s : ℝ}

theorem transform_velocity (h : Rechart.Change Φ g g' (γ s))
    (ht : HasDerivAt γ (W s) s)
    (ha : HasDerivAt W (-transport g (γ s) (W s) (W s)) s) :
    HasDerivAt (fun t => jacMat Φ (γ t) *ᵥ W t)
      (-transport g' (Φ (γ s)) (jacMat Φ (γ s) *ᵥ W s) (jacMat Φ (γ s) *ᵥ W s)) s := by
  rw [← transform_acceleration h]
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [Pi.add_apply,mulVec,dotProduct,← Finset.sum_add_distrib,changeMetric_apply]
  exact HasDerivAt.fun_sum fun j _ =>
    ((h.jac_diff i j).hasFDerivAt.comp_hasDerivAt s ht).fun_mul (hasDerivAt_pi.mp ha j)

def lift (Φ : Spacetime → Spacetime) (q : Spacetime × Spacetime) :
    Spacetime × Spacetime := (Φ q.1,fderiv ℝ Φ q.1 q.2)

theorem lift_regular {v : Spacetime} (h : ContDiffAt ℝ 3 Φ p) :
    ContDiffAt ℝ 1 (lift Φ) (p,v) := by
  have hf : ContDiffAt ℝ 1 Φ p := h.of_le (by norm_num)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ Φ) p := h.fderiv_right (by norm_num)
  exact (hf.comp (p,v) contDiffAt_fst).prodMk
    ((hd.comp (p,v) contDiffAt_fst).clm_apply contDiffAt_snd)

theorem lift_deriv (h : Rechart.Change Φ g g' (γ s))
    (ht : HasDerivAt γ (W s) s)
    (ha : HasDerivAt W (-(fun k => pair (RadialChart.christoffel g (γ s) k) (W s) (W s))) s) :
    HasDerivAt (fun t => lift Φ (γ t,W t)) (rawSpray g' (lift Φ (γ s,W s))) s := by
  have hf := h.smooth.differentiableAt (by norm_num)
  rw [← transport_eq h.source] at ha
  have hv := transform_velocity h ht ha
  rw [transport_eq h.target,differential hf] at hv
  have hV : HasDerivAt (fun t => fderiv ℝ Φ (γ t) (W t))
      (-(fun k => pair (RadialChart.christoffel g' (Φ (γ s)) k)
        (fderiv ℝ Φ (γ s) (W s)) (fderiv ℝ Φ (γ s) (W s)))) s := by
    refine hv.congr_of_eventuallyEq ?_
    filter_upwards [ht.continuousAt.eventually (h.smooth.eventually (by simp))] with u hu
    exact (differential (hu.differentiableAt (by norm_num)) _).symm
  exact (hf.hasFDerivAt.comp_hasDerivAt _ ht).prodMk hV

end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
