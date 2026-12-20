module

public import NullPenrose.Restart.CornerActualCongrFamily
public import NullPenrose.Restart.GaugeRegularity

/-!
# Metric compatibility and the first variation of null energy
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

variable {g : Spacetime → Mat} {p : Spacetime}

def connection (g : Spacetime → Mat) (p v : Spacetime) : Mat :=
  ∑ a, v a • connMat (chrArr g (Gauge.inv g) p) a

def transport (g : Spacetime → Mat) (p v w : Spacetime) : Spacetime :=
  connection g p v *ᵥ w

theorem transport_apply (g : Spacetime → Mat) (p v w : Spacetime) (k : Index) :
    transport g p v w k = ∑ i, v i * ∑ j, Gauge.Γ g k i j p * w j := by
  simp only [transport,connection,Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  rfl

theorem transport_eq (h : Gauge.Regular g p) (v w : Spacetime) :
    transport g p v w = fun k => pair (RadialChart.christoffel g p k) v w := by
  funext k
  simp only [transport_apply,RadialChart.pair,Matrix.mulVec,dotProduct,Gauge.gamma_eq h]

theorem transport_symm (h : Gauge.Regular g p) (v w : Spacetime) :
    transport g p v w = transport g p w v := by
  funext k
  rw [transport_apply,transport_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : Gauge.Γ g k j i p = Gauge.Γ g k i j p := h.chrArr_symm k j i
  rw [he]
  ring

def changeMetric (g : Spacetime → Mat) (p v : Spacetime) : Mat :=
  ∑ a, v a • dMat g a p

theorem changeMetric_apply (g : Spacetime → Mat) (p v : Spacetime) (i j : Index) :
    changeMetric g p v i j = fderiv ℝ (fun x => g x i j) p v := by
  have he := congrArg (fderiv ℝ (fun x => g x i j) p)
    ((Pi.basisFun ℝ Index).sum_repr v)
  simp only [map_sum,Pi.basisFun_repr,map_smul,Pi.basisFun_apply] at he
  simp only [changeMetric,Matrix.sum_apply,Matrix.smul_apply,dMat,Matrix.of_apply,pd]
  exact he

theorem changeMetric_compat (h : Gauge.Regular g p) (v : Spacetime) :
    changeMetric g p v = (connection g p v)ᵀ * g p + g p * connection g p v := by
  simp only [changeMetric,connection,h.compat,smul_add,Finset.sum_add_distrib,
    Matrix.transpose_sum,Matrix.transpose_smul,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul]

theorem pair_compat (h : Gauge.Regular g p) (v w z : Spacetime) :
    pair (changeMetric g p v) w z =
      pair (g p) (transport g p v w) z + pair (g p) w (transport g p v z) := by
  rw [changeMetric_compat h,RadialChart.pair,Matrix.add_mulVec,dotProduct_add,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,
    ← Matrix.mulVec_mulVec]
  rfl

theorem pair_swap (h : Gauge.Regular g p) (v w : Spacetime) :
    pair (g p) v w = pair (g p) w v := by
  rw [RadialChart.pair,RadialChart.pair,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose,h.metricNear.symm_at,dotProduct_comm]

variable {t : ℝ} {γ W Z : ℝ → Spacetime} {v w z : Spacetime}

theorem dot_deriv (hW : HasDerivAt W w t) (hZ : HasDerivAt Z z t) :
    HasDerivAt (fun s => W s ⬝ᵥ Z s) (w ⬝ᵥ Z t + W t ⬝ᵥ z) t := by
  simp only [dotProduct,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ =>
    (hasDerivAt_pi.mp hW i).fun_mul (hasDerivAt_pi.mp hZ i)

theorem mul_deriv (h : Gauge.Regular g (γ t)) (hγ : HasDerivAt γ v t)
    (hW : HasDerivAt W w t) :
    HasDerivAt (fun s => g (γ s) *ᵥ W s)
      (changeMetric g (γ t) v *ᵥ W t + g (γ t) *ᵥ w) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [Pi.add_apply,mulVec,dotProduct,← Finset.sum_add_distrib,changeMetric_apply]
  exact HasDerivAt.fun_sum fun j _ =>
    ((h.metricNear.diff i j).hasFDerivAt.comp_hasDerivAt t hγ).fun_mul (hasDerivAt_pi.mp hW j)

theorem pair_deriv (h : Gauge.Regular g (γ t)) (hγ : HasDerivAt γ v t)
    (hW : HasDerivAt W w t) (hZ : HasDerivAt Z z t) :
    HasDerivAt (fun s => pair (g (γ s)) (W s) (Z s))
      (pair (g (γ t)) (w + transport g (γ t) v (W t)) (Z t) +
       pair (g (γ t)) (W t) (z + transport g (γ t) v (Z t))) t := by
  apply (dot_deriv hW (mul_deriv h hγ hZ)).congr_deriv
  rw [dotProduct_add,← RadialChart.pair,← RadialChart.pair,← RadialChart.pair,pair_compat h]
  simp only [RadialChart.pair,Matrix.mulVec_add,add_dotProduct,dotProduct_add]
  ring

theorem energy_deriv (h : Gauge.Regular g (γ t)) (hγ : HasDerivAt γ v t)
    (hW : HasDerivAt W w t) :
    HasDerivAt (fun s => pair (g (γ s)) (W s) (W s))
      (2 * pair (g (γ t)) (W t) (w + transport g (γ t) v (W t))) t := by
  have he := pair_deriv h hγ hW hW
  rwa [pair_swap h _ (W t),← two_mul] at he

theorem geodesic_pair_deriv (h : Gauge.Regular g (γ t)) (hγ : HasDerivAt γ (W t) t)
    (hW : HasDerivAt W (-transport g (γ t) (W t) (W t)) t)
    (hZ : HasDerivAt Z z t) :
    HasDerivAt (fun s => pair (g (γ s)) (W s) (Z s))
      (pair (g (γ t)) (W t) (z + transport g (γ t) (Z t) (W t))) t := by
  have he := pair_deriv h hγ hW hZ
  rw [neg_add_cancel,transport_symm h (W t) (Z t)] at he
  simpa only [RadialChart.pair,zero_dotProduct,zero_add] using he

end

end NullPenrose.Characteristic.Goursat.Chart.TransverseFamily
