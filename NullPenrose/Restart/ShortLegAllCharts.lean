module

public import NullPenrose.Restart.ShortLegElectrovacuum

/-!
# The round metric and the radiation field on the full overlap

The angular gradient transforms as a covector. The entire field in
(E1) is the exterior product of this corrected covector with the
transverse coordinate differential.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

open NullPenrose.Characteristic.Goursat
open Einstein
open Transverse (slab)
open Stereo.Global
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature (jacMat pullMetric)


namespace LongLeg

namespace AtlasChange

variable {R ν : ℝ} {G M : Direction → ℝ} {w : Bool → Slice → Value} {q : Slice}
    (h : p ∈ Stereo.Global.domain i j)
include h

theorem event : chart (pole j) (Φ i j p) = chart (pole i) p := by
  rw [transition]
  exact chart_coords (pole_sq j) (stereo_unit (pole_sq i) (p 2) (p 3)) h

theorem differential (v : Coord) :
    fderiv ℝ (chart (pole j)) (Φ i j p) (fderiv ℝ (Φ i j) p v) =
      fderiv ℝ (chart (pole i)) p v := by
  have he : chart (pole j) ∘ Φ i j =ᶠ[𝓝 p] chart (pole i) :=
    ((Stereo.Global.domain_open _ _).eventually_mem h).mono fun _ hq => event hq
  rw [← he.fderiv_eq (𝕜 := ℝ),fderiv_comp _
    ((chart_smooth _).differentiable (by simp) _)
    ((Stereo.Global.smooth h).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]

theorem pairing (v u : Coord) :
    RadialChart.pair (Stereo.background p) v u =
      RadialChart.pair (Stereo.background (Φ i j p))
        (jacMat (Φ i j) p *ᵥ v) (jacMat (Φ i j) p *ᵥ u) := by
  rw [pair_chart i,pair_chart j,Stereo.Global.jacobian h,Stereo.Global.jacobian h,
    differential h,differential h]

theorem round : Stereo.background p =
    Rechart.pull (jacMat (Φ i j) p) (Stereo.background (Φ i j p)) := by
  ext a b
  rw [← pair_single (Stereo.background p) a b, pairing h,
    ← pair_single (Rechart.pull _ _) a b]
  simp only [Rechart.pull,RadialChart.pair,← mulVec_mulVec]
  conv_rhs => rw [dotProduct_mulVec,vecMul_transpose]

theorem metric (s : ℝ) :
    metricTable 0 (s * σ (p 2) (p 3)^2) = Rechart.pull (jacMat (Φ i j) p)
      (metricTable 0 (s * σ (Φ i j p 2) (Φ i j p 3)^2)) := by
  rw [metric_split,metric_split,round h]
  have he := base_pull i j p
  unfold Rechart.pull at he ⊢
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,he]

def charge (G : Direction → ℝ) (i : Bool) (p : Coord) := G (chart (pole i) p).2.2

def potentialData (R : ℝ) (G : Direction → ℝ) (i : Bool) (p : Coord) : Coord :=
  fun k => (if k = 0 then - (charge G i p / p 0 ^ 2) else 0) + transverseField R G i p k

theorem gradient (hG : OnSphere G) (k : Index) :
    pd k (charge G i) p = ∑ a, jacMat (Φ i j) p a k * pd a (charge G j) (Φ i j p) := by
  have he : charge G i =ᶠ[𝓝 p] fun z => charge G j (Φ i j z) :=
    ((Stereo.Global.domain_open i j).eventually_mem h).mono fun _ hz => by
      simp only [charge,event hz]
  have h₁ := (hG i).differentiable (by simp) p
  have h₂ := (hG j).differentiable (by simp) (Φ i j p)
  change DifferentiableAt ℝ (charge G i) p at h₁
  change DifferentiableAt ℝ (charge G j) (Φ i j p) at h₂
  rw [Gauge.pd_identify h₁,NullPenrose.Curvature.pd_congr he,
    NullPenrose.Curvature.pd_comp h₂ ((Stereo.Global.smooth h).differentiableAt (by simp))]
  simp only [Gauge.pd_identify h₂,smul_eq_mul]

theorem transverse (hG : OnSphere G) (k : Index) :
    transverseField R G i p k =
      ∑ a, jacMat (Φ i j) p a k * transverseField R G j (Φ i j p) a := by
  have he := gradient h hG k
  unfold charge at he
  simp only [transverseField,he,Φ_zero,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem one (hG : OnSphere G) (k : Index) :
    potentialData R G i p k =
      ∑ a, jacMat (Φ i j) p a k * potentialData R G j (Φ i j p) a := by
  simp only [potentialData,transverse h hG,mul_add,Finset.sum_add_distrib,
    charge,event h,Φ_zero]
  congr 1
  simp [mul_ite,radial_axes.flip.jac_row]
  split <;> simp

def wedge (v : Coord) : Mat :=
  Matrix.of fun k l => (if k = 1 then v l else 0) - (if l = 1 then v k else 0)

omit h in
theorem wedge_form (hG : OnSphere G) (R : ℝ) (i : Bool) (p : Coord) :
    (radiation (charge G i p / p 0 ^ 2) (transverseField R G i p 2)
      (transverseField R G i p 3)).form = wedge (potentialData R G i p) := by
  have hc : transverseField R G i p 0 = 0 := by
    have hd := hG.angular.null_derivative i p 0 (Or.inl rfl)
    change (1 / p 0 - 1 / R) * pd 0 (hG.angular i) p / 2 = 0
    rw [hd,mul_zero,zero_div]
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [radiation,Companion.Data.Radiation.form,wedge,potentialData,hc]

omit h in
theorem wedge_pull (i j : Bool) (p v : Coord) :
    Rechart.pull (jacMat (Φ i j) p) (wedge v) =
      wedge (fun k => ∑ a, jacMat (Φ i j) p a k * v a) := by
  ext k l
  simp only [Rechart.pull_apply,wedge,Matrix.of_apply,mul_sub,mul_ite,mul_zero,
    Finset.sum_sub_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,radial_axes.jac_row]
  by_cases hk : k = 1 <;> by_cases hl : l = 1 <;> simp [hk,hl]

theorem radiation_pull (hG : OnSphere G) (R : ℝ) :
    (radiation (charge G i p / p 0 ^ 2) (transverseField R G i p 2)
      (transverseField R G i p 3)).form = Rechart.pull (jacMat (Φ i j) p)
        (radiation (charge G j (Φ i j p) / Φ i j p 0 ^ 2)
          (transverseField R G j (Φ i j p) 2) (transverseField R G j (Φ i j p) 3)).form := by
  rw [wedge_form hG,wedge_form hG,wedge_pull i j p]
  exact congrArg wedge (funext (one h hG))

end AtlasChange
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
