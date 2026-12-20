module

public import NullPenrose.Restart.ShortLegCorner
public import NullPenrose.Restart.CompanionChart

/-!
# Geometric traces of the short leg

The screen density and mixed derivative data determine the full
covariance of the characteristic gauge prescription. The transverse
expansion is the quotient of two equally weighted area densities.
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

open NullPenrose.Curvature (jacMat pullMetric)

namespace Companion

variable {C : Bool → Seed} {ν : ℝ}

theorem weighted_pull {a : Bool → Scalar} (ha : Weight a)
    (h : p ∈ Stereo.domain i j) :
    metricTable 0 (a i p) = Rechart.pull (jacMat (Φ i j) p)
      (metricTable 0 (a j (Φ i j p))) := by
  let r := a j (Φ i j p) / σ (Φ i j p 2) (Φ i j p 3)^2
  have hr : r * σ (Φ i j p 2) (Φ i j p 3)^2 = a j (Φ i j p) :=
    div_mul_cancel₀ _ (pow_ne_zero _ (scale_pos _ _).ne')
  have hi : r * σ (p 2) (p 3)^2 = a i p := by
    rw [← factor_mul i j p,mul_left_comm,ha h,hr]
  have he := LongLeg.metric_pull h r
  rwa [hi,hr] at he

theorem covector_pack {a b : Bool → Scalar} (ha : Covector a b)
    (h : p ∈ Stereo.domain i j) (r : Index) :
    ![0,0,a i p,b i p] r =
      ∑ k, jacMat (Φ i j) p k r * ![0,0,a j (Φ i j p),b j (Φ i j p)] k := by
  have hx := LongLeg.radial_axes
  fin_cases r
  · simp [hx.flip.jac_col h]
  · simp [hx.jac_col h]
  · simpa [Fin.sum_univ_four] using (ha h).1
  · simpa [Fin.sum_univ_four] using (ha h).2

theorem short_potential_change (hp : ScalarLaw (fun i => (C i).P))
    (he : ScalarLaw (fun i => (C i).electric))
    (ha : Covector (fun i => (C i).A) (fun i => (C i).B))
    (h : p ∈ Stereo.domain i j) :
    (C i).potential p = Rechart.pullOne (Φ i j) (C j).potential p := by
  have hx := LongLeg.radial_axes
  ext r
  fin_cases r
  · change (C i).potential p 0 = Rechart.pullOne (Φ i j) (C j).potential p 0
    rw [hx.flip.pull_one h]
    simp only [Seed.potential,hp h,Φ_one,Matrix.cons_val_zero]
  · change (C i).potential p 1 = Rechart.pullOne (Φ i j) (C j).potential p 1
    rw [hx.pull_one h]
    simp [Seed.potential,hp h,he h]
  · rw [Rechart.pullOne_apply]
    simpa [Seed.potential,Fin.sum_univ_four,hx.flip.jac_row,hx.jac_row] using (ha h).1
  · rw [Rechart.pullOne_apply]
    simpa [Seed.potential,Fin.sum_univ_four,hx.flip.jac_row,hx.jac_row] using (ha h).2

set_option maxHeartbeats 720000 in
theorem short_traces (O : Set ℝ) (hp : ScalarLaw (fun i => (C i).P))
    (he : ScalarLaw (fun i => (C i).electric))
    (ha : Covector (fun i => (C i).A) (fun i => (C i).B))
    (hm : Covector (fun i => (C i).x) (fun i => (C i).y))
    (hs : Weight (fun i => (C i).area))
    (hn : Weight (fun i => (C i).normal ν)) :
    Traces 0 1 O (fun i => (C i).metric ν) (fun i => (C i).potential) := by
  intro i j p h hv _
  have hv' : Φ i j p 0 = 0 := hv
  refine ⟨?_,short_potential_change hp he ha h,?_,?_,?_⟩
  · change (C i).metric ν p =
      Rechart.pull (jacMat (Φ i j) p) ((C j).metric ν (Φ i j p))
    rw [(C i).values ν hv,(C j).values ν hv']
    exact weighted_pull (a := fun k => (C k).area) hs h
  · have hn' : (C i).normal ν p = factor i j p * (C j).normal ν (Φ i j p) := hn h
    have hs' : (C i).area p = factor i j p * (C j).area (Φ i j p) := hs h
    rw [(C i).short_normal ν hv,(C j).short_normal ν hv',hn',hs']
    exact mul_div_mul_left _ _ (factor_pos _ _ _).ne'
  · intro r _
    simp only [(C i).short_shift ν hv,(C j).short_shift ν hv']
    exact covector_pack (a := fun k => (C k).x) (b := fun k => (C k).y) hm h r
  · rw [(C i).short_electric hv,(C j).short_electric hv']
    exact he h

end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
