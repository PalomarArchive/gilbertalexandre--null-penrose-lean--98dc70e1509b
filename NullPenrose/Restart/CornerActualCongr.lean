module

public import NullPenrose.Restart.CornerActualCongrSources
public import NullPenrose.Restart.GaugeNaturalRegularity

/-!
# Invariance of the Einstein–Maxwell system under equality of jets
-/

@[expose] public section

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Einstein

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix
open scoped Matrix.Norms.Operator

variable {B : GaugeData} {ν : ℝ} {u w : Slice → Value} {p : Slice}

namespace Actual

lemma component_second (hu : ContDiffAt ℝ ∞ u p) (c : Value →L[ℝ] ℝ) (i j : Index) :
    RadialChart.pd i (RadialChart.pd j (c ∘ u ∘ fromChart)) (toChart p) =
      c (second u p i j) := by
  have h := chart_smooth_at hu
  have ht := coord_second h i j
  rw [show (u ∘ fromChart) ∘ toChart = u by funext q; simp [from_to]] at ht
  rw [Gauge.second_pd ((c.contDiff.contDiffAt.comp _ h).of_le (by simp)),ht,apply_pd_pd c h]

lemma metric_second (hu : ContDiffAt ℝ ∞ u p) (i j : Index) :
    pdM (fun z => pdM (metric u) z j) (toChart p) i = metricL (second u p i j) := by
  ext k l
  exact component_second hu (entry k l) i j

lemma exterior_deriv (hu : ContDiffAt ℝ ∞ u p) (i j k : Index) :
    pdM (exterior (potential u)) (toChart p) i j k =
      oneForm k (second u p i j) - oneForm j (second u p i k) := by
  have ha := potential_smooth_at hu
  have hc (r : Index) : ContDiffAt ℝ 2 (fun z => potential u z r) (toChart p) :=
    (contDiffAt_pi.mp ha r).of_le (by simp)
  exact ((GaugeData.Directional.second (hc k) i j).sub
    (GaugeData.Directional.second (hc j) i k)).pd_eq.trans (congrArg₂ (·-·)
       (component_second hu (oneForm k) i j) (component_second hu (oneForm j) i k))

lemma closed_change {F G : Coord → Mat} {x : Coord} (h : pdM F x = pdM G x)
    (hc : ClosedAt G x) : ClosedAt F x := by
  intro i j k
  change pdM F x i j k + pdM F x j k i + pdM F x k i j = 0
  rw [h]
  exact hc i j k

/-- In this chart the fields depend on the two-jet. Smoothness and the
symmetries in a neighbourhood are recovered from the metric and potential
representation of the new chart field. -/
theorem congr_second (hu : Actual B ν u p)
    (hw : ContDiffAt ℝ ∞ w p) (hu' : ContDiffAt ℝ ∞ u p)
    (h₀ : w p = u p) (h₁ : first w p = first u p) (h₂ : second w p = second u p) :
    Actual B ν w p := by
  have hm : metric w (toChart p) = metric u (toChart p) := by
    rw [metric,metric,from_to,h₀]
  have ha : potential w (toChart p) = potential u (toChart p) := by
    rw [potential,potential,from_to,h₀]
  have hdg : pdM (metric w) (toChart p) = pdM (metric u) (toChart p) := by
    rw [metric_first_at hw,metric_first_at hu',h₁]
  have hda : pdA (potential w) (toChart p) = pdA (potential u) (toChart p) := by
    rw [potential_first_at hw,potential_first_at hu',h₁]
  have hj : metricJet (metric w) (toChart p) = metricJet (metric u) (toChart p) := by
    simp only [metricJet,hm,hdg,metric_second hw,metric_second hu',h₂]
  have hF : exterior (potential w) (toChart p) = exterior (potential u) (toChart p) := by
    rw [exterior_eq,exterior_eq,hda]
  have hdf : pdM (exterior (potential w)) (toChart p) =
      pdM (exterior (potential u)) (toChart p) := by
    funext i
    ext j k
    rw [exterior_deriv hw,exterior_deriv hu',h₂]
  have hs : IsUnit (metric w (toChart p)) := by rw [hm]; exact hu.nonsingular
  have hC : B.C (metric w) (toChart p) = 0 := by
    rw [GaugeData.C,hm,hdg]
    exact hu.wave
  have hL : B.Υ (metric w) (potential w) (toChart p) = 0 := by
    rw [GaugeData.Υ,hm,ha,hda]
    exact hu.lorenz
  have ht : GaugeWave.tensor (metric w) p = GaugeWave.tensor (metric u) p := by
    exact (symbol_eq w p).trans ((congrArg (fun y => symbol (p,y)) h₀).trans
      (symbol_eq u p).symm)
  have hS := (values_smooth B).contDiffAt.comp (toChart p)
    (Rechart.local_jet (metric_smooth_at hw) hs (potential_smooth_at hw))
  have hH : Gauge.SmoothAt (exterior (potential w)) (toChart p) := fun i j =>
    (Rechart.local_pd (contDiffAt_pi.mp (potential_smooth_at hw) j) i).sub
      (Rechart.local_pd (contDiffAt_pi.mp (potential_smooth_at hw) i) j)
  have hc := closed_change hdf hu.closed
  refine ⟨⟨metric_smooth_at hw,hH,hS.fst,hS.snd,hs,
      Eventually.of_forall (fun _ => metric_symm _),Eventually.of_forall (exterior_skew _),
      hc,(system_iff_at B ν hw hs).mpr ?_,fun hx => ⟨?_,hC,hL⟩⟩,
    ?_,?_,hC,hL,⟨hs,metric_symm _,exterior_skew _ _,hc,?_,?_⟩⟩
  · rw [Formula.op,h₀,h₁,h₂]
    exact (system_iff_at B ν hu' hu.nonsingular).mp hu.reduced
  · rw [ht]
    exact (hu.axes hx).1
  · rw [hm]
    exact hu.signature
  · rw [ht]
    exact hu.temporal
  · rw [jet_current,hj,hF,hdf,← jet_current]
    exact hu.physical.electric
  have hr : RadialChart.ricci (metric w) (toChart p) =
      RadialChart.ricci (metric u) (toChart p) := by
    rw [GaugeData.ricci_jet (fun i j => (metric_smooth_at hw i j).of_le (by simp)) hs,
      GaugeData.ricci_jet (fun i j => (hu.metric i j).of_le (by simp)) hu.nonsingular,hj]
  simp only [RadialChart.einstein,RadialChart.scalar,hr,hm,hF]
  exact hu.physical.einstein

theorem congr (hu : Actual B ν u p) (hw : ContDiffAt ℝ ∞ w p) (hu' : ContDiffAt ℝ ∞ u p)
    (he : ∀ n, iteratedFDeriv ℝ n w p = iteratedFDeriv ℝ n u p) :
    Actual B ν w p := by
  apply congr_second hu hw hu'
  · rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (m := fun _ => 0) (f := w) (x := p),
      he,iteratedFDeriv_zero_apply]
  · funext i
    have ht := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := w) (x := p) (fun _ => axis i)
    rw [he,iteratedFDeriv_one_apply] at ht
    exact ht.symm
  funext i j
  rw [← Wave.slice_second hw,← Wave.slice_second hu']
  have ht := iteratedFDeriv_two_apply (𝕜 := ℝ) w p ![axis i,axis j]
  rw [he,iteratedFDeriv_two_apply] at ht
  exact ht.symm

end Actual

end NullPenrose.Characteristic.Goursat.Chart.Einstein
