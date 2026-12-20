module

public import NullPenrose.Restart.GaugeNaturalSystem
public import NullPenrose.Restart.CornerGaugeRecovery
public import NullPenrose.Restart.PulseLorentzian

/-!
# Einstein–Maxwell fields and Lorentzian coframes under coordinate change
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart (Index Mat)
open Matrix Set Filter Topology Function
open NullPenrose.Curvature (jacMat pullMetric)
open NullPenrose.Characteristic.Goursat.Chart
open scoped ContDiff

namespace Rechart

variable {g g' F F' : Coord → Mat} {p : Coord} {Φ a a' : Coord → Coord} {ν : ℝ}

lemma closed_of_potential (ha : ContDiffAt ℝ 2 a p) : ClosedAt (exterior a) p := by
  have he (i j k : Index) : GaugeData.ddA a p i j k = GaugeData.ddA a p j i k :=
    GaugeData.Directional.commute (contDiffAt_pi.mp ha k) i j
  intro i j k
  rw [GaugeData.exterior_pd ha, GaugeData.exterior_pd ha, GaugeData.exterior_pd ha,
    he i j k, he i k j, he j k i]
  ring

lemma det_ne_of_right_inverse {A B : Mat} (he : A * B = 1) : A.det ≠ 0 := by
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact left_ne_zero_of_mul_eq_one hd

namespace Change

variable (h : Change Φ g g' p)
include h

lemma jacobian_ne : (jacMat Φ p).det ≠ 0 := det_ne_of_right_inverse h.reverse

theorem lorentzian (hL : Lorentzian (g' (Φ p))) : Lorentzian (g p) := by
  obtain ⟨U,hu,he⟩ := hL
  refine ⟨U * jacMat Φ p, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact mul_ne_zero hu h.jacobian_ne
  rw [h.here, pull, ← he, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

lemma ricci_chart :
    RadialChart.ricci g p = pull (jacMat Φ p) (RadialChart.ricci g' (Φ p)) := by
  have hid {G : Coord → Mat} {q : Coord} (hG : Gauge.Regular G q) :
      RadialChart.ricci G q = Gauge.Ric G q :=
    Matrix.ext (Gauge.ricci_identify hG)
  rw [hid h.source, hid h.target, h.ric]

lemma einstein (hf : F p = pull (jacMat Φ p) (F' (Φ p)))
    (he : RadialChart.einstein g' ν (Φ p) = RadialChart.stress (g' (Φ p)) (F' (Φ p))) :
    RadialChart.einstein g ν p = RadialChart.stress (g p) (F p) := by
  have ht := (GaugeWave.einstein_iff h.target).mp he
  rw [Gauge.stress_energy h.target] at ht
  rw [GaugeWave.einstein_iff h.source, h.ricci_chart, ht, Gauge.stress_energy h.source,
    h.energy hf, h.here]
  simp only [pull, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma form_germ (ha : ContDiffAt ℝ ∞ a p) (ha' : ContDiffAt ℝ ∞ a' (Φ p))
    (he : a =ᶠ[𝓝 p] pullOne Φ a') :
    exterior a =ᶠ[𝓝 p] pullMetric Φ (exterior a') := by
  filter_upwards [h.nearby, components ha, h.smooth.continuousAt.eventually (components ha'),
    eventually_eventually_nhds.mpr he] with z hz h₁ h₂ h₃
  exact hz.form h₁ h₂ h₃

/-- The full electrovacuum equations in a new coordinate chart. Only
the pullback of the metric and the potential is required on a neighborhood.
The target equations themselves are pointwise. -/
theorem physical (ha : ContDiffAt ℝ ∞ a p) (ha' : ContDiffAt ℝ ∞ a' (Φ p))
    (he : a =ᶠ[𝓝 p] pullOne Φ a')
    (hr : EinsteinMaxwellAt g' (exterior a') ν (Φ p)) :
    EinsteinMaxwellAt g (exterior a) ν p := by
  have hf := h.form_germ ha ha' he
  refine ⟨?_, h.source.symm.self_of_nhds, ?_, closed_of_potential (ha.of_le (by simp)),
    ?_, h.einstein (F' := exterior a') hf.self_of_nhds hr.einstein⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact det_ne_of_right_inverse h.source.inv.self_of_nhds
  · rw [exterior_eq, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  funext i
  rw [h.current (local_form ha') hf i, hr.electric]
  simp

end Change

end Rechart
end NullPenrose.ShearedFit.RN.Pulse.Development
