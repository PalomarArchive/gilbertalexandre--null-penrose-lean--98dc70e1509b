module

public import NullPenrose.Uniformization.BondiJointPressure

/-!
# Measured pressure and the terminal energy

The jointly converging pressure density is uniformly convergent on
the compact sky. Its integral is the boosted energy minus the mean
intercept. The angular Laplacian integrates to zero in the old labels.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

open NullPenrose.Potential.Schauder

namespace Affine

namespace Gauge

variable {F : ℝ → Sph → ℝ} {f : Sph → ℝ}

lemma continuous_of_joint
    (h : ∀ x, Tendsto (fun z : ℝ × Sph => F z.1 z.2) (atSky x) (𝓝 (f x))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hs := (h x).eventually (Metric.ball_mem_nhds (f x) (half_pos hε))
  obtain ⟨T,hT,U,hU,hb⟩ := mem_prod_iff.mp hs
  filter_upwards [hU] with y hy
  have ht : Tendsto (fun t => F t y) atTop (𝓝 (f y)) :=
    (h y).comp (tendsto_id.prodMk tendsto_const_nhds)
  have he : ∀ᶠ t in atTop, F t y ∈ Metric.closedBall (f x) (ε/2) := by
    filter_upwards [hT] with t ht
    exact Metric.ball_subset_closedBall (hb (show (t,y) ∈ T ×ˢ U from ⟨ht,hy⟩))
  exact lt_of_le_of_lt (Metric.mem_closedBall.mp (Metric.isClosed_closedBall.mem_of_tendsto ht he))
    (half_lt_self hε)

lemma uniform_of_joint
    (h : ∀ x, Tendsto (fun z : ℝ × Sph => F z.1 z.2) (atSky x) (𝓝 (f x))) :
    TendstoUniformly F f atTop := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  exact ((((continuous_of_joint h).tendsto x).comp tendsto_snd).prodMk_nhds (h x)).mono_right
    (nhds_le_uniformity _)

lemma integral_of_joint
    (h : ∀ x, Tendsto (fun z : ℝ × Sph => F z.1 z.2) (atSky x) (𝓝 (f x)))
    (hm : ∀ᶠ t in atTop, AEStronglyMeasurable (F t) skyMeasure) :
    Tendsto (fun t => ∫ y, F t y ∂skyMeasure) atTop (𝓝 (∫ y, f y ∂skyMeasure)) := by
  have hu := uniform_of_joint h
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ + 1) hm ?_
    ((integrable_of_cont (continuous_of_joint h)).norm.add (integrable_const _))
    (Eventually.of_forall hu.tendsto_at)
  filter_upwards [Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one] with t ht
  refine Eventually.of_forall fun y => ?_
  have hi := ht y
  rw [dist_eq_norm] at hi
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl hi.le)

end Gauge

lemma divergence_continuous {F : V3 → V3} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) :=
  trace_continuous.comp (continuous_id.prodMk (hF.continuous_fderiv one_ne_zero))

theorem mean_divergence {F : V3 → V3} (hF : ContDiff ℝ 1 F)
    (ht : ∀ x : V3, x ⬝ᵥ x = 1 → F x ⬝ᵥ x = 0) :
    Avg (fun x => divergence F (pt x)) 0 := by
  have hi : Integrable (fun x => divergence F (pt x)) skyMeasure :=
    integrable_of_cont ((divergence_continuous hF).comp continuous_pt)
  refine ⟨hi,?_⟩
  rw [show skyMeasure = Measure.map skyPt skyProb from rfl,
    integral_map continuous_skyPt.measurable.aemeasurable hi.aestronglyMeasurable]
  simp only [pt_skyPt, divergence_frame]
  exact integral_divS_skyProb hF ht

theorem mean_laplacian {U : V3 → ℝ} (hU : ContDiff ℝ 2 U) :
    Avg (laplacian U) 0 :=
  mean_divergence (contDiff_tgrad hU) (fun x hx => tgrad_tan U x hx)

variable (O : Observer) (S : Expansion)
def weight (x : Sph) := (factor O x ^ 2)⁻¹

lemma weight_continuous : Continuous (weight O) :=
  ((factor_cont O).pow 2).inv₀ (fun x => (sq_pos_of_pos (factor_positive O x)).ne')

lemma weight_pos (x : Sph) : 0 < weight O x := inv_pos.mpr (sq_pos_of_pos (factor_positive O x))

theorem weighted_change {f : Sph → ℝ} (hf : Integrable f skyMeasure) :
    Avg (fun x => weight O x * f (sky O x)) (∫ y, f y ∂skyMeasure) := by
  have he : Measurable (fun x => ENNReal.ofReal ((factor O x ^ 2)⁻¹)) :=
    ((factor_cont O).measurable.pow_const (2:ℕ)).inv.ennreal_ofReal
  have hμ := sky_measure O
  constructor
  · rw [← hμ.integrable_comp_emb (sky O).measurableEmbedding,
      integrable_withDensity_iff_integrable_smul' he
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),
      smul_eq_mul, weight] using hf
  rw [← hμ.integral_comp (sky O).measurableEmbedding f,
    integral_withDensity_eq_integral_toReal_smul he
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)), smul_eq_mul, weight]

theorem mean_weight : Avg (weight O) 1 := by
  simpa using weighted_change O (integrable_const (1:ℝ))

def observed := (action O (momentum S.m)).1

lemma measured_mass : Avg (fun x => weight O x * S.boostedMass O (sky O x)) (observed O S) := by
  obtain ⟨hi,he⟩ := S.momentum_covariant O
  rw [observed, ← he, components hi]
  exact weighted_change O hi

namespace Gauge
variable (D : Gauge)

def meanIntercept := ∫ x, weight O x * D.intercept (pt x) ∂skyMeasure

lemma intercept_integrable :
    Integrable (fun x => weight O x * D.intercept (pt x)) skyMeasure :=
  integrable_of_cont ((weight_continuous O).mul (D.intercept_smooth.continuous.comp continuous_pt))

theorem terminal_mean :
    Avg (fun x => weight O x * Bundle.terminal O S D.rays x)
      (2 * observed O S - D.meanIntercept O) := by
  have hi : Avg (fun x => weight O x * D.intercept (pt x)) (D.meanIntercept O) :=
    Avg.of_int (D.intercept_integrable O)
  have h := (((measured_mass O S).left_mul 2).add (mean_laplacian D.intercept_smooth)).sub hi
  refine h.congr (fun x => ?_) (by ring)
  rw [Bundle.terminal, ← D.intercept_eq, weight]
  field_simp [(factor_positive O _).ne']

def measured (s : ℝ) (x : Sph) := weight O x * Bundle.mass O S D.rays s x

lemma measured_joint {S : Expansion} (h : UniformExpansion S) (x : Sph) :
    Tendsto (fun z : ℝ × Sph => D.measured O S z.1 z.2) (atSky x)
      (𝓝 (weight O x * Bundle.terminal O S D.rays x)) :=
  (((weight_continuous O).tendsto x).comp tendsto_snd).mul (D.pressure_joint O h x)

theorem measured_uniform {S : Expansion} (h : UniformExpansion S) :
    TendstoUniformly (D.measured O S) (fun x => weight O x * Bundle.terminal O S D.rays x)
      atTop := uniform_of_joint (D.measured_joint O h)

def charge (s : ℝ) := ∫ x, D.measured O S s x ∂skyMeasure

theorem charge_limit {S : Expansion} (h : UniformExpansion S)
    (hm : ∀ᶠ s in atTop, AEStronglyMeasurable (D.measured O S s) skyMeasure) :
    Tendsto (D.charge O S) atTop (𝓝 (2 * observed O S - D.meanIntercept O)) := by
  rw [← (D.terminal_mean O S).eq]
  exact integral_of_joint (D.measured_joint O h) hm

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
