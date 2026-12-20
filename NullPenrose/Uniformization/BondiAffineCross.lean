module

public import NullPenrose.Uniformization.BondiAffineNormal

/-!
# The complete affine energy on one cut

Integrate the local cross-focusing equation in the generator labels
before the boost. In those coordinates the volume change of the
screen enters the curvature and matter terms, and the divergence
is that of the raised connection for the unit-area metric. The
renormalized terminal pressure determines the resulting charge.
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

namespace Affine

open NullPenrose.ShearedFit.Horizon.Gaussian
open Balance

namespace Gauge
variable (D : Gauge) (O : Observer) (S : Expansion) (T : Radiation)

def pressureDensity (s : ℝ) (x : Sph) :=
  D.tilted O s (pt x) ^ 2 * Bundle.pressure O S D.rays s (pt x)

def rate (s : ℝ) (x : Sph) :=
  weight O x - D.tilted O s (pt x) ^ 2 * Gauss.K (D.screen O S s) x +
    divergence (D.vector O S s) (pt x) + D.cost O S T s x

def energyDensity (x : Sph) :=
  weight O x * D.intercept (pt x) + D.pressureDensity O S 0 x +
    accumulated (D.cost O S T) x

lemma measured_eq (s : ℝ) (x : Sph) :
    D.measured O S s x = D.pressureDensity O S s x + weight O x * s := by
  simp only [measured,Bundle.mass,pressureDensity,tilted,level,weight,factor,
    div_eq_mul_inv, mul_pow,inv_pow, R]
  ring

/-- The cross equation uses the Gauss curvature of an orthonormal
chart. The integral, its convergence and its value are conclusions. -/
structure Cross : Prop where
  metric : ∀ s, 0 ≤ s → D.Normalized O S s
  matter : ∀ s, 0 ≤ s → D.Dominant O S T s
  screen : ∀ s, 0 < s → ContDiff ℝ 4 (D.screen O S s)
  vector : ∀ s, 0 < s → ContDiff ℝ 1 (D.vector O S s)
  continuous : Balance.Regular (D.pressureDensity O S)
  source : Balance.Regular (D.cost O S T)
  variation : Balance.Regular (D.rate O S T)
  equation : ∀ s, 0 < s → ∀ x : Sph, ∃ u v,
    Surface.Pair (D.screen O S s) (pt x) u v ∧
    HasDerivAt (fun t => D.pressureDensity O S t x)
      (-(D.tilted O s (pt x) ^ 2) * Surface.gauss (D.screen O S s) (pt x) u v +
        divergence (D.vector O S s) (pt x) + D.cost O S T s x) s

namespace Cross

variable {D O S T} (h : D.Cross O S T)
include h

lemma measured_regular : Balance.Regular (D.measured O S) := by
  refine ContinuousOn.congr (ContinuousOn.add h.continuous
    ((((weight_continuous O).comp continuous_snd).mul continuous_fst).continuousOn))
    (fun z _ => D.measured_eq O S z.1 z.2)

lemma derivative : Accumulates (D.measured O S) (D.rate O S T) := by
  intro s hs x
  obtain ⟨u,v,hp,hd⟩ := h.equation s hs x
  have he := (hd.add ((hasDerivAt_id' s).const_mul (weight O x)))
  simp only [D.measured_eq O S,rate]
  rw [Gauss.K_brioschi (D.screen_positive O S hs.le (h.metric s hs.le) (h.screen s hs)) hp]
  convert he using 1
  ring

lemma tangential {s : ℝ} (hs : 0 ≤ s) {y : V3} (hy : y ⬝ᵥ y = 1) :
    D.vector O S s y ⬝ᵥ y = 0 := by
  obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hy
  simpa only [pt_skyPt] using D.vector_tan O S (h.metric _ hs) (skyPt (θ,φ))

theorem average {s : ℝ} (hs : 0 < s) :
    Avg (D.rate O S T s) (mean (D.cost O S T) s) := by
  have hr := h.metric s hs.le
  have hk := Gauss.density_mean (D.screen_positive O S hs.le hr (h.screen s hs))
  have hb := mean_divergence (h.vector s hs) (fun _ hy => h.tangential hs.le hy)
  have hc := Avg.of_int (h.source.integrable hs.le)
  refine ((((mean_weight O).sub hk).add hb).add hc).congr (fun x => ?_) ?_
  · rw [D.density_sq O S hr]
    rfl
  simp [mean]

theorem integrated (hs : UniformExpansion S) :
    (∀ᵐ x ∂skyMeasure, IntegrableOn (fun s => D.cost O S T s x) (Ioi 0)) ∧
      Avg (accumulated (D.cost O S T))
        (2 * observed O S - D.meanIntercept O - mean (D.measured O S) 0) := by
  refine Balance.complete h.measured_regular h.variation h.source h.derivative
    (fun _ ht => (h.average ht).eq)
    (fun s ht => D.cost_nonneg O S T ht.le (h.metric s ht.le) (h.matter s ht.le))
    (D.charge_limit O hs ?_)
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact (h.measured_regular.integrable hs).aestronglyMeasurable

theorem balance (hs : UniformExpansion S) :
    Avg (D.energyDensity O S T) (2 * observed O S) := by
  have hi := Avg.of_int (D.intercept_integrable O)
  have hp := Avg.of_int (h.measured_regular.integrable (t := 0) le_rfl)
  refine ((hi.add hp).add (h.integrated hs).2).congr (fun x => ?_) ?_
  · simp only [D.measured_eq O S,mul_zero,add_zero,energyDensity]
  rw [meanIntercept,mean]
  ring

end Cross

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
