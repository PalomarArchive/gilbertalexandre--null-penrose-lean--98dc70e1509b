module

public import NullPenrose.Uniformization.BondiEvolution
public import NullPenrose.ShearedComplete.MetricInvariant

/-!
# Projected comparison along a family of strips

The two one-dimensional Green operators control variation of the
fixed-generator charges and the change of weights to each terminal
sky. Their weighted energy assumptions imply absolute integrability
of that variation and convergence with a common limit.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

namespace Strips

variable {R C : ℝ} {G f : ℝ → ℝ}

def majorant (R : ℝ) (G f : ℝ → ℝ) (r : ℝ) :=
  tail G r ^ 2 + outgoing R G r ^ 2 + outgoing R f r

theorem integrable (hR : 0 < R)
    (hn : ∀ t ∈ Ioi R, 0 ≤ G t ∧ 0 ≤ f t)
    (hi : IntegrableOn (fun t => t^2 * G t^2) (Ioi R))
    (hf : IntegrableOn (fun t => t * f t) (Ioi R)) :
    IntegrableOn (majorant R G f) (Ioi R) :=
  (((tail_energy hR (fun t ht => (hn t ht).1) hi).1).add
    (outgoing_energy hR (fun t ht => (hn t ht).1) hi).1).add
    (outgoing_one hR (fun t ht => (hn t ht).2) hf).1

theorem decay (hR : 0 < R)
    (hn : ∀ t ∈ Ioi R, 0 ≤ G t ∧ 0 ≤ f t)
    (hi : IntegrableOn (fun t => t^2 * G t^2) (Ioi R))
    (hf : IntegrableOn (fun t => t * f t) (Ioi R)) :
    Tendsto (fun r => r * majorant R G f r) atTop (𝓝 0) := by
  have h₁ := sqrt_square (tail_decay hR (fun t ht => (hn t ht).1) hi)
  have h₂ := sqrt_square (outgoing_decay hR (fun t ht => (hn t ht).1) hi)
  have h₃ := outgoing_one_decay hR (fun t ht => (hn t ht).2) hf
  simpa only [majorant, mul_add, add_zero] using (h₁.add h₂).add h₃

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {P : ℝ → X} {Q : ℝ → ℝ → X}

theorem common_limit (C : ℝ) (hR : 0 < R)
    (hn : ∀ t ∈ Ioi R, 0 ≤ G t ∧ 0 ≤ f t)
    (hi : IntegrableOn (fun t => t^2 * G t^2) (Ioi R))
    (hf : IntegrableOn (fun t => t * f t) (Ioi R))
    (hd : ∀ r ∈ Ioi R, DifferentiableAt ℝ P r ∧
      ‖deriv P r‖ ≤ C * (majorant R G f r + r * f r))
    (he : ∀ τ : ℝ, ∀ᶠ r in atTop, ‖Q τ r - P r‖ ≤
      C * (1 + |τ|) * (Real.sqrt r * tail G r + r * majorant R G f r)) :
    IntegrableOn (deriv P) (Ioi R) ∧
    ∃ L, Tendsto P atTop (𝓝 L) ∧ ∀ τ, Tendsto (Q τ) atTop (𝓝 L) := by
  have h : IntegrableOn (deriv P) (Ioi R) :=
    (((integrable hR hn hi hf).add hf).const_mul C).mono'
      (aestronglyMeasurable_deriv _ _) ((ae_restrict_mem measurableSet_Ioi).mono
        fun r hr => (hd r hr).2)
  have ht := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun r hr => (hd r hr).1.hasDerivAt) h
  refine ⟨h, _, ht, fun τ => ?_⟩
  have hz := ((tail_decay hR (fun t ht => (hn t ht).1) hi).add
    (decay hR hn hi hf)).const_mul (C * (1 + |τ|))
  rw [zero_add, mul_zero] at hz
  have hq : Tendsto (fun r => Q τ r - P r) atTop (𝓝 0) := squeeze_zero_norm' (he τ) hz
  simpa using hq.add ht

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.ShearedFit
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance
open Screen (Base)

abbrev Angles := ℝ × ℝ

def normal (ω : Angles) := (WithLp.toLp 2 (nVec ω.1 ω.2) : Fit.E3)

def moment (N : Angles → Fit.E3) (u : Angles → ℝ) :=
  ((∫ ω, u ω ∂skyProb) / 2, (1/2 : ℝ) • ∫ ω, u ω • N ω ∂skyProb)

/-- The fixed-generator pressure density in terminal sky coordinates.
The factor is `ρ²` from area and `ρ⁻¹` from the affine generator,
where `ρ = R / r`. -/
def projected (S : ScreenMetric) (W : Base → V3) (p : Base → ℝ) (r : ℝ) (ω : Angles) :=
  let d := S.R (nVec ω.1 ω.2)
  d^2/r + r*d*S.rawPg W p ω.1 ω.2

def observed (S : ScreenMetric) (W : Base → V3) (p : Base → ℝ) (τ : ℝ) (ω : Angles) :=
  let Z := S.rawZ W (nVec ω.1 ω.2)
  S.rawMeasured W p 0 ω.1 ω.2 + (τ - 1/3) * S.R (nVec ω.1 ω.2) * (Z ⬝ᵥ Z)

def factor (S : ScreenMetric) (r : ℝ) (ω : Angles) :=
  ENNReal.ofReal ((S.R (nVec ω.1 ω.2) / r)^2)

lemma normal_unit (ω : Angles) : ‖normal ω‖ = 1 :=
  SphereGreenOperator.norm_toLp_eq_one (nVec_dot_self _ _)

lemma normal_cont : Continuous normal :=
  (PiLp.continuous_toLp 2 _).comp continuous_nVec

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    (hc : S.Cross S.intrinsicGauss W e p 0)

lemma unit {r : ℝ} (hr : 0 < r) {N : Angles → Fit.E3}
    (hN : MeasurePreserving N (skyProb.withDensity (factor S r)) (skyProb.map normal)) :
    ∀ᵐ ω ∂skyProb, ‖N ω‖ = 1 := by
  have hm : Measurable (factor S r) :=
    (((S.size.continuous.comp continuous_nVec).div_const r).pow 2).measurable.ennreal_ofReal
  have hu : ∀ᵐ x ∂skyProb.map normal, ‖x‖ = 1 :=
    (ae_map_iff normal_cont.measurable.aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)).mpr
      (Eventually.of_forall normal_unit)
  have hu' : ∀ᵐ ω ∂skyProb.withDensity (factor S r), ‖N ω‖ = 1 :=
    hN.quasiMeasurePreserving.ae hu
  filter_upwards [(ae_withDensity_iff hm).mp hu'] with ω hω
  exact hω (ENNReal.ofReal_pos.mpr
    (sq_pos_of_pos (div_pos (S.hR _ (nVec_dot_self _ _)) hr))).ne'

include hW he hp hd hp₀ hc

lemma projected_cont (r : ℝ) : Continuous (projected S W p r) := by
  have h : Continuous (fun ω : Angles => S.rawPg W p ω.1 ω.2) := by
    simp_rw [← S.graph_pressure W e p hW he hp hd hp₀ _ 0
      (S.intrinsicGauss_eq (S.convergence hd)) hc]
    exact FittedMomentumCone.pg_cont (S.induced W e p hW he hp hd hp₀).fitted_smooth 0
  have hs := S.size.continuous.comp continuous_nVec
  exact ((hs.pow 2).div_const r).add ((continuous_const.mul hs).mul h)

lemma observed_cont (τ : ℝ) : Continuous (observed S W p τ) := by
  have hz : Continuous (fun ω : Angles => S.rawZ W (nVec ω.1 ω.2)) := by
    simp_rw [← S.graph_connection W e p hW he hp hd hp₀]
    exact (FittedMomentumCone.Z_C1 (S.induced W e p hW he hp hd hp₀).fitted_smooth).continuous.comp
      continuous_nVec
  exact (S.measured_cont W e p hW he hp hd hp₀ hc).add
    ((continuous_const.mul (S.size.continuous.comp continuous_nVec)).mul (hz.dotProduct hz))

lemma integrals {r : ℝ} (hr : 0 < r) {N : Angles → Fit.E3}
    (hN : MeasurePreserving N (skyProb.withDensity (factor S r)) (skyProb.map normal)) :
    Integrable (projected S W p r) skyProb ∧
    Integrable (fun ω => projected S W p r ω • N ω) skyProb ∧
    ∀ τ, Integrable (observed S W p τ) skyProb ∧
      Integrable (fun ω => observed S W p τ ω • normal ω) skyProb := by
  have hz := integrable_skyProb (projected_cont S W e p hW he hp hd hp₀ hc r).continuousOn
  refine ⟨hz, hz.norm.mono' (hz.aestronglyMeasurable.smul hN.measurable.aestronglyMeasurable) ?_, ?_⟩
  · filter_upwards [unit S hr hN] with ω hω
    rw [norm_smul, hω, mul_one]
  intro τ
  have hu := observed_cont S W e p hW he hp hd hp₀ hc τ
  have hint := integrable_skyProb hu.continuousOn
  exact ⟨hint, hint.norm.mono' (hu.smul normal_cont).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [norm_smul, normal_unit, mul_one])⟩

lemma bound :
    let Q := moment normal (observed S W p (1/3))
    Real.sqrt (‖Q.2‖^2 + (S.aC/2)^2) ≤ Q.1 := by
  have heq : observed S W p (1/3) =
      fun ω => S.rawMeasured W p 0 ω.1 ω.2 := by
    funext ω
    simp [observed]
  dsimp only
  rw [heq]
  have hb := S.invariant W e p hW he hp hd hp₀ hc (le_refl _)
  rw [FiniteInequality.mν, zero_mul, add_zero] at hb
  exact hb

omit hW he hp hd hp₀ hc

/-- The invariant limit under the projected estimates, on actual
uniformized strips. The angular integrability statements include
every density used by either measurement. -/
theorem bondi (T : ℝ → ScreenMetric) (W : ℝ → Base → V3) (e p : ℝ → Base → ℝ)
    (N : ℝ → Angles → Fit.E3) (G f : ℝ → ℝ) (b a c : ℝ) (hb : 0 < b) (ha : 0 < a)
    (hn : ∀ t ∈ Ioi b, 0 ≤ G t ∧ 0 ≤ f t)
    (hi : IntegrableOn (fun t => t^2 * G t^2) (Ioi b))
    (hf : IntegrableOn (fun t => t * f t) (Ioi b)) :
    let z := fun r => projected (T r) (W r) (p r) r
    let P := fun r => moment (N r) (z r)
    let u := fun τ r => observed (T r) (W r) (p r) τ
    (∀ r ∈ Ioi b, ContDiff ℝ 1 (W r) ∧ Continuous (e r) ∧ Continuous (p r) ∧
      (T r).Dominant (W r) (e r) ∧ (∀ x ∈ S2, 0 ≤ p r (0,x)) ∧
      (T r).Cross (T r).intrinsicGauss (W r) (e r) (p r) 0 ∧ (T r).aC = a ∧
      MeasurePreserving (N r) (skyProb.withDensity (factor (T r) r)) (skyProb.map normal) ∧
      DifferentiableAt ℝ P r ∧ ‖deriv P r‖ ≤ c * (majorant b G f r + r * f r)) →
    (∀ τ : ℝ, ∀ᶠ r in atTop, ‖moment normal (u τ r) - P r‖ ≤
      c*(1+|τ|)*(Real.sqrt r * tail G r + r * majorant b G f r)) →
    (∀ r ∈ Ioi b, Integrable (z r) skyProb ∧ Integrable (fun ω => z r ω • N r ω) skyProb ∧
      ∀ τ, Integrable (u τ r) skyProb ∧ Integrable (fun ω => u τ r ω • normal ω) skyProb) ∧
    IntegrableOn (deriv P) (Ioi b) ∧ ∃ Q, Tendsto P atTop (𝓝 Q) ∧
      (∀ τ, Tendsto (fun r => moment normal (u τ r)) atTop (𝓝 Q)) ∧
      ‖Q.2‖ < Q.1 ∧ Real.sqrt (‖Q.2‖^2 + (a/2)^2) ≤ Q.1 := by
  intro z P u hS hE
  have hs (r : ℝ) (hr : r ∈ Ioi b) := (hS r hr).2.2.2.2.2.2.2.2
  obtain ⟨hd,Q,hP,hQ⟩ := common_limit (P := P) (Q := fun τ r => moment normal (u τ r))
    c hb hn hi hf hs hE
  refine ⟨?_,hd,Q,hP,hQ,?_⟩
  · intro r hr
    obtain ⟨hW,he,hp,hD,hp₀,hc,_,hN,_⟩ := hS r hr
    exact integrals (T r) _ _ _ hW he hp hD hp₀ hc (hb.trans hr) hN
  have h := hQ (1/3)
  have hl : Real.sqrt (‖Q.2‖^2 + (a/2)^2) ≤ Q.1 := by
    refine le_of_tendsto_of_tendsto (((h.snd_nhds.norm.pow 2).add_const ((a/2)^2)).sqrt) h.fst_nhds ?_
    filter_upwards [eventually_gt_atTop b] with r hr
    obtain ⟨hW,he,hp,hD,hp₀,hc,hA,_⟩ := hS r hr
    have hk := bound (T r) _ _ _ hW he hp hD hp₀ hc
    rw [hA] at hk
    exact hk
  refine ⟨lt_of_lt_of_le ?_ hl,hl⟩
  apply Real.lt_sqrt_of_sq_lt
  exact lt_add_of_pos_right _ (by positivity)

end Strips

end NullPenrose.Uniformization.Bondi
