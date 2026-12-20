module

public import NullPenrose.Uniformization.BondiShift

/-!
# Identification of the Bondi–Sachs moments

The metric identities in a normalized Bondi–Sachs chart are used
before projection. Both gauge corrections vanish as four-vectors,
leaving the translation moments of the doubled mass aspect.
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

variable {α : Exponent} [S : FunctionScale α]

variable {D : Gradient} {q : Dual} {w : OneForm}

lemma WeakDivergence.flat_translation (h : WeakDivergence D round w q) (hw : Tangent w) :
    translation q = (0, (-1/2:ℝ) • P w) := by
  have he (i : Fin 3) : q (Sky.direction i) = -(P w i) := by
    have hi := h.direction hw i
    simp only [sub_self, norm_zero, mul_zero, zero_mul, norm_le_zero_iff] at hi
    exact eq_neg_of_add_eq_zero_left hi
  rw [translation_apply]
  simp only [charges, radius_zero, spatial_zero, h.constant, he, zero_div, Prod.mk.injEq,
    true_and]
  change (2:ℝ)⁻¹ • CK.lift (-(WithLp.ofLp (P w))) = _
  rw [map_neg, smul_neg, neg_div, neg_smul, one_div]
  rfl

lemma density_sub {f g : Sph → ℝ} (hf : Integrable f skyMeasure) (hg : Integrable g skyMeasure) :
    density (hf.sub hg) = density hf - density hg := by
  ext u
  change (∫ x, u x * (f x - g x) ∂skyMeasure) = _
  simp only [mul_sub]
  exact integral_sub (integral_test hf u) (integral_test hg u)

/-- The chart functions and their angular integrability. -/
structure SachsData where
  Q : ℝ → Scalar
  U : ℝ → OneForm
  dU : ℝ → OneForm
  divU : ℝ → Sph → ℝ
  V : ℝ → Sph → ℝ
  p : ℝ → Sph → ℝ
  integrable_div : ∀ r, Integrable (divU r) skyMeasure
  integrable_V : ∀ r, Integrable (V r) skyMeasure

namespace SachsData

variable (Y : SachsData)

/-- The Bondi–Sachs relations on the actual sheet, with the inertial
normalization in L¹ for the lapse and the shift. -/
structure Chart (X : Evolution) (a : ℝ) : Prop where
  lapse : ∀ r ∈ Ioi a, HasDerivAt Y.Q (X.κ r * Y.Q r) r
  shift : ∀ r ∈ Ioi a, HasDerivAt Y.U (Y.dU r) r
  metric : ∀ r ∈ Ioi a, ShiftEquation X.D r (X.A r) (Y.Q r) (X.w r) (Y.dU r)
  tangent : ∀ r ∈ Ioi a, Tangent (Y.U r)
  divergence : ∀ r ∈ Ioi a, WeakDivergence X.D round (Y.U r) (density (Y.integrable_div r))
  expansion : ∀ r ∈ Ioi a, ∀ᵐ x ∂skyMeasure, (X.F r).z x = r ^ 2 * Y.p r x + r
  determinant : ∀ r ∈ Ioi a, ∀ᵐ x ∂skyMeasure,
    Y.Q r x * Y.p r x = Y.divU r x - Y.V r x / r ^ 2
  normalizedQ : Tendsto (fun r => ∫ x, ‖Y.Q r x - 1‖ ∂skyMeasure) atTop (𝓝 0)
  normalizedU : Tendsto (fun r => ∫ x, ‖Y.U r x‖ ∂skyMeasure) atTop (𝓝 0)

def doubledMass (r : ℝ) (x : Sph) := r - Y.V r x

lemma integrable_mass (r : ℝ) : Integrable (Y.doubledMass r) skyMeasure :=
  (integrable_const _).sub (Y.integrable_V r)

def moments (r : ℝ) := translation (density (Y.integrable_mass r))

theorem moments_charge (r : ℝ) : IsCharge (fun _ => 1) (fun x => (x:Fit.E3))
    (Y.doubledMass r) (Y.moments r) := by
  rw [moments, translation_apply]
  exact charges_round _

def correction (X : Evolution) (r : ℝ) :=
  action (1 - Y.Q r) (density (integrable_const (μ := skyMeasure) r) - X.aspect.z r)

variable {Y} {X : Evolution} {a : ℝ}

namespace Chart

lemma identity (h : Y.Chart X a) (ha : 0 < a) {r : ℝ} (hr : a < r) :
    density (Y.integrable_mass r) = X.aspect.z r + Y.correction X r -
      r ^ 2 • density (Y.integrable_div r) := by
  have hc := integrable_const (μ := skyMeasure) r
  have hz := (X.F r).hz
  have hg := integral_test (hc.sub hz) (1 - Y.Q r)
  have hu := (Y.integrable_div r).const_mul (r ^ 2)
  have he : X.aspect.z r + Y.correction X r - r ^ 2 • density (Y.integrable_div r) =
      density ((hz.add hg).sub hu) := by
    change density hz + action (1 - Y.Q r) (density hc - density hz) -
      r ^ 2 • density (Y.integrable_div r) = _
    rw [← density_sub hc hz, action_density _ (hc.sub hz), ← density_add hz hg,
      ← density_const_mul, ← density_sub]
  rw [he]
  ext f
  rw [density_apply, density_apply]
  refine integral_congr_ae ?_
  filter_upwards [h.expansion r hr, h.determinant r hr] with x hx hq
  simp only [doubledMass, Pi.sub_apply, Pi.add_apply, Scalar.sub_apply, Scalar.one_apply]
  rw [bondi_mass_aspect_identity hx hq (ha.trans hr).ne']

theorem lapse_correction {R : ℝ} (s : X.Solves a)
    (hR : a < R) (b : X.Rates R)
    (hq : Tendsto (fun r => r * ‖Y.Q r - 1‖) atTop (𝓝 0)) :
    Tendsto (Y.correction X) atTop (𝓝 0) := by
  have hc : ContinuousOn X.aspect.z (Ici R) :=
    fun t ht => (s.luminosity t (hR.trans_le ht)).continuousAt.continuousWithinAt
  obtain ⟨B,_,hB⟩ := linear_bound_of_growth b.positive hc b.aspect
  have hlim := hq.mul_const (1+B)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop R] with r hr
  have hr' := b.positive.trans hr
  have hi : ‖density (integrable_const (μ := skyMeasure) r)‖ ≤ r := by
    refine (density_norm _).trans_eq ?_
    simp [Real.norm_of_nonneg hr'.le]
  refine (action_norm _ _).trans ?_
  rw [norm_sub_rev (1:Scalar)]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hi (hB r hr)))
    (norm_nonneg _)).trans_eq (by ring)

theorem shift_correction (h : Y.Chart X a)
    (hu : Tendsto (fun r => r ^ 2 • P (Y.U r)) atTop (𝓝 0)) :
    Tendsto (fun r => r ^ 2 • translation (density (Y.integrable_div r))) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds (hu.const_smul (-1/2:ℝ))
  rw [smul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop a] with r hr
  rw [(h.divergence r hr).flat_translation (h.tangent r hr)]
  exact Prod.ext (smul_zero _).symm (smul_comm _ _ _)

theorem rates (h : Y.Chart X a) (s : X.Solves a) :
    (∃ R, a < R ∧ IntegrableOn (fun r => ‖Y.Q r - 1‖) (Ioi R) ∧
      IntegrableOn (fun r => r ^ 2 * ‖P (Y.dU r)‖) (Ioi R)) ∧
    Tendsto (fun r => r * ‖Y.Q r - 1‖) atTop (𝓝 0) ∧
    Tendsto (fun r => r ^ 2 • P (Y.U r)) atTop (𝓝 0) ∧
    Tendsto (Y.correction X) atTop (𝓝 0) := by
  obtain ⟨R,hR,hs⟩ := s.exterior
  have b := s.rates hR hs
  have hc : ContinuousOn Y.Q (Ici R) :=
    fun r hr => (h.lapse r (hR.trans_le hr)).continuousAt.continuousWithinAt
  obtain ⟨_,hi,hq⟩ := lapse_estimates b.positive hc (fun r hr => h.lapse r (hR.trans hr))
    b.kappa_int h.normalizedQ
  have hd (r : ℝ) (hr : r ∈ Ioi R) := h.shift r (hR.trans hr)
  have hu := b.shift_integrable s hR hs hi hd (fun r hr => h.metric r (hR.trans hr))
  exact ⟨⟨R,hR,hi,hu⟩, hq, shift_terminal b.positive hd hu h.normalizedU,
    lapse_correction s hR b hq⟩

/-- The four moments of `(r − V)/2` converge to the normalized Bondi
energy and dipole. Neither gauge correction is assumed to vanish. -/
theorem identification (h : Y.Chart X a) (s : X.Solves a) :
    Tendsto Y.moments atTop (𝓝 (X.energy, X.dipole)) := by
  obtain ⟨_,_,hu,hq⟩ := h.rates s
  have hc := translation.continuous.continuousAt.tendsto.comp hq
  rw [map_zero] at hc
  have ht := (s.normalized_tendsto.add hc).sub (h.shift_correction hu)
  rw [add_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop a] with r hr
  rw [moments, h.identity s.positive hr, map_sub, map_add, map_smul]
  rfl

/-- If the angular mass aspect itself converges in L¹, its time and
space moments are precisely the four numbers obtained from the end. -/
theorem mass_aspect (h : Y.Chart X a) (s : X.Solves a)
    {m : Sph → ℝ} (hm : Integrable m skyMeasure)
    (hl : Tendsto (fun r => ∫ x, ‖Y.doubledMass r x / 2 - m x‖ ∂skyMeasure)
      atTop (𝓝 0)) :
    Avg m X.energy ∧ Avg (fun x => m x • (x:Fit.E3)) X.dipole := by
  have ht : Tendsto (fun r => density (Y.integrable_mass r)) atTop
      (𝓝 (density (hm.const_mul 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz := hl.const_mul (2:ℝ)
    rw [mul_zero] at hz
    refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) hz
    rw [← density_sub (Y.integrable_mass r) (hm.const_mul 2)]
    refine (density_norm _).trans_eq ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖Y.doubledMass r x - 2 * m x‖ = 2 * ‖Y.doubledMass r x / 2 - m x‖
    have he : Y.doubledMass r x - 2 * m x = 2 * (Y.doubledMass r x / 2 - m x) := by ring
    rw [he, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have he := tendsto_nhds_unique (h.identification s)
    (translation.continuous.continuousAt.tendsto.comp ht)
  rw [density_const_mul hm, map_smul] at he
  have hc : translation (density hm) = (2:ℝ)⁻¹ • (X.energy,X.dipole) := by
    rw [he, inv_smul_smul₀ (two_ne_zero' ℝ)]
  have hh := charges_round hm
  rw [← translation_apply, hc] at hh
  constructor
  · refine hh.time.congr (fun _ => one_mul _) ?_
    change 2 * ((2:ℝ)⁻¹ * X.energy) = _
    ring
  refine hh.space.congr (fun _ => by rw [one_mul]) ?_
  exact smul_inv_smul₀ (two_ne_zero' ℝ) _

end Chart

end SachsData


end NullPenrose.Uniformization.Bondi
