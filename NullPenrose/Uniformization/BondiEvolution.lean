module

public import NullPenrose.Uniformization.BondiDistribution
public import NullPenrose.Uniformization.BondiSection

/-!
# Luminosity evolution with the original weighted energies

The nonaffinity is computed from the shear and the outgoing matter
flux. The connection and aspect satisfy the other two luminosity
equations. All decay rates and both projected derivative integrals
are consequences of these equations and the three weighted energies.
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

/-- Data in fixed generator labels. Radial derivatives are specified
by the equations below. -/
structure Evolution where
  D : Gradient
  A : ℝ → M
  dA : ℝ → M
  w : ℝ → OneForm
  Y : ℝ → OneForm
  F : ℝ → AngularData
  j : ℝ → Scalar
  e : ℝ → Sph → ℝ
  he : ∀ r, Integrable (e r) skyMeasure
  J : ℝ → OneForm

namespace Evolution

variable (X : Evolution)

def κ (r : ℝ) := nonaffinity r (X.A r) (X.dA r) (X.j r)
def aspect : Aspect := ⟨X.F, X.κ, X.e, X.he⟩
def gradκ (r : ℝ) := X.D.op (X.κ r)
def G (r : ℝ) := ‖X.dA r‖
def H (r : ℝ) := ‖X.A r - round‖
def W (r : ℝ) := ‖X.w r‖
def v (r : ℝ) := ‖P (X.w r)‖

/-- Data and equations on the open end, before passing to a
sufficiently distant exterior interval. -/
structure Solves (a : ℝ) : Prop where
  positive : 0 < a
  distribution : DistributionalRound X.A
  metric : ∀ r ∈ Ioi a, HasDerivAt X.A (X.dA r) r
  section_geom : ∀ r ∈ Ioi a, Section X.D (X.A r) (X.dA r) (X.w r) (X.Y r) (X.F r)
  cone : ∀ r ∈ Ioi a, MatterCone r (X.A r) (X.j r) (X.e r) (X.J r)
  flux_measurable : AEStronglyMeasurable X.j (volume.restrict (Ioi a))
  mixed_measurable : AEStronglyMeasurable X.J (volume.restrict (Ioi a))
  metric_energy : IntegrableOn (fun r => r ^ 2 * X.G r ^ 2) (Ioi a)
  flux_energy : IntegrableOn (fun r => r ^ 2 * ‖X.j r‖) (Ioi a)
  incoming_energy : IntegrableOn (fun r => r ^ 2 * X.aspect.eSize r) (Ioi a)
  connection : ∀ r ∈ Ioi a, HasDerivAt (fun t => t ^ 2 • X.w t)
    (r ^ 2 • connectionRhs X.Y X.gradκ X.J r) r
  luminosity : ∀ r ∈ Ioi a, HasDerivAt X.aspect.z (X.aspect.dz r) r

variable {X} {a R : ℝ}

namespace Solves

lemma covariant (h : X.Solves a) {r : ℝ} (hr : r ∈ Ioi a) :
    ∀ᶠ t in 𝓝 r, Covariant (X.A t) :=
  mem_of_superset (Ioi_mem_nhds hr) fun t ht => (h.section_geom t ht).covariant

lemma area (h : X.Solves a) {r : ℝ} (hr : r ∈ Ioi a) :
    ∀ᶠ t in 𝓝 r, UnitArea (X.A t) :=
  mem_of_superset (Ioi_mem_nhds hr) fun t ht => (h.section_geom t ht).determinant

theorem exterior (h : X.Solves a) :
    ∃ R, a < R ∧ ∀ r ∈ Ioi R, X.H r ≤ 1/24 := by
  have ht := (h.distribution.estimates h.positive h.metric h.metric_energy).2.1
  have hn := (tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/24))
  obtain ⟨R, hR⟩ := eventually_atTop.1 hn
  exact ⟨max R (a + 1), lt_of_lt_of_le (by linarith) (le_max_right _ _),
    fun r hr => hR r ((le_max_left _ _).trans (le_of_lt hr))⟩

lemma connection_continuous (h : X.Solves a) : ContinuousOn X.w (Ioi a) := by
  intro r hr
  have hne : r ^ 2 ≠ 0 := (sq_pos_of_pos (h.positive.trans hr)).ne'
  have hc := ((continuousAt_id.pow 2).inv₀ hne).smul (h.connection r hr).continuousAt
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hr] with t ht
  exact inv_smul_smul₀ (sq_pos_of_pos (h.positive.trans ht)).ne' _

lemma nonaffinity_measurable (h : X.Solves a) :
    AEStronglyMeasurable X.κ (volume.restrict (Ioi a)) := by
  have hs : Continuous (fun B : M => (-1/4 : ℝ) • mixedDet B B) := by
    unfold mixedDet Sky.tr tensorComp
    fun_prop
  have hm := hs.comp_aestronglyMeasurable (derivative_measurable h.metric)
  have hr : Measurable (fun r : ℝ => r / 2) := by fun_prop
  have h₂ : AEStronglyMeasurable (fun _ : ℝ => (2:ℝ)) (volume.restrict (Ioi a)) :=
    aestronglyMeasurable_const
  refine (hr.aestronglyMeasurable.smul
    (hm.add (h₂.smul h.flux_measurable :
      AEStronglyMeasurable (fun r => (2:ℝ) • X.j r) _))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hc := h.covariant ht
  have hu := h.area ht
  have hd := h.metric t ht
  have he := shear_square hc.self_of_nhds (covariant_deriv hd hc) hu.self_of_nhds
    (area_deriv hd hc hu).1
  change (t / 2) • ((-1/4 : ℝ) • mixedDet (X.dA t) (X.dA t) + (2:ℝ) • X.j t) = X.κ t
  rw [κ, nonaffinity, he]

theorem sources (h : X.Solves a) (hR : a < R) (hs : ∀ r ∈ Ioi R, X.H r ≤ 1/24) :
    IntegrableOn (fun t => t * X.aspect.K t) (Ioi R) ∧
    IntegrableOn (fun t => t * ‖X.J t‖) (Ioi R) := by
  have hsub := Ioi_subset_Ioi hR.le
  have hb : SourceBounds R 3 X.G (fun r => ‖X.j r‖) X.aspect.eSize
      X.aspect.K (fun r => ‖X.J r‖) := by
    refine ⟨by norm_num, fun _ _ => norm_nonneg _, fun _ _ => X.aspect.eSize_nonneg _,
      fun _ _ => norm_nonneg _, fun _ _ => norm_nonneg _,
      h.nonaffinity_measurable.norm.mono_measure (Measure.restrict_mono hsub le_rfl),
      h.mixed_measurable.norm.mono_measure (Measure.restrict_mono hsub le_rfl), ?_, ?_⟩
    · intro t ht
      exact nonaffinity_norm (h.positive.trans (hsub ht)).le _ (h.metric t (hsub ht))
        (h.covariant (hsub ht)) (h.area (hsub ht))
    intro t ht
    exact (h.cone t (hsub ht)).bound (h.positive.trans (hsub ht)).le (hs t ht) (X.he t)
  exact hb.first (h.positive.trans hR) (h.metric_energy.mono_set hsub)
    (h.flux_energy.mono_set hsub) (h.incoming_energy.mono_set hsub)

lemma connection_bounds (h : X.Solves a) (hR : a < R) (hs : ∀ r ∈ Ioi R, X.H r ≤ 1/24) :
    ConnectionBounds R X.D.sectionCost X.G X.H X.aspect.K P X.Y X.gradκ := by
  have h₀ (r : ℝ) (hr : r ∈ Ioi R) :=
    (h.section_geom r (hR.trans hr)).connection (hs r hr)
      (h.metric r (hR.trans hr)) (h.covariant (hR.trans hr)) (h.area (hR.trans hr))
  refine ⟨fun r hr => (h₀ r hr).1, ?_, fun r hr => (h₀ r hr).2⟩
  intro r _
  exact (X.D.op.le_opNorm (X.κ r)).trans
    (mul_le_mul_of_nonneg_right (by linarith [X.D.gradientCost_le, norm_nonneg X.D.op])
      (norm_nonneg _))

lemma metric_measurable (h : X.Solves a) :
    AEStronglyMeasurable X.H (volume.restrict (Ioi a)) := by
  have hc : ContinuousOn X.A (Ioi a) :=
    fun r hr => (h.metric r hr).continuousAt.continuousWithinAt
  exact (hc.sub continuousOn_const).norm.aestronglyMeasurable measurableSet_Ioi

end Solves

/-- Integrated source estimates and the four rates used for reading
off the physical translation moments. -/
structure Rates (X : Evolution) (R : ℝ) : Prop where
  positive : 0 < R
  metric_int : IntegrableOn (fun t => X.H t ^ 2) (Ioi R)
  kappa_int : IntegrableOn (fun t => t * X.aspect.K t) (Ioi R)
  mixed_int : IntegrableOn (fun t => t * ‖X.J t‖) (Ioi R)
  connection_int : IntegrableOn (fun t => X.W t ^ 2) (Ioi R)
  projected_int : IntegrableOn X.v (Ioi R)
  absorption_int : IntegrableOn (fun t => X.aspect.K t * X.aspect.Z t) (Ioi R)
  derivative_int : IntegrableOn (fun t => translation (X.aspect.dz t)) (Ioi R)
  metric : Tendsto (fun t => Real.sqrt t * X.H t) atTop (𝓝 0)
  connection : Tendsto (fun t => Real.sqrt t * X.W t) atTop (𝓝 0)
  projection : Tendsto (fun t => t * X.v t) atTop (𝓝 0)
  aspect : Tendsto (fun t => X.aspect.Z t / Real.sqrt t) atTop (𝓝 0)

namespace Solves

theorem rates (h : X.Solves a) (hR : a < R) (hs : ∀ r ∈ Ioi R, X.H r ≤ 1/24) :
    X.Rates R := by
  have hp := h.positive.trans hR
  have hsub := Ioi_subset_Ioi hR.le
  have hsub' : Ici R ⊆ Ioi a := fun _ ht => hR.trans_le ht
  have hd (t : ℝ) (ht : t ∈ Ioi R) := h.metric t (hsub ht)
  have hG := h.metric_energy.mono_set hsub
  have hM := h.distribution.estimates hp hd hG
  have hH := hM.2.2.2.1
  have hm := h.metric_measurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hw : AEStronglyMeasurable X.W (volume.restrict (Ioi R)) :=
    (h.connection_continuous.mono hsub).norm.aestronglyMeasurable measurableSet_Ioi
  have hc (t : ℝ) (ht : t ∈ Ioi R) := h.connection t (hsub ht)
  obtain ⟨hk, hj⟩ := h.sources hR hs
  obtain ⟨hw₂,hw₀,hv₁,hv₀⟩ := connection_rates hp X.D.sectionCost_pos
    (h.connection_continuous.mono hsub') hc (source_measurable hp hc)
    (fun _ _ => norm_nonneg _) (derivative_measurable hd).norm hm hG hH
    (fun _ _ => norm_nonneg _) hk hj (h.connection_bounds hR hs)
  have hz : X.aspect.Solves R :=
    ⟨fun r hr => (h.luminosity r (hsub' hr)).continuousAt.continuousWithinAt,
      fun r hr => h.luminosity r (hsub hr)⟩
  obtain ⟨hz₀,hkz,hq⟩ := hz.bounds (H := X.H) (W := X.W) (v := X.v)
    hp X.D.sectionCost_pos (fun t ht => (h.section_geom t (hsub ht)).estimates (hs t ht))
    hk (h.incoming_energy.mono_set hsub) (fun _ _ => norm_nonneg _) hm hw hH hw₂ hv₁
  exact ⟨hp, hH, hk, hj, hw₂, hv₁, hkz, hq, hM.2.2.2.2.2, hw₀, hv₀, hz₀⟩

lemma transfer_derivative (h : X.Solves a) {r : ℝ} (hr : a < r) :
    HasDerivAt (fun t => translation (X.aspect.z t)) (translation (X.aspect.dz r)) r :=
  translation.hasFDerivAt.comp_hasDerivAt r (h.luminosity r hr)

/-- The four normalized translation moments. The derivative functions
are the actual projections of the third equation. -/
def projected (h : X.Solves a) (hR : a < R) (b : X.Rates R) : ProjectedMoments where
  R₀ := R
  hR₀ := b.positive
  H := X.H
  W := X.W
  Z := X.aspect.Z
  v := X.v
  decayH := b.metric
  decayW := b.connection
  growthZ := b.aspect
  decayV := b.projection
  Ez t := (translation (X.aspect.z t)).1
  Dz t := (translation (X.aspect.z t)).2
  Ez' t := (translation (X.aspect.dz t)).1
  Dz' t := (translation (X.aspect.dz t)).2
  hEz _ hr := (h.transfer_derivative (hR.trans hr)).fst
  hDz _ hr := (h.transfer_derivative (hR.trans hr)).snd
  intE := b.derivative_int.fst
  intD := b.derivative_int.snd

end Solves

def normalized (X : Evolution) (r : ℝ) := translation (X.aspect.z r)

theorem normalized_charge (X : Evolution) (r : ℝ) :
    IsCharge (fun _ => 1) (fun x => (x:Fit.E3)) (X.F r).z (X.normalized r) := by
  rw [normalized, translation_apply]
  exact charges_round (X.F r).hz


def energy (X : Evolution) := limUnder atTop (fun r => (X.normalized r).1)
def dipole (X : Evolution) := limUnder atTop (fun r => (X.normalized r).2)

namespace Solves

/-- Both charges at infinity, with the actual angular integrals on all
sections and the uniformizing, oriented sky near infinity. The rates
and integrability fields of the luminosity end are derived here. -/
theorem luminosity_end (h : X.Solves a) (τ : ℝ) :
    ∃ K > 0, ∃ e : ℝ → E, ∃ Y : LuminosityEnd,
      Y.Ez = (fun t => (X.normalized t).1) ∧ Y.Dz = (fun t => (X.normalized t).2) ∧
      (∀ r, IsCharge (fun x => Real.exp ((e r).1 x))
        (fun x => CK.lift (changeSky (e r) (pt x)))
        ((X.F r).aspect r τ) (Y.En r, Y.Dv r)) ∧
      (∀ᶠ r in atTop, Uniformizes (X.A r) (e r) ∧ PositiveDiffeo (changeSky (e r)) ∧
        ‖e r‖ ≤ K * X.H r ∧ Aligned (e r) (K * X.H r)) ∧
      Tendsto Y.En atTop (𝓝 X.energy) ∧ Tendsto Y.Dv atTop (𝓝 X.dipole) := by
  obtain ⟨R,hR,hs⟩ := h.exterior
  let Z := h.projected hR (h.rates hR hs)
  have ha : ∀ᶠ r in atTop, Covariant (X.A r) ∧ ‖X.A r - round‖ ≤ Z.H r := by
    filter_upwards [eventually_gt_atTop a] with r hr
    exact ⟨(h.section_geom r hr).covariant, le_rfl⟩
  have hd : ∀ᶠ r in atTop,
      (X.F r).Estimates X.D.sectionCost (Z.H r) (Z.W r) (Z.Z r) (Z.v r) := by
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (h.section_geom r (hR.trans hr)).estimates (hs r hr)
  exact aligned_luminosity Z X.A X.F X.D.sectionCost_pos ha hd
    (Eventually.of_forall fun r => X.normalized_charge r) τ

theorem normalized_tendsto (h : X.Solves a) :
    Tendsto X.normalized atTop (𝓝 (X.energy, X.dipole)) := by
  obtain ⟨_, _, _, Y, hE, hD, _⟩ := h.luminosity_end 0
  have hp := Y.tendsto_Ez.prodMk_nhds Y.tendsto_Dz
  unfold LuminosityEnd.EB LuminosityEnd.DB at hp
  rw [hE, hD] at hp
  exact hp

end Solves

end Evolution


end NullPenrose.Uniformization.Bondi
