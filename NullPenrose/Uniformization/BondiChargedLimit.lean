module

public import NullPenrose.Uniformization.BondiChargedCut

/-!
# The invariant charged Bondi bound under integrated incoming energy

A positive incoming energy with finite second radial moment need not
decay monotonically. Extraction using nonintegrability of 1/r gives
a cofinal sequence with vanishing Maxwell contribution. The charged
inequality passes to the same luminosity four-vector on that sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose

namespace Fields

variable {X : Fields} {a r : ℝ} {p : Ex} {e : GaugeAt p} {S : Physical}

/-- Scale-critical decay along a cofinal sequence. The argument uses
only positivity and the incoming energy integral. -/
lemma Solves.sparse_decay (h : X.Solves p a) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n => t n ^ 3 * ∫ x, ‖X.e.atPoint (t n) x‖ ∂skyMeasure) atTop (𝓝 0) := by
  let f := fun r => ∫ x, ‖X.e.atPoint r x‖ ∂skyMeasure
  have small (n : ℕ) : ∃ r ≥ (n : ℝ), r ^ 3 * f r ≤ 1 / (n + 1 : ℝ) := by
    by_contra! hn
    let R := max a (n:ℝ)
    have hi : IntegrableOn (fun r => r ^ 2 * f r) (Ioi R) :=
      h.incoming_energy.mono_set (Ioi_subset_Ioi (le_max_left _ _))
    apply not_integrableOn_Ioi_inv (a := R)
    apply (hi.const_mul (n+1:ℝ)).mono' (measurable_inv.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrn : (n:ℝ) < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hr' : 0 < r := (Nat.cast_nonneg _).trans_lt hrn
    have hp : (0:ℝ) < n+1 := by positivity
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr'.le), inv_eq_one_div, div_le_iff₀ hr']
    exact ((div_lt_iff₀ hp).mp (hn r hrn.le)).le.trans_eq (by ring)
  choose t ht hu using small
  exact ⟨t,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,
    squeeze_zero (fun n => mul_nonneg
      (pow_nonneg ((Nat.cast_nonneg _).trans (ht n)) _) (integral_nonneg fun _ => norm_nonneg _))
      hu tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Simultaneous control of both moments by the total absolute change
of the doubled mass aspect. -/
lemma translation_change {F G : ℝ → ℝ → ℝ} (hF : C2 F) (hG : C2 G) :
    ‖(SkyMomentum.energy (F+G), SkyMomentum.dipole (F+G)) -
      (SkyMomentum.energy F, SkyMomentum.dipole F)‖ ≤
      (∫ ω : ℝ × ℝ, ‖G ω.1 ω.2‖ ∂skyProb) / 2 := by
  have h₁ := integrable_skyProb (Continuous.continuousOn hF)
  have h₂ := integrable_skyProb (Continuous.continuousOn hG)
  rw [Prod.norm_def, max_le_iff]
  constructor
  · change ‖SkyMomentum.energy (F+G) - SkyMomentum.energy F‖ ≤ _
    simp only [SkyMomentum.energy, Pi.add_apply]
    rw [integral_add h₁ h₂, add_div, add_sub_cancel_left, norm_div, Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (by norm_num)
  change ‖SkyMomentum.dipole (F+G) - SkyMomentum.dipole F‖ ≤ _
  simp only [SkyMomentum.dipole, Pi.add_apply,add_smul]
  rw [integral_add (SkyMomentum.int_dipole hF) (SkyMomentum.int_dipole hG), smul_add,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    one_div, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [norm_smul,show ‖(WithLp.toLp 2 (nVec ω.1 ω.2) : Fit.E3)‖ = 1 from
    norm_sph (skyPt ω),mul_one]

lemma chargedReading_change {P B : ℝ → ℝ → ℝ} (hP : C2 P) (hB : C2 B) :
    ‖(SkyMomentum.energy (chargedReading S P B),SkyMomentum.dipole (chargedReading S P B)) -
      (S.fitted.fixedEnergy 0, S.dipole 0)‖ ≤
      (∫ ω : ℝ × ℝ, ‖S.fitted.R (nVec ω.1 ω.2) ^ 3 *
        (P ω.1 ω.2 ^ 2 + B ω.1 ω.2 ^ 2)‖ ∂skyProb) / 2 := by
  have hR : Continuous (fun ω : ℝ × ℝ => S.fitted.R (nVec ω.1 ω.2)) :=
    S.fitted_smooth.R_C1.continuous.comp continuous_nVec
  exact translation_change (Momentum.FittedMomentumCone.measured_cont S.fitted_smooth 0)
    (G := fun θ φ => S.fitted.R (nVec θ φ) ^ 3 * (P θ φ ^ 2 + B θ φ ^ 2))
    ((hR.pow 3).mul ((Continuous.pow hP 2).add (Continuous.pow hB 2)))

/-- On a matched cut the area factor removes two powers of the
terminal radius. The remaining factor is bounded by alignment. -/
lemma chargedReading_cut {F : AngularData} {P B : ℝ → ℝ → ℝ}
    (hP : C2 P) (hB : C2 B) (hr : 0 < r)
    (hu : @Uniformizes (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) e)
    (ha : @UnitArea (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r)) (hd : PositiveDiffeo (skyAt e))
    (hb : @Aligned (Sobolev.alpha p) (Sobolev.scale p) e 1)
    (hm : ∀ x θ φ, skyAt e (pt x) = nVec θ φ → P θ φ ^ 2 + B θ φ ^ 2 ≤ X.e.atPoint r x)
    (D : @CutRepresentation (Sobolev.alpha p) (Sobolev.scale p) r e F) (hD : @CutRepresentation.sheet (Sobolev.alpha p) (Sobolev.scale p) r e F D = S) :
    ‖(SkyMomentum.energy (chargedReading S P B),SkyMomentum.dipole (chargedReading S P B)) -
      (S.fitted.fixedEnergy 0,S.dipole 0)‖ ≤
      r ^ 3 * ∫ x, ‖X.e.atPoint r x‖ ∂skyMeasure := by
  let s := Sobolev.scale p
  subst S
  have hh := (X.e.integrable r).norm
  have hm' := D.area ha hu hd
  have hg : Measurable (fun ω => ENNReal.ofReal ((radius e (D.generator ω)) ^ 2)) :=
    (((radius e).sf.continuous.measurable.comp hm'.measurable).pow_const 2).ennreal_ofReal
  have hi := (integrable_withDensity_iff_integrable_smul' hg
    (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
    ((hm'.integrable_comp hh.aestronglyMeasurable).mpr hh)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (sq_nonneg _)] at hi
  have hR : Continuous (fun ω : ℝ × ℝ => D.sheet.fitted.R (nVec ω.1 ω.2)) :=
    D.sheet.fitted_smooth.R_C1.continuous.comp continuous_nVec
  have hj := (integrable_skyProb ((hR.pow 3).mul
    ((Continuous.pow hP 2).add (Continuous.pow hB 2))).continuousOn).norm
  refine (chargedReading_change hP hB).trans ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), D.area_integral ha hu hd hh,
    mul_comm _ 2, ← mul_assoc, ← integral_const_mul]
  refine integral_mono_ae hj (hi.const_mul (2*r^3)) ?_
  filter_upwards [D.radial] with ω hω
  let l := radius e (D.generator ω)
  have hl : 0 ≤ l := by dsimp only [l]; rw [radius_apply]; exact (Real.exp_pos _).le
  have hl' : l ≤ 2 := by
    have h := (Scalar.norm_value (radius e - 1) (D.generator ω)).trans hb.1
    simp only [Scalar.sub_apply, Scalar.one_apply, Real.norm_eq_abs] at h
    unfold l
    linarith only [(le_abs_self _).trans h]
  have hm₀ := (hm _ _ _ (D.direction ω)).trans (Real.le_norm_self _)
  rw [hω,Real.norm_of_nonneg (by dsimp only [l] at hl; positivity), smul_eq_mul]
  calc
    _ ≤ (r*l)^3 * ‖X.e.atPoint r (D.generator ω)‖ :=
      mul_le_mul_of_nonneg_left hm₀ (by positivity)
    _ = l * (r^3 * (l^2 * ‖X.e.atPoint r (D.generator ω)‖)) := by ring
    _ ≤ 2 * (r^3 * (l^2 * ‖X.e.atPoint r (D.generator ω)‖)) :=
      mul_le_mul_of_nonneg_right hl' (by positivity)
    _ = _ := by rw [← mul_assoc]

/-- The charged reading of a finite terminal sky differs from the
physical luminosity reading by at most the cubic incoming moment. -/
theorem Solves.charged_cut (h : X.Solves p a)
    {aC Q : ℝ} (ht : X.ChargedTerminal p aC Q)
    {u : ℝ → GaugeAt p} (hu : X.AlignedFamily p u) :
    ∀ᶠ t in atTop, ∃ A : ℝ × Fit.E3, Real.sqrt (‖A.2‖ ^ 2 + mCharged 0 Q aC ^ 2) ≤ A.1 ∧
      ‖A - X.physical (fun t => radiusAt (u t)) (fun t => skyAt (u t)) (1/3) t‖ ≤
        t ^ 3 * ∫ x, ‖X.e.atPoint t x‖ ∂skyMeasure := by
  let s := Sobolev.scale p
  obtain ⟨R,hR,hs⟩ := h.exterior
  obtain ⟨K,hK,hk⟩ := hu
  have htend := h.size_rate.const_mul K
  rw [mul_zero] at htend
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop 1,hk,ht K hK,
    htend.eventually (gt_mem_nhds zero_lt_one),h.physical_integrals u]
    with t hrt ht1 he hsht hl hq
  obtain ⟨hv,hd,hu',ha⟩ := he
  obtain ⟨S,P,B,_,hm,hP,hB,he,hbound⟩ := hsht _ hv hd hu' ha
  have hA := h.represents_cuts hR hs hrt
  obtain ⟨D,hD⟩ := hm.represents h (hR.trans_le hrt) hv hd hA
  have h1 : Aligned (u t) 1 := by
    rw [aligned_iff] at ha ⊢
    refine ha.trans (le_trans ?_ (le_of_lt hl))
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (show 0 ≤ X.size p t from norm_nonneg _) (Real.one_le_sqrt.mpr ht1)) hK.le
  have hc := chargedReading_cut hP hB (zero_lt_one.trans_le ht1) hv
    (h.unit_area (hR.trans_le hrt)) hd h1 he D hD
  have hm' := hq (1/3)
  rw [← hA.aspect] at hm'
  have obs := D.observation (h.unit_area (hR.trans_le hrt)) hv hd hm'
  rw [hD] at obs
  rw [obs.1,obs.2] at hc
  exact ⟨(SkyMomentum.energy (chargedReading S P B),SkyMomentum.dipole (chargedReading S P B)),
    hbound,hc⟩

/-- Comparison on the selected cuts, with one sequence of actual
charged readings converging to the limiting Bondi vector. -/
theorem Solves.charged_sequence (h : X.Solves p a)
    {aC Q : ℝ} (ht : X.ChargedTerminal p aC Q)
    {u : ℝ → GaugeAt p} (hu : X.AlignedFamily p u)
    {P : ℝ × Fit.E3}
    (hp : Tendsto (X.physical (fun t => radiusAt (u t)) (fun t => skyAt (u t)) (1/3))
      atTop (𝓝 P)) :
    ∃ (t : ℕ → ℝ) (A : ℕ → ℝ × Fit.E3), Tendsto t atTop atTop ∧ Tendsto A atTop (𝓝 P) ∧
      ∀ n, Real.sqrt (‖(A n).2‖ ^ 2 + mCharged 0 Q aC ^ 2) ≤ (A n).1 ∧
      ‖A n - X.physical (fun t => radiusAt (u t)) (fun t => skyAt (u t)) (1/3) (t n)‖ ≤
        t n ^ 3 * ∫ x, ‖X.e.atPoint (t n) x‖ ∂skyMeasure := by
  obtain ⟨t,htop,hdec⟩ := h.sparse_decay
  obtain ⟨N,hN⟩ := eventually_atTop.mp (htop.eventually (h.charged_cut ht hu))
  choose A ha using (fun n : ℕ => hN (n+N) (Nat.le_add_left N n))
  have hs : Tendsto (fun n : ℕ => n+N) atTop atTop :=
    tendsto_add_atTop_nat N
  refine ⟨_,A,htop.comp hs,(hp.comp (htop.comp hs)).congr_dist ?_,ha⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [dist_comm,dist_eq_norm]; exact (ha n).2) (hdec.comp hs)

/-- Theorem 17, invariant charged Bondi inequality under the
integrable end condition. No asymptotic Maxwell expansion is needed. -/
theorem Solves.charged_bondi (h : X.Solves p a)
    {aC Q : ℝ} (ht : X.ChargedTerminal p aC Q) :
    ∃ P : ℝ × Fit.E3, Real.sqrt (‖P.2‖ ^ 2 + mCharged 0 Q aC ^ 2) ≤ P.1 ∧
      Tendsto X.normalized atTop (𝓝 P) ∧
      (∃ e, X.AlignedFamily p e) ∧
      ∀ e, X.AlignedFamily p e → ∀ τ,
        Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
          atTop (𝓝 P) := by
  obtain ⟨P,hP,he⟩ := h.common_limit
  obtain ⟨e,hu⟩ := h.choose_aligned
  refine ⟨P,?_,hP,⟨e,hu⟩,he⟩
  obtain ⟨_,_,_,hA,hm⟩ := h.charged_sequence ht hu (he e hu _)
  exact le_of_tendsto_of_tendsto' (((hA.snd_nhds.norm.pow 2).add_const _).sqrt) hA.fst_nhds
    (fun n => (hm n).1)

end Fields

end NullPenrose.Uniformization.Bondi.Luminosity
