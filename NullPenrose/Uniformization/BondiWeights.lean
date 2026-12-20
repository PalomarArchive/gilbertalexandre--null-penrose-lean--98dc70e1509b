module

public import NullPenrose.Uniformization.AngularCharge
public import NullPenrose.Uniformization.BondiMoments

/-!
# The aligned Bondi four-momentum

On a cut we keep the luminosity aspect, excess Gauss curvature,
connection divergence and squared norm as integrable functions.
The weak estimates for the two differentiated terms and their
translation moments suffice for the angular comparison. For the
squared norm a single integral bound suffices. Uniformizing the
angular metric and applying the radial estimates then constructs
a luminosity end carrying the actual weighted charges.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

variable {α : Exponent} [S : FunctionScale α]

lemma IsCharge.unique {a f : Sph → ℝ} {F : Sph → Fit.E3} {P Q : ℝ × Fit.E3}
    (hP : IsCharge a F f P) (hQ : IsCharge a F f Q) : P = Q := by
  refine Prod.ext ?_ ?_
  · exact mul_left_cancel₀ (two_ne_zero' ℝ) (hP.time.eq.symm.trans hQ.time.eq)
  · have h := congrArg (fun v : Fit.E3 => (2:ℝ)⁻¹ • v)
      (hP.space.eq.symm.trans hQ.space.eq)
    simpa only [inv_smul_smul₀ (two_ne_zero' ℝ)] using h

/-- A single `L¹` estimate controls all four projections. -/
lemma lowModes_density {f : Sph → ℝ} (hf : Integrable f skyMeasure) :
    LowModes (density hf) (∫ x, ‖f x‖ ∂skyMeasure) := by
  have bound (u : Scalar) (hu : ∀ x, ‖u x‖ ≤ 1) :
      ‖density hf u‖ ≤ ∫ x, ‖f x‖ ∂skyMeasure := by
    rw [density_apply]
    refine norm_integral_le_of_norm_le hf.norm (.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu x)
  exact ⟨bound 1 (fun _ => by simp), fun i => bound (direction i) fun x => abs_coord_le x i⟩

/-- Data on the original generators. Here `k = K_h - 1`,
`div = div_h w` and `sq = |w|²_h`. -/
structure AngularData where
  z : Sph → ℝ
  k : Sph → ℝ
  div : Sph → ℝ
  sq : Sph → ℝ
  hz : Integrable z skyMeasure
  hk : Integrable k skyMeasure
  hd : Integrable div skyMeasure
  hs : Integrable sq skyMeasure
  hs_nonneg : ∀ x, 0 ≤ sq x

namespace AngularData

variable (X : AngularData)

def aspect (r τ : ℝ) (x : Sph) := X.z x + r * (X.k x + X.div x + τ * X.sq x)

lemma integrable_aspect (r τ : ℝ) : Integrable (X.aspect r τ) skyMeasure :=
  X.hz.add (((X.hk.add X.hd).add (X.hs.const_mul τ)).const_mul r)

def correction (τ : ℝ) : Dual := density X.hk + density X.hd + τ • density X.hs

lemma density_aspect (r τ : ℝ) :
    density (X.integrable_aspect r τ) = density X.hz + r • X.correction τ := by
  change density (X.hz.add (((X.hk.add X.hd).add (X.hs.const_mul τ)).const_mul r)) = _
  unfold correction
  rw [density_add X.hz (((X.hk.add X.hd).add (X.hs.const_mul τ)).const_mul r),
    density_const_mul ((X.hk.add X.hd).add (X.hs.const_mul τ)),
    density_add (X.hk.add X.hd) (X.hs.const_mul τ), density_add X.hk X.hd,
    density_const_mul X.hs]

def measured (r τ : ℝ) (e : E) := charges e (density (X.integrable_aspect r τ))

theorem isCharge (r τ : ℝ) (e : E) :
    IsCharge (fun x => Real.exp (e.1 x)) (fun x => CK.lift (changeSky e (pt x)))
      (X.aspect r τ) (X.measured r τ e) :=
  charges_density e _

lemma square_bound {b : ℝ} (h : (∫ x, X.sq x ∂skyMeasure) ≤ b) :
    ‖density X.hs‖ ≤ b ∧ LowModes (density X.hs) b := by
  have hb : (∫ x, ‖X.sq x‖ ∂skyMeasure) ≤ b := by
    simp only [Real.norm_of_nonneg (X.hs_nonneg _)]
    exact h
  exact ⟨(density_norm X.hs).trans hb, (lowModes_density X.hs).mono hb⟩

/-- Angular input before testing with the changed weights. The dual
norm does not impose an `L¹`-smallness condition on either derivative. -/
structure Estimates (C H W Z v : ℝ) : Prop where
  w_nonneg : 0 ≤ W
  aspect : ‖density X.hz‖ ≤ C * Z
  curvature : ‖density X.hk‖ ≤ C * H
  divergence : ‖density X.hd‖ ≤ C * W
  square : (∫ x, X.sq x ∂skyMeasure) ≤ C * W ^ 2
  k_low : LowModes (density X.hk) (C * H ^ 2)
  d_low : LowModes (density X.hd) (C * (|v| + H * W))

variable {X} {C H W Z v r : ℝ}

lemma Estimates.total {τ : ℝ} (h : X.Estimates C H W Z v) (hC : 0 < C) (hH : 0 ≤ H) :
    ‖X.correction τ‖ ≤ (1 + |τ|) * C * (H + W + W ^ 2) ∧
    LowModes (X.correction τ) ((1 + |τ|) * C * (H ^ 2 + |v| + H * W + W ^ 2)) := by
  obtain ⟨hs, hl⟩ := X.square_bound h.square
  have hw := h.w_nonneg
  constructor
  · have hm := (norm_add_le _ _).trans (add_le_add h.curvature h.divergence)
    have ht := (norm_add_le _ _).trans (add_le_add hm
      (show ‖τ • density X.hs‖ ≤ |τ| * (C * W ^ 2) from by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
    refine ht.trans ?_
    nlinarith [show 0 ≤ |τ| * C * H by positivity, show 0 ≤ |τ| * C * W by positivity,
      show 0 ≤ C * W ^ 2 by positivity]
  · refine ((h.k_low.add h.d_low).add (hl.smul τ)).mono ?_
    nlinarith [show 0 ≤ |τ| * C * H ^ 2 by positivity, show 0 ≤ |τ| * C * |v| by positivity,
      show 0 ≤ |τ| * C * H * W by positivity, show 0 ≤ C * W ^ 2 by positivity]

/-- Quantitative comparison before taking the radial limit. -/
theorem Estimates.error {τ K : ℝ} {e : E}
    (h : X.Estimates C H W Z v) (hC : 0 < C) (hH : 0 ≤ H)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (he : Aligned e (K * H)) :
    ‖X.measured r τ e - charges 0 (density X.hz)‖ ≤
      chargeFactor * K * ((1 + |τ|) * C) * H * (Z + r * (H + W + W ^ 2)) +
      chargeFactor * ((1 + |τ|) * C) * r * (H ^ 2 + |v| + H * W + W ^ 2) := by
  obtain ⟨ha, hb⟩ := h.total (τ := τ) hC hH
  have hZ : 0 ≤ Z := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h.aspect) hC
  have hz : ‖density X.hz‖ ≤ (1 + |τ|) * C * Z :=
    h.aspect.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hC.le (le_add_of_nonneg_right (abs_nonneg _))) hZ)
  unfold measured
  rw [density_aspect]
  refine (weight_replacement hr he hb _).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hz (mul_le_mul_of_nonneg_left ha hr))
      (mul_nonneg hK hH)) le_rfl) chargeFactor_pos.le).trans_eq ?_
  ring

end AngularData

/-- Choose the actual angular gauge on all sufficiently large cuts.
The threshold and the norm comparison constant are independent of
the cut. -/
theorem choose_sky (X : ProjectedMoments) (A : ℝ → M)
    (hA : ∀ᶠ r in atTop, Covariant (A r) ∧ ‖A r - round‖ ≤ X.H r) :
    ∃ K > 0, ∃ e : ℝ → E, ∀ᶠ r in atTop, Uniformizes (A r) (e r) ∧
      PositiveDiffeo (changeSky (e r)) ∧ ‖e r‖ ≤ K * X.H r ∧ Aligned (e r) (K * X.H r) := by
  obtain ⟨K, hK, h⟩ := aligned_inverse
  have ht : Tendsto A atTop (𝓝 round) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hA.mono fun _ ha => ha.2)
      (tendsto_of_sqrt_mul X.decayH)
  let P (r : ℝ) := Covariant (A r) ∧ ‖A r - round‖ ≤ X.H r ∧
    (Covariant (A r) → ∃ e : E, Uniformizes (A r) e ∧ PositiveDiffeo (changeSky e) ∧
      ‖e‖ ≤ K * ‖A r - round‖ ∧ Aligned e (K * ‖A r - round‖))
  have hex : ∀ r, P r → ∃ e : E, Uniformizes (A r) e ∧
      PositiveDiffeo (changeSky e) ∧ ‖e‖ ≤ K * X.H r ∧ Aligned e (K * X.H r) := by
    rintro r ⟨ha, hb, hc⟩
    obtain ⟨e, hu, hd, he, hw⟩ := hc ha
    have hm := mul_le_mul_of_nonneg_left hb hK.le
    exact ⟨e, hu, hd, he.trans hm, hw.mono hm⟩
  choose! e he using hex
  refine ⟨K, hK, e, ?_⟩
  filter_upwards [hA, ht.eventually h] with r hr h'
  exact he r ⟨hr.1, hr.2, h'⟩

/-- The simultaneous normalized and physical charges for a non-zonal
angular family. No assumption about convergence or the discrepancy of
these charges occurs in the hypotheses. -/
theorem aligned_luminosity (X : ProjectedMoments) (A : ℝ → M) (D : ℝ → AngularData)
    {C : ℝ} (hC : 0 < C)
    (hA : ∀ᶠ r in atTop, Covariant (A r) ∧ ‖A r - round‖ ≤ X.H r)
    (hD : ∀ᶠ r in atTop, (D r).Estimates C (X.H r) (X.W r) (X.Z r) (X.v r))
    (hX : ∀ᶠ r in atTop, IsCharge (fun _ => 1) (fun x => (x:Fit.E3))
      (D r).z (X.Ez r, X.Dz r))
    (τ : ℝ) :
    ∃ K > 0, ∃ e : ℝ → E, ∃ Y : LuminosityEnd, Y.Ez = X.Ez ∧ Y.Dz = X.Dz ∧
      (∀ r, IsCharge (fun x => Real.exp ((e r).1 x)) (fun x => CK.lift (changeSky (e r) (pt x)))
        ((D r).aspect r τ) (Y.En r, Y.Dv r)) ∧
      (∀ᶠ r in atTop, Uniformizes (A r) (e r) ∧ PositiveDiffeo (changeSky (e r)) ∧
        ‖e r‖ ≤ K * X.H r ∧ Aligned (e r) (K * X.H r)) ∧
      Tendsto Y.En atTop (𝓝 (limUnder atTop X.Ez)) ∧
      Tendsto Y.Dv atTop (𝓝 (limUnder atTop X.Dz)) := by
  obtain ⟨K, hK, e, he⟩ := choose_sky X A hA
  let P (r : ℝ) := (D r).measured r τ (e r)
  let C₁ := chargeFactor * K * ((1 + |τ|) * C)
  let C₂ := chargeFactor * ((1 + |τ|) * C)
  have hb : ∀ᶠ r in atTop,
      |(P r).1 - X.Ez r| ≤ chargeError C₁ C₂ X.H X.W X.Z X.v r ∧
      ‖(P r).2 - X.Dz r‖ ≤ chargeError C₁ C₂ X.H X.W X.Z X.v r := by
    filter_upwards [he, hA, hD, hX, eventually_ge_atTop (0:ℝ)] with r her ha hd hx hr
    have hH := (norm_nonneg _).trans ha.2
    have h : ‖P r - (X.Ez r, X.Dz r)‖ ≤ chargeError C₁ C₂ X.H X.W X.Z X.v r := by
      rw [hx.unique (charges_round (D r).hz)]
      exact hd.error hC hH hr hK.le her.2.2.2
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff, Real.norm_eq_abs] at h
    exact h
  let Y := moments X (fun r => (P r).1) (fun r => (P r).2) C₁ C₂ hb
  exact ⟨K, hK, e, Y, rfl, rfl, fun r => (D r).isCharge r τ (e r), he,
    Y.tendsto_En, Y.tendsto_Dv⟩

end

end NullPenrose.Uniformization.Bondi
