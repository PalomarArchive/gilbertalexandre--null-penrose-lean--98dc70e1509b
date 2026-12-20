module

public import NullPenrose.Potential.SphericalPotential

/-!
# Polar integrals on the sky and the Hölder gain `C⁰ → C^{0,1/2}` of the Green operator

The Green kernel `K(x, y) = ((x·y) x - y)/(1 - x·y)` of `SphereGreenOperator.greenOp` is, on the
unit sphere, the classical kernel `K(x, y) = 2(x - y)/|x - y|² - x` (`gK_eq`), weakly singular of
order `|x - y|⁻¹` (`norm_gK_le`). This module proves the first step of the Schauder bootstrap from
two elementary facts.

* **Polar integration** (`lintegral_dist`): for every sky point `x` and every measurable
  `g : ℝ → [0, ∞]`, `∫ g(|y - x|) dσ(y)/(4π) = ∫₀² (ρ/2) g(ρ) dρ` (Archimedes). It is proved at the
  north pole in spherical coordinates (Tonelli and the substitution `ρ = 2 sin(θ/2)`) and moved to
  every point by the sky rotations. `integral_dist_le` turns it into integrability and a bound
  for real integrands.
* **The inversion identity** (`norm_inv_sub_inv`): `|a/|a|² - b/|b|²| = |a - b|/(|a| |b|)`, which
  gives `|K(x, y) - K(x', y)| ≤ 2|x - x'|/(|x - y| |x' - y|) + |x - x'|` (`norm_gK_sub_le`).

Splitting the sky at `|y - x| = 2|x - x'|` gives `∫ |K(x, y) - K(x', y)| ≤ 14 |x - x'|^{1/2}`
(`integral_norm_gK_sub_le`), hence **`greenOp_holder`**: for every continuous source `f`,
`|G f(x) - G f(x')| ≤ 14 ‖f‖ |x - x'|^{1/2}` on the whole sky.

**Step 2, `C^{0,1/2} → C¹`** (`contDiffOn_greenE`): for a `1/2`-Hölder source `f` the degree-zero
extension `greenE f : x ↦ G f(x/|x|)` is `C¹` off the origin. The kernel is cut off smoothly at
scale `ε` (`Kc`, a smooth ambient kernel equal to `K` for `|z - y| ≥ ε`), so that
`greenC ε f = ∫ f(y) Kc(·, y)` is differentiable under the integral sign; `greenC ε 1` is
`a_ε z` on the sky (`greenC_one_sph`, by rotation symmetry, `|a_ε| ≤ ε²/4`), so subtracting
`f(z)` costs `O(ε²)`; the Hölder bound makes the remaining derivatives converge uniformly, at rate
`ε^{1/2}`, to the principal-value form `∫ (f(y) - f(z)) DK(z, y)` (`hasFDerivAt_greenE`).
-/

@[expose] public section

namespace NullPenrose.Potential.Schauder

noncomputable section

open Real MeasureTheory Set Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator
open scoped ENNReal

/-! ## 1. Geometry of the sky in `E3` -/

lemma dotE_eq_inner (x y : Fit.E3) : dotE x y = inner ℝ x y := by
  simp [dotE, PiLp.inner_apply, dotProduct, mul_comm]

lemma norm_sph (x : Sph) : ‖(x : Fit.E3)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2

lemma norm_sub_sq_sph (x y : Sph) : ‖(x : Fit.E3) - y‖ ^ 2 = 2 - 2 * dotE x y := by
  rw [norm_sub_sq_real, norm_sph, norm_sph, dotE_eq_inner]; ring

lemma one_sub_dotE (x y : Sph) : 1 - dotE x y = ‖(x : Fit.E3) - y‖ ^ 2 / 2 := by
  rw [norm_sub_sq_sph]; ring

lemma norm_sub_le_two (x y : Sph) : ‖(x : Fit.E3) - y‖ ≤ 2 := by
  calc ‖(x : Fit.E3) - y‖ ≤ ‖(x : Fit.E3)‖ + ‖(y : Fit.E3)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_sph, norm_sph]; norm_num

lemma sph_eq_of_norm_sub {x y : Sph} (h : ‖(x : Fit.E3) - y‖ = 0) : x = y :=
  Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h))

/-- **The classical form of the Green kernel**: `K(x, y) = 2(x - y)/|x - y|² - x` off the diagonal. -/
theorem gK_eq (x y : Sph) (hxy : (x : Fit.E3) ≠ y) :
    gK x y = (2 / ‖(x : Fit.E3) - y‖ ^ 2) • ((x : Fit.E3) - y) - (x : Fit.E3) := by
  have hn : ‖(x : Fit.E3) - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  have hs : 0 < ‖(x : Fit.E3) - y‖ ^ 2 := by positivity
  unfold gK
  have e : dotE x y = 1 - ‖(x : Fit.E3) - y‖ ^ 2 / 2 := by have := one_sub_dotE x y; linarith
  rw [e]
  set s := ‖(x : Fit.E3) - y‖ ^ 2
  have hs0 : s ≠ 0 := hs.ne'
  rw [show 1 - (1 - s / 2) = s / 2 by ring]
  match_scalars <;> field_simp

/-- `|K(x, y)|² = 4/|x - y|² - 1` off the diagonal. -/
lemma norm_gK_sq (x y : Sph) (hxy : (x : Fit.E3) ≠ y) :
    ‖gK x y‖ ^ 2 = 4 / ‖(x : Fit.E3) - y‖ ^ 2 - 1 := by
  have hn : ‖(x : Fit.E3) - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)
  rw [gK_eq x y hxy, norm_sub_sq_real, norm_smul, mul_pow, norm_sph, inner_smul_left]
  have hi : inner ℝ ((x : Fit.E3) - y) (x : Fit.E3) = ‖(x : Fit.E3) - y‖ ^ 2 / 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sph, ← dotE_eq_inner, dotE_comm,
      ← one_sub_dotE]
    ring
  rw [hi, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [RCLike.conj_to_real]
  field_simp
  ring

/-- **The weak singularity**: `|K(x, y)| ≤ 2/|x - y|` (both sides `0` on the diagonal). -/
theorem norm_gK_le (x y : Sph) : ‖gK x y‖ ≤ 2 / ‖(x : Fit.E3) - y‖ := by
  by_cases hxy : (x : Fit.E3) = y
  · have h0 : gK x y = 0 := by
      unfold gK
      rw [← hxy, dotE_sph x, sub_self, inv_zero, zero_smul]
    rw [h0, norm_zero, hxy, sub_self, norm_zero, div_zero]
  · have hn : 0 < ‖(x : Fit.E3) - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have h := norm_gK_sq x y hxy
    have hsq : ‖gK x y‖ ^ 2 ≤ (2 / ‖(x : Fit.E3) - y‖) ^ 2 := by
      rw [h, div_pow]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- **The inversion identity** `|a/|a|² - b/|b|²| = |a - b|/(|a| |b|)`. -/
theorem norm_inv_sub_inv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(‖a‖ ^ 2)⁻¹ • a - (‖b‖ ^ 2)⁻¹ • b‖ = ‖a - b‖ / (‖a‖ * ‖b‖) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have h1 : ‖(‖a‖ ^ 2)⁻¹ • a - (‖b‖ ^ 2)⁻¹ • b‖ ^ 2 = (‖a - b‖ / (‖a‖ * ‖b‖)) ^ 2 := by
    rw [div_pow, mul_pow, norm_sub_sq_real ((‖a‖ ^ 2)⁻¹ • a), norm_sub_sq_real a b, norm_smul,
      norm_smul, inner_smul_left,
      inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity)]
    simp only [RCLike.conj_to_real]
    field_simp
    ring
  have h0 : 0 ≤ ‖a - b‖ / (‖a‖ * ‖b‖) := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) h0).1 h1

/-- **The kernel difference**:
`|K(x, y) - K(x', y)| ≤ 2|x - x'|/(|x - y| |x' - y|) + |x - x'|` off both diagonals. -/
theorem norm_gK_sub_le (x x' y : Sph) (h1 : (x : Fit.E3) ≠ y) (h2 : (x' : Fit.E3) ≠ y) :
    ‖gK x y - gK x' y‖ ≤
      2 * ‖(x : Fit.E3) - x'‖ / (‖(x : Fit.E3) - y‖ * ‖(x' : Fit.E3) - y‖) +
        ‖(x : Fit.E3) - x'‖ := by
  rw [gK_eq x y h1, gK_eq x' y h2]
  have e : (2 / ‖(x : Fit.E3) - y‖ ^ 2) • ((x : Fit.E3) - y) - (x : Fit.E3) -
      ((2 / ‖(x' : Fit.E3) - y‖ ^ 2) • ((x' : Fit.E3) - y) - (x' : Fit.E3)) =
      (2 : ℝ) • ((‖(x : Fit.E3) - y‖ ^ 2)⁻¹ • ((x : Fit.E3) - y) -
        (‖(x' : Fit.E3) - y‖ ^ 2)⁻¹ • ((x' : Fit.E3) - y)) - ((x : Fit.E3) - x') := by
    simp only [div_eq_mul_inv, mul_smul, smul_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_inv_sub_inv (sub_ne_zero.2 h1) (sub_ne_zero.2 h2),
    show (x : Fit.E3) - y - ((x' : Fit.E3) - y) = (x : Fit.E3) - x' by abel, Real.norm_two]
  rw [mul_div_assoc]

/-! ## 2. Polar integration on the sky -/

lemma norm_skyPt_sub_north (ω : ℝ × ℝ) :
    ‖((skyPt ω : Sph) : Fit.E3) - north‖ ^ 2 = 2 - 2 * cos ω.1 := by
  rw [norm_sub_sq_sph, dotE_comm, dotE_north]

lemma norm_skyPt_sub_north_eq {ω : ℝ × ℝ} (hθ : ω.1 ∈ Icc 0 π) :
    ‖((skyPt ω : Sph) : Fit.E3) - north‖ = 2 * sin (ω.1 / 2) := by
  have hs : 0 ≤ sin (ω.1 / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])
  have h2 : (2 * sin (ω.1 / 2)) ^ 2 = 2 - 2 * cos ω.1 := by
    have h1 := cos_two_mul (ω.1 / 2)
    rw [show 2 * (ω.1 / 2) = ω.1 by ring] at h1
    have h3 := sin_sq_add_cos_sq (ω.1 / 2)
    nlinarith
  rw [← norm_skyPt_sub_north] at h2
  exact ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h2.symm)

lemma measurable_norm_sub (x : Fit.E3) : Measurable fun y : Sph => ‖(y : Fit.E3) - x‖ :=
  (continuous_norm.comp (continuous_subtype_val.sub continuous_const)).measurable

/-- The polar formula at the north pole, in the colatitude. -/
lemma lintegral_north (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g ‖(y : Fit.E3) - north‖ ∂skyMeasure =
      ∫⁻ θ in Icc 0 π, ENNReal.ofReal (sin θ / 2) * g (2 * sin (θ / 2)) := by
  rw [skyMeasure, lintegral_map (f := fun y : Sph => g ‖(y : Fit.E3) - north‖)
      (hg.comp (measurable_norm_sub _)) continuous_skyPt.measurable,
    skyProb, lintegral_withDensity_eq_lintegral_mul _ measurable_skyDens.coe_nnreal_ennreal
      (g := fun ω : ℝ × ℝ => g ‖((skyPt ω : Sph) : Fit.E3) - north‖)
      (hg.comp ((measurable_norm_sub _).comp continuous_skyPt.measurable))]
  have e1 : ∫⁻ ω, ((fun p => (skyDens p : ℝ≥0∞)) *
        fun ω => g ‖((skyPt ω : Sph) : Fit.E3) - north‖) ω ∂(volume.restrict skyDomain) =
      ∫⁻ ω in skyDomain, ENNReal.ofReal (sin ω.1 / (4 * π)) * g (2 * sin (ω.1 / 2)) := by
    refine setLIntegral_congr_fun measurableSet_skyDomain fun ω hω => ?_
    simp only [Pi.mul_apply]
    rw [norm_skyPt_sub_north_eq hω.1]
    rfl
  rw [e1, skyDomain, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hf : Measurable fun θ : ℝ => ENNReal.ofReal (sin θ / (4 * π)) * g (2 * sin (θ / 2)) := by
    refine (ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hg.comp (by fun_prop))
  have e2 := lintegral_prod_mul (μ := volume.restrict (Icc 0 π))
    (ν := volume.restrict (Icc 0 (2 * π))) hf.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [mul_one] at e2
  rw [e2, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, one_mul, ← lintegral_mul_const _ hf]
  refine lintegral_congr fun θ => ?_
  rw [mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith [Real.pi_pos] : (0:ℝ) ≤ 2 * π - 0)]
  congr 2
  field_simp
  ring

/-- The substitution `ρ = 2 sin(θ/2)`. -/
lemma lintegral_theta_eq (g : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Icc 0 π, ENNReal.ofReal (sin θ / 2) * g (2 * sin (θ / 2)) =
      ∫⁻ ρ in Icc 0 2, ENNReal.ofReal (ρ / 2) * g ρ := by
  set F : ℝ → ℝ := fun θ => 2 * sin (θ / 2)
  have hderiv : ∀ θ ∈ Icc 0 π, HasDerivWithinAt F (cos (θ / 2)) (Icc 0 π) θ := fun θ _ => by
    have h := ((Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)).const_mul 2
    refine (h.congr_deriv ?_).hasDerivWithinAt
    ring
  have hinj : InjOn F (Icc 0 π) := fun a ha b hb hab => by
    have h1 : sin (a / 2) = sin (b / 2) := by simp only [F] at hab; linarith
    have ha' : a / 2 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [ha.1, Real.pi_pos], by
      linarith [ha.2]⟩
    have hb' : b / 2 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hb.1, Real.pi_pos], by
      linarith [hb.2]⟩
    have := Real.strictMonoOn_sin.injOn ha' hb' h1
    linarith
  have himg : F '' Icc 0 π = Icc 0 2 := by
    apply Subset.antisymm
    · rintro _ ⟨θ, hθ, rfl⟩
      have h0 : 0 ≤ sin (θ / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [hθ.2, Real.pi_pos])
      exact ⟨by simp only [F]; linarith, by simp only [F]; linarith [sin_le_one (θ / 2)]⟩
    · have h := intermediate_value_Icc Real.pi_pos.le
        ((continuous_const.mul (continuous_sin.comp (continuous_id.div_const 2))).continuousOn
          (s := Icc 0 π) (f := F))
      have e0 : F 0 = 0 := by simp [F]
      have eπ : F π = 2 := by simp [F]
      rwa [e0, eπ] at h
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv hinj
    (fun ρ => ENNReal.ofReal (ρ / 2) * g ρ)
  rw [himg] at key
  rw [key]
  refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  have hc : 0 ≤ cos (θ / 2) := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos],
    by linarith [hθ.2]⟩
  rw [abs_of_nonneg hc, ← mul_assoc, ← ENNReal.ofReal_mul hc]
  congr 2
  have := sin_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at this
  simp only [F]
  rw [this]; ring

/-- **Polar integration on the sky** (Archimedes): for every sky point `x` and every measurable
`g : ℝ → [0, ∞]`, `∫ g(|y - x|) dσ(y)/(4π) = ∫₀² (ρ/2) g(ρ) dρ`. -/
theorem lintegral_dist (x : Sph) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g ‖(y : Fit.E3) - x‖ ∂skyMeasure = ∫⁻ ρ in Icc 0 2, ENNReal.ofReal (ρ / 2) * g ρ := by
  obtain ⟨T, rfl⟩ := exists_skyRot x
  rw [← T.hmp.lintegral_comp_emb T.measurableEmbedding_map
    (fun y : Sph => g ‖(y : Fit.E3) - (T.map north : Fit.E3)‖)]
  have e : ∀ y : Sph, ‖((T.map y : Sph) : Fit.E3) - (T.map north : Fit.E3)‖ =
      ‖(y : Fit.E3) - north‖ := fun y => by
    rw [SkyRot.map_coe, SkyRot.map_coe, ← map_sub, norm_liftE T.hdot]
  simp only [e]
  rw [lintegral_north g hg, lintegral_theta_eq]

/-- **Real polar bound**: if `0 ≤ g` and `ρ g(ρ) ≤ h(ρ)` on `[0, 2]` with `h` integrable, then
`y ↦ g(|y - x|)` is integrable on the sky with `∫ g(|y - x|) ≤ ½ ∫₀² h`. -/
theorem integral_dist_le (x : Sph) {g h : ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ ρ, 0 ≤ ρ → 0 ≤ g ρ)
    (hgh : ∀ ρ ∈ Icc (0:ℝ) 2, ρ * g ρ ≤ h ρ) (hh : IntegrableOn h (Icc 0 2)) :
    Integrable (fun y : Sph => g ‖(y : Fit.E3) - x‖) skyMeasure ∧
      ∫ y, g ‖(y : Fit.E3) - x‖ ∂skyMeasure ≤ (∫ ρ in Icc (0:ℝ) 2, h ρ) / 2 := by
  have hmeas : Measurable fun y : Sph => g ‖(y : Fit.E3) - x‖ := hg.comp (measurable_norm_sub _)
  have hl := lintegral_dist x (fun ρ => ENNReal.ofReal (g ρ)) (ENNReal.measurable_ofReal.comp hg)
  have hh2 : IntegrableOn (fun ρ => h ρ / 2) (Icc 0 2) := hh.div_const 2
  have hh0 : ∀ ρ ∈ Icc (0:ℝ) 2, 0 ≤ h ρ := fun ρ hρ =>
    le_trans (mul_nonneg hρ.1 (hg0 ρ hρ.1)) (hgh ρ hρ)
  have hle : ∫⁻ ρ in Icc 0 2, ENNReal.ofReal (ρ / 2) * ENNReal.ofReal (g ρ) ≤
      ∫⁻ ρ in Icc 0 2, ENNReal.ofReal (h ρ / 2) := by
    refine setLIntegral_mono' measurableSet_Icc fun ρ hρ => ?_
    rw [← ENNReal.ofReal_mul (by linarith [hρ.1])]
    exact ENNReal.ofReal_le_ofReal (by linarith [hgh ρ hρ])
  have hR : ∫⁻ ρ in Icc 0 2, ENNReal.ofReal (h ρ / 2) =
      ENNReal.ofReal (∫ ρ in Icc (0:ℝ) 2, h ρ / 2) :=
    (ofReal_integral_eq_lintegral_ofReal hh2
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun ρ hρ => by
        simp only [Pi.zero_apply]; linarith [hh0 ρ hρ]))).symm
  have hbound : ∫⁻ y, ENNReal.ofReal (g ‖(y : Fit.E3) - x‖) ∂skyMeasure ≤
      ENNReal.ofReal (∫ ρ in Icc (0:ℝ) 2, h ρ / 2) := by
    rw [hl]; exact hle.trans hR.le
  have hint : Integrable (fun y : Sph => g ‖(y : Fit.E3) - x‖) skyMeasure := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have e : ∀ y : Sph, ‖g ‖(y : Fit.E3) - x‖‖ₑ = ENNReal.ofReal (g ‖(y : Fit.E3) - x‖) :=
      fun y => Real.eNorm_eq_ofReal (hg0 _ (norm_nonneg _))
    simp only [e]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y => hg0 _ (norm_nonneg _))
    hmeas.aestronglyMeasurable]
  have hpos : 0 ≤ ∫ ρ in Icc (0:ℝ) 2, h ρ / 2 :=
    setIntegral_nonneg measurableSet_Icc fun ρ hρ => by linarith [hh0 ρ hρ]
  calc (∫⁻ y, ENNReal.ofReal (g ‖(y : Fit.E3) - x‖) ∂skyMeasure).toReal
      ≤ (ENNReal.ofReal (∫ ρ in Icc (0:ℝ) 2, h ρ / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = (∫ ρ in Icc (0:ℝ) 2, h ρ) / 2 := by
        rw [ENNReal.toReal_ofReal hpos, integral_div]

/-! ### Caps and their complements -/

lemma integral_Icc_indicator_Icc_le {R : ℝ} (hR : 0 ≤ R) {m : ℝ → ℝ}
    (hm0 : ∀ ρ ∈ Icc 0 R, 0 ≤ m ρ) (hm : IntegrableOn m (Icc 0 R)) :
    ∫ ρ in Icc (0:ℝ) 2, indicator (Icc 0 R) m ρ ≤ ∫ ρ in (0:ℝ)..R, m ρ := by
  rw [setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hR,
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set hm ((ae_restrict_iff' measurableSet_Icc).2
    (Eventually.of_forall hm0)) (Eventually.of_forall fun ρ hρ => hρ.2)

lemma Icc_inter_Ioi {R : ℝ} (hR : 0 ≤ R) : Icc (0:ℝ) 2 ∩ Ioi R = Ioc R 2 := by
  ext ρ
  simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1⟩

/-- **Polar bound on a cap** `{|y - x| ≤ R}`. -/
theorem integral_cap_le (x : Sph) {R : ℝ} (hR : 0 ≤ R) {k m : ℝ → ℝ} (hk : Measurable k)
    (hk0 : ∀ ρ, 0 ≤ ρ → 0 ≤ k ρ) (hkm : ∀ ρ ∈ Icc 0 R, ρ * k ρ ≤ m ρ)
    (hm : IntegrableOn m (Icc 0 R)) :
    Integrable (fun y : Sph => indicator (Iic R) k ‖(y : Fit.E3) - x‖) skyMeasure ∧
      ∫ y, indicator (Iic R) k ‖(y : Fit.E3) - x‖ ∂skyMeasure ≤ (∫ ρ in (0:ℝ)..R, m ρ) / 2 := by
  have hm0 : ∀ ρ ∈ Icc 0 R, 0 ≤ m ρ := fun ρ hρ =>
    (mul_nonneg hρ.1 (hk0 ρ hρ.1)).trans (hkm ρ hρ)
  have hint : IntegrableOn (indicator (Icc 0 R) m) (Icc 0 2) :=
    (integrableOn_indicator_iff measurableSet_Icc.nullMeasurableSet).2
      (hm.mono_set inter_subset_left)
  obtain ⟨h1, h2⟩ := integral_dist_le x (g := indicator (Iic R) k) (h := indicator (Icc 0 R) m)
    (hk.indicator measurableSet_Iic) (fun ρ hρ => by
      by_cases h : ρ ∈ Iic R
      · rw [indicator_of_mem h]; exact hk0 ρ hρ
      · rw [indicator_of_notMem h])
    (fun ρ hρ => by
      by_cases h : ρ ≤ R
      · rw [indicator_of_mem (show ρ ∈ Iic R from h),
          indicator_of_mem (show ρ ∈ Icc 0 R from ⟨hρ.1, h⟩)]
        exact hkm ρ ⟨hρ.1, h⟩
      · rw [indicator_of_notMem (show ρ ∉ Iic R from h),
          indicator_of_notMem (fun h' : ρ ∈ Icc 0 R => h h'.2), mul_zero])
    hint
  exact ⟨h1, h2.trans (div_le_div_of_nonneg_right
    (integral_Icc_indicator_Icc_le hR hm0 hm) (by norm_num))⟩

/-- **Polar bound off a cap** `{|y - x| > R}`. -/
theorem integral_far_le (x : Sph) {R : ℝ} (hR : 0 ≤ R) (hR2 : R ≤ 2) {k m : ℝ → ℝ}
    (hk : Measurable k) (hk0 : ∀ ρ, 0 ≤ ρ → 0 ≤ k ρ) (hkm : ∀ ρ ∈ Ioc R 2, ρ * k ρ ≤ m ρ)
    (hm : IntegrableOn m (Ioc R 2)) :
    Integrable (fun y : Sph => indicator (Ioi R) k ‖(y : Fit.E3) - x‖) skyMeasure ∧
      ∫ y, indicator (Ioi R) k ‖(y : Fit.E3) - x‖ ∂skyMeasure ≤ (∫ ρ in R..2, m ρ) / 2 := by
  have hint : IntegrableOn (indicator (Ioi R) m) (Icc 0 2) := by
    refine (integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet).2 ?_
    rw [inter_comm, Icc_inter_Ioi hR]; exact hm
  obtain ⟨h1, h2⟩ := integral_dist_le x (g := indicator (Ioi R) k) (h := indicator (Ioi R) m)
    (hk.indicator measurableSet_Ioi) (fun ρ hρ => by
      by_cases h : ρ ∈ Ioi R
      · rw [indicator_of_mem h]; exact hk0 ρ hρ
      · rw [indicator_of_notMem h])
    (fun ρ hρ => by
      by_cases h : R < ρ
      · rw [indicator_of_mem (show ρ ∈ Ioi R from h), indicator_of_mem (show ρ ∈ Ioi R from h)]
        exact hkm ρ ⟨h, hρ.2⟩
      · rw [indicator_of_notMem (show ρ ∉ Ioi R from h),
          indicator_of_notMem (show ρ ∉ Ioi R from h), mul_zero])
    hint
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [setIntegral_indicator measurableSet_Ioi, Icc_inter_Ioi hR,
    intervalIntegral.integral_of_le hR2]

/-- `∫_{|y - x| ≤ R} |y - x|⁻¹ ≤ R/2`. -/
theorem integral_cap_inv (x : Sph) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun y : Sph => indicator (Iic R) (fun ρ => ρ⁻¹) ‖(y : Fit.E3) - x‖)
      skyMeasure ∧
      ∫ y, indicator (Iic R) (fun ρ => ρ⁻¹) ‖(y : Fit.E3) - x‖ ∂skyMeasure ≤ R / 2 := by
  obtain ⟨h1, h2⟩ := integral_cap_le x hR (k := fun ρ => ρ⁻¹) (m := fun _ => 1) measurable_inv
    (fun ρ hρ => inv_nonneg.2 hρ) (fun ρ _ => by
      rcases eq_or_ne ρ 0 with h | h
      · rw [h]; norm_num
      · rw [mul_inv_cancel₀ h])
    (integrableOn_const (by simp))
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  simp

/-- `∫_{|y - x| > R} |y - x|⁻² ≤ ½ log(2/R)`. -/
theorem integral_far_inv_sq (x : Sph) {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) :
    Integrable (fun y : Sph => indicator (Ioi R) (fun ρ => (ρ ^ 2)⁻¹) ‖(y : Fit.E3) - x‖)
      skyMeasure ∧
      ∫ y, indicator (Ioi R) (fun ρ => (ρ ^ 2)⁻¹) ‖(y : Fit.E3) - x‖ ∂skyMeasure ≤
        Real.log (2 / R) / 2 := by
  have hc : ContinuousOn (fun ρ : ℝ => ρ⁻¹) (Icc R 2) :=
    continuousOn_inv₀.mono fun ρ hρ => (lt_of_lt_of_le hR hρ.1).ne'
  obtain ⟨h1, h2⟩ := integral_far_le x hR.le hR2 (k := fun ρ => (ρ ^ 2)⁻¹) (m := fun ρ => ρ⁻¹)
    (by fun_prop) (fun ρ _ => by positivity) (fun ρ hρ => by
      have : ρ ≠ 0 := (lt_trans hR hρ.1).ne'
      rw [le_iff_eq_or_lt]; left; field_simp)
    ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [integral_inv_of_pos hR (by norm_num)]

/-- `∫_{|y - x| ≤ R} |y - x|^{-3/2} ≤ √R`. -/
theorem integral_cap_pow (x : Sph) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun y : Sph => indicator (Iic R) (fun ρ => (ρ * Real.sqrt ρ)⁻¹)
      ‖(y : Fit.E3) - x‖) skyMeasure ∧
      ∫ y, indicator (Iic R) (fun ρ => (ρ * Real.sqrt ρ)⁻¹) ‖(y : Fit.E3) - x‖ ∂skyMeasure ≤
        Real.sqrt R := by
  have hm : IntegrableOn (fun ρ : ℝ => ρ ^ (-(1 / 2 : ℝ))) (Icc 0 R) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  obtain ⟨h1, h2⟩ := integral_cap_le x hR (k := fun ρ => (ρ * Real.sqrt ρ)⁻¹)
    (m := fun ρ => ρ ^ (-(1 / 2 : ℝ))) (by fun_prop) (fun ρ hρ => by positivity)
    (fun ρ hρ => by
      rcases eq_or_lt_of_le hρ.1 with h | h
      · rw [← h, zero_mul, Real.zero_rpow (by norm_num)]
      · have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 h
        rw [Real.rpow_neg hρ.1, ← Real.sqrt_eq_rpow, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ h.ne', one_mul])
    hm
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
    Real.sqrt_eq_rpow]
  norm_num
  ring

/-- The area of a cap: `σ{|y - x| ≤ R}/(4π) ≤ R²/4`. -/
theorem integral_cap_one (x : Sph) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun y : Sph => indicator (Iic R) (fun _ => (1 : ℝ)) ‖(y : Fit.E3) - x‖)
      skyMeasure ∧
      ∫ y, indicator (Iic R) (fun _ => (1 : ℝ)) ‖(y : Fit.E3) - x‖ ∂skyMeasure ≤ R ^ 2 / 4 := by
  obtain ⟨h1, h2⟩ := integral_cap_le x hR (k := fun _ => (1 : ℝ)) (m := fun ρ => ρ)
    measurable_const (fun _ _ => zero_le_one) (fun ρ _ => by rw [mul_one])
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [integral_id]; ring

/-! ## 3. The Hölder gain `C⁰ → C^{0,1/2}` -/

/-- A sky map is `1/2`-Hölder with constant `H`. -/
def HolderHalf {E : Type*} [SeminormedAddCommGroup E] (g : Sph → E) (H : ℝ) : Prop :=
  ∀ x x' : Sph, ‖g x - g x'‖ ≤ H * Real.sqrt ‖(x : Fit.E3) - x'‖

lemma inv_nonneg_indicator {ρ : ℝ} (s : Set ℝ) (k : ℝ → ℝ) (hk : 0 ≤ k ρ) :
    0 ≤ indicator s k ρ := by
  by_cases h : ρ ∈ s
  · rw [indicator_of_mem h]; exact hk
  · rw [indicator_of_notMem h]

/-- `6r + 2r log(1/r) ≤ 14 √r` for `0 < r ≤ 1/2`. -/
lemma six_r_add_log_le {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2) :
    6 * r + 2 * r * Real.log (1 / r) ≤ 14 * Real.sqrt r := by
  set s := Real.sqrt r with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hr0
  have hrs : r = s ^ 2 := (Real.sq_sqrt hr0.le).symm
  have hs1 : s ≤ 1 := by
    rw [hs, Real.sqrt_le_one]; linarith
  have hlog : Real.log (1 / r) ≤ 2 * (1 / s - 1) := by
    rw [hrs, show 1 / s ^ 2 = (1 / s) ^ 2 by ring, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / s by positivity)
    push_cast; linarith
  have h1 : 2 * r * Real.log (1 / r) ≤ 4 * s := by
    calc 2 * r * Real.log (1 / r) ≤ 2 * r * (2 * (1 / s - 1)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * s - 4 * s ^ 2 := by rw [hrs]; field_simp; ring
      _ ≤ 4 * s := by nlinarith
  have h2 : r ≤ s := by rw [hrs]; nlinarith
  linarith

/-- **The kernel estimate of the Hölder gain**: `∫ |K(x, y) - K(x', y)| ≤ 14 |x - x'|^{1/2}`. -/
theorem integral_norm_gK_sub_le (x x' : Sph) :
    Integrable (fun y : Sph => ‖gK x y - gK x' y‖) skyMeasure ∧
      ∫ y, ‖gK x y - gK x' y‖ ∂skyMeasure ≤ 14 * Real.sqrt ‖(x : Fit.E3) - x'‖ := by
  have hint : Integrable (fun y : Sph => ‖gK x y - gK x' y‖) skyMeasure :=
    ((integrable_gK x).sub (integrable_gK x')).norm
  refine ⟨hint, ?_⟩
  set r := ‖(x : Fit.E3) - x'‖ with hr_def
  rcases le_or_gt r (1 / 2) with hr | hr
  · rcases eq_or_lt_of_le (norm_nonneg ((x : Fit.E3) - x')) with h0 | h0
    · have hxx : x = x' := sph_eq_of_norm_sub h0.symm
      subst hxx
      simp
    · -- the near/far splitting at `|y - x| = 2r`
      have hr0 : 0 < r := h0
      obtain ⟨iA, hA⟩ := integral_cap_inv x (R := 2 * r) (by positivity)
      obtain ⟨iB, hB⟩ := integral_cap_inv x' (R := 3 * r) (by positivity)
      obtain ⟨iC, hC⟩ := integral_far_inv_sq x (R := 2 * r) (by positivity) (by linarith)
      set A : Sph → ℝ := fun y => indicator (Iic (2 * r)) (fun ρ => ρ⁻¹) ‖(y : Fit.E3) - x‖
      set B : Sph → ℝ := fun y => indicator (Iic (3 * r)) (fun ρ => ρ⁻¹) ‖(y : Fit.E3) - x'‖
      set C : Sph → ℝ := fun y =>
        indicator (Ioi (2 * r)) (fun ρ => (ρ ^ 2)⁻¹) ‖(y : Fit.E3) - x‖
      have hA0 : ∀ y, 0 ≤ A y := fun y =>
        inv_nonneg_indicator _ _ (inv_nonneg.2 (norm_nonneg _))
      have hB0 : ∀ y, 0 ≤ B y := fun y =>
        inv_nonneg_indicator _ _ (inv_nonneg.2 (norm_nonneg _))
      have hC0 : ∀ y, 0 ≤ C y := fun y =>
        inv_nonneg_indicator _ _ (by positivity)
      have hpt : ∀ y : Sph, ‖gK x y - gK x' y‖ ≤ 2 * A y + 2 * B y + (4 * r * C y + r) := by
        intro y
        by_cases hy : ‖(y : Fit.E3) - x‖ ≤ 2 * r
        · have hy' : ‖(y : Fit.E3) - x'‖ ≤ 3 * r := by
            calc ‖(y : Fit.E3) - x'‖ = ‖((y : Fit.E3) - x) + ((x : Fit.E3) - x')‖ := by
                  congr 1; abel
              _ ≤ ‖(y : Fit.E3) - x‖ + ‖(x : Fit.E3) - x'‖ := norm_add_le _ _
              _ ≤ 3 * r := by rw [← hr_def]; linarith
          have eA : A y = ‖(y : Fit.E3) - x‖⁻¹ := indicator_of_mem (show _ ∈ Iic (2 * r) from hy) _
          have eB : B y = ‖(y : Fit.E3) - x'‖⁻¹ :=
            indicator_of_mem (show _ ∈ Iic (3 * r) from hy') _
          have k1 := norm_gK_le x y
          have k2 := norm_gK_le x' y
          rw [norm_sub_rev] at k1 k2
          have : 0 ≤ 4 * r * C y + r := by have := hC0 y; positivity
          calc ‖gK x y - gK x' y‖ ≤ ‖gK x y‖ + ‖gK x' y‖ := norm_sub_le _ _
            _ ≤ 2 / ‖(y : Fit.E3) - x‖ + 2 / ‖(y : Fit.E3) - x'‖ := add_le_add k1 k2
            _ = 2 * A y + 2 * B y := by rw [eA, eB, div_eq_mul_inv, div_eq_mul_inv]
            _ ≤ 2 * A y + 2 * B y + (4 * r * C y + r) := by linarith
        · push Not at hy
          have hρ : 0 < ‖(y : Fit.E3) - x‖ := lt_trans (by positivity) hy
          have hρ' : ‖(y : Fit.E3) - x‖ / 2 < ‖(y : Fit.E3) - x'‖ := by
            have : ‖(y : Fit.E3) - x‖ ≤ ‖(y : Fit.E3) - x'‖ + ‖(x' : Fit.E3) - x‖ := by
              calc ‖(y : Fit.E3) - x‖ = ‖((y : Fit.E3) - x') + ((x' : Fit.E3) - x)‖ := by
                    congr 1; abel
                _ ≤ _ := norm_add_le _ _
            rw [norm_sub_rev (x' : Fit.E3), ← hr_def] at this
            linarith
          have hρ'0 : 0 < ‖(y : Fit.E3) - x'‖ := lt_trans (by positivity) hρ'
          have h1 : (x : Fit.E3) ≠ y := fun h => by rw [h, sub_self, norm_zero] at hρ; exact lt_irrefl _ hρ
          have h2 : (x' : Fit.E3) ≠ y := fun h => by
            rw [h, sub_self, norm_zero] at hρ'0; exact lt_irrefl _ hρ'0
          have k := norm_gK_sub_le x x' y h1 h2
          rw [norm_sub_rev (x : Fit.E3) y, norm_sub_rev (x' : Fit.E3) y, ← hr_def] at k
          have eC : C y = (‖(y : Fit.E3) - x‖ ^ 2)⁻¹ :=
            indicator_of_mem (show _ ∈ Ioi (2 * r) from hy) _
          have hfrac : 2 * r / (‖(y : Fit.E3) - x‖ * ‖(y : Fit.E3) - x'‖) ≤
              4 * r * (‖(y : Fit.E3) - x‖ ^ 2)⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            have : (‖(y : Fit.E3) - x‖ ^ 2)⁻¹ * ‖(y : Fit.E3) - x‖ = ‖(y : Fit.E3) - x‖⁻¹ := by
              field_simp
            calc 2 * r ≤ 4 * r * ((‖(y : Fit.E3) - x‖ ^ 2)⁻¹ *
                  (‖(y : Fit.E3) - x‖ * (‖(y : Fit.E3) - x‖ / 2))) := by
                  rw [le_iff_eq_or_lt]; left; field_simp; norm_num
              _ ≤ 4 * r * ((‖(y : Fit.E3) - x‖ ^ 2)⁻¹ *
                  (‖(y : Fit.E3) - x‖ * ‖(y : Fit.E3) - x'‖)) := by
                  gcongr
              _ = _ := by ring
          rw [eC]
          linarith [hA0 y, hB0 y]
      have iA2 : Integrable (fun y => 2 * A y) skyMeasure := iA.const_mul 2
      have iB2 : Integrable (fun y => 2 * B y) skyMeasure := iB.const_mul 2
      have iC2 : Integrable (fun y => 4 * r * C y + r) skyMeasure :=
        (iC.const_mul (4 * r)).add (integrable_const r)
      have isum : Integrable (fun y => 2 * A y + 2 * B y + (4 * r * C y + r)) skyMeasure :=
        (iA2.add iB2).add iC2
      have hle := integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) isum
        (Eventually.of_forall hpt)
      have e : ∫ y, (2 * A y + 2 * B y + (4 * r * C y + r)) ∂skyMeasure =
          2 * ∫ y, A y ∂skyMeasure + 2 * ∫ y, B y ∂skyMeasure +
            (4 * r * ∫ y, C y ∂skyMeasure + r) := by
        rw [integral_add (f := fun y => 2 * A y + 2 * B y) (g := fun y => 4 * r * C y + r)
          (iA2.add iB2) iC2, integral_add (f := fun y => 2 * A y) (g := fun y => 2 * B y) iA2 iB2,
          integral_add (f := fun y => 4 * r * C y) (g := fun _ => r) (iC.const_mul _)
          (integrable_const r), integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const, probReal_univ, one_smul]
      have hlog : Real.log (2 / (2 * r)) = Real.log (1 / r) := by
        congr 1; field_simp
      rw [hlog] at hC
      have := six_r_add_log_le hr0 hr
      calc ∫ y, ‖gK x y - gK x' y‖ ∂skyMeasure ≤ _ := hle
        _ = _ := e
        _ ≤ 2 * (2 * r / 2) + 2 * (3 * r / 2) + (4 * r * (Real.log (1 / r) / 2) + r) := by
          gcongr
        _ = 6 * r + 2 * r * Real.log (1 / r) := by ring
        _ ≤ 14 * Real.sqrt r := this
  · -- far apart: the trivial bound `8`
    have h4x := integral_norm_gK_le x
    have h4x' := integral_norm_gK_le x'
    have hs : 4 / 7 ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by nlinarith)
    have hle : ∫ y, ‖gK x y - gK x' y‖ ∂skyMeasure ≤
        ∫ y, (‖gK x y‖ + ‖gK x' y‖) ∂skyMeasure :=
      integral_mono hint ((integrable_gK x).norm.add (integrable_gK x').norm)
        fun y => norm_sub_le _ _
    rw [integral_add (integrable_gK x).norm (integrable_gK x').norm] at hle
    linarith

/-- **Step 1 of the Schauder bootstrap (`C⁰ → C^{0,1/2}`)**: for every continuous source `f`,
`|G f(x) - G f(x')| ≤ 14 ‖f‖ |x - x'|^{1/2}` at every pair of sky points. -/
theorem greenOp_holder (f : SF) (x x' : Sph) :
    ‖greenOp f x - greenOp f x'‖ ≤ 14 * ‖f‖ * Real.sqrt ‖(x : Fit.E3) - x'‖ := by
  obtain ⟨hint, hle⟩ := integral_norm_gK_sub_le x x'
  rw [greenOp_apply, greenOp_apply, ← integral_sub (integrable_smul_kernel f (integrable_gK x))
    (integrable_smul_kernel f (integrable_gK x'))]
  calc ‖∫ y, (f y • gK x y - f y • gK x' y) ∂skyMeasure‖
      ≤ ∫ y, ‖f y • gK x y - f y • gK x' y‖ ∂skyMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f‖ * ‖gK x y - gK x' y‖ ∂skyMeasure := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← smul_sub, norm_smul]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (norm_nonneg _)
    _ = ‖f‖ * ∫ y, ‖gK x y - gK x' y‖ ∂skyMeasure := integral_const_mul _ _
    _ ≤ ‖f‖ * (14 * Real.sqrt ‖(x : Fit.E3) - x'‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = 14 * ‖f‖ * Real.sqrt ‖(x : Fit.E3) - x'‖ := by ring

theorem greenOp_holderHalf (f : SF) : HolderHalf (greenOp f) (14 * ‖f‖) := greenOp_holder f

/-! ## 4. The smooth cut-off kernels -/

/-- A bound for the derivative of the smooth transition. -/
lemma exists_deriv_smoothTransition_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t, |deriv Real.smoothTransition t| ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with h | h
  · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact Real.smoothTransition.zero_of_nonpos hu.le
    rw [e.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  rcases le_or_gt t 1 with h1 | h1
  · have := hD t ⟨h, h1⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with u hu
      exact Real.smoothTransition.one_of_one_le hu.le
    rw [e.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _

/-- The universal constant `M = 2D + 1` of the cut-off derivatives. -/
def cutM : ℝ := 2 * (exists_deriv_smoothTransition_bound).choose + 1

lemma cutM_pos : 0 < cutM := by
  have := (exists_deriv_smoothTransition_bound).choose_spec.1
  unfold cutM; linarith

lemma abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ (cutM - 1) / 2 := by
  have := (exists_deriv_smoothTransition_bound).choose_spec.2 t
  unfold cutM; linarith

lemma deriv_smoothTransition_of_gt {t : ℝ} (ht : 1 < t) : deriv Real.smoothTransition t = 0 := by
  have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact Real.smoothTransition.one_of_one_le hu.le
  rw [e.deriv_eq, deriv_const]

/-- The cut-off profile `χ_ε(s)`: `0` for `s ≤ ε²/2`, `1` for `s ≥ ε²`. -/
def chiC (ε s : ℝ) : ℝ := Real.smoothTransition (2 * s / ε ^ 2 - 1)

/-- **The regularized inverse** `ψ_ε(s) = χ_ε(s)/s`: equal to `1/s` for `s ≥ ε²` and to `0` for
`s ≤ ε²/2`, smooth on `ℝ`. -/
def psiC (ε s : ℝ) : ℝ := chiC ε s / s

section Cutoff

variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma chiC_eq_zero {s : ℝ} (hs : s ≤ ε ^ 2 / 2) : chiC ε s = 0 := by
  unfold chiC
  apply Real.smoothTransition.zero_of_nonpos
  have : 2 * s / ε ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  linarith

lemma chiC_eq_one {s : ℝ} (hs : ε ^ 2 ≤ s) : chiC ε s = 1 := by
  unfold chiC
  apply Real.smoothTransition.one_of_one_le
  have : 2 ≤ 2 * s / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma psiC_eq_zero {s : ℝ} (hs : s ≤ ε ^ 2 / 2) : psiC ε s = 0 := by
  rw [psiC, chiC_eq_zero hε hs, zero_div]

lemma psiC_eq_inv {s : ℝ} (hs : ε ^ 2 ≤ s) : psiC ε s = s⁻¹ := by
  rw [psiC, chiC_eq_one hε hs, one_div]

omit hε in
lemma mul_psiC_mem {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s * psiC ε s ∧ s * psiC ε s ≤ 1 := by
  rcases eq_or_lt_of_le hs with h | h
  · rw [← h, zero_mul]; exact ⟨le_rfl, zero_le_one⟩
  · rw [psiC, mul_div_cancel₀ _ h.ne']
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit hε in
lemma psiC_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ psiC ε s :=
  div_nonneg (Real.smoothTransition.nonneg (2 * s / ε ^ 2 - 1)) hs

omit hε in
lemma psiC_le_inv {s : ℝ} (hs : 0 < s) : psiC ε s ≤ s⁻¹ := by
  rw [psiC, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hs.le) (Real.smoothTransition.le_one _)

lemma psiC_le (s : ℝ) : psiC ε s ≤ 2 / ε ^ 2 := by
  rcases le_or_gt s (ε ^ 2 / 2) with h | h
  · rw [psiC_eq_zero hε h]; positivity
  · refine (psiC_le_inv (lt_of_le_of_lt (by positivity) h)).trans ?_
    rw [inv_le_comm₀ (lt_of_le_of_lt (by positivity) h) (by positivity)]
    rw [inv_div]; linarith

lemma contDiff_psiC : ContDiff ℝ 1 (psiC ε) := by
  rw [contDiff_iff_contDiffAt]
  intro s₀
  rcases lt_or_ge s₀ (ε ^ 2 / 2) with h | h
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact psiC_eq_zero hε hs.le
  · have hs0 : s₀ ≠ 0 := (lt_of_lt_of_le (by positivity) h).ne'
    have h1 : ContDiffAt ℝ 1 (chiC ε) s₀ :=
      (Real.smoothTransition.contDiffAt (n := 1)).comp s₀ (by fun_prop)
    exact h1.div contDiffAt_id hs0

lemma hasDerivAt_psiC (s : ℝ) : HasDerivAt (psiC ε) (deriv (psiC ε) s) s :=
  ((contDiff_psiC hε).differentiable one_ne_zero s).hasDerivAt

lemma continuous_psiC : Continuous (psiC ε) := (contDiff_psiC hε).continuous

lemma continuous_deriv_psiC : Continuous (deriv (psiC ε)) :=
  (contDiff_psiC hε).continuous_deriv le_rfl

lemma deriv_psiC_of_gt {s : ℝ} (hs : ε ^ 2 < s) : deriv (psiC ε) s = -(s ^ 2)⁻¹ := by
  have e : psiC ε =ᶠ[𝓝 s] fun t => t⁻¹ := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact psiC_eq_inv hε ht.le
  rw [e.deriv_eq, deriv_inv]

lemma deriv_psiC_of_lt {s : ℝ} (hs : s < ε ^ 2 / 2) : deriv (psiC ε) s = 0 := by
  have e : psiC ε =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hs] with t ht
    exact psiC_eq_zero hε ht.le
  rw [e.deriv_eq, deriv_const]

/-- **The derivative bound** `|ψ_ε'(s)| ≤ M/s²`, uniform in `ε`. -/
lemma abs_deriv_psiC_le {s : ℝ} (hs : 0 < s) : |deriv (psiC ε) s| ≤ cutM / s ^ 2 := by
  have hχ : HasDerivAt (chiC ε)
      (deriv Real.smoothTransition (2 * s / ε ^ 2 - 1) * (2 / ε ^ 2)) s := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s / ε ^ 2 - 1) (2 / ε ^ 2) s := by
      have := ((hasDerivAt_id s).const_mul 2).div_const (ε ^ 2) |>.sub_const 1
      refine this.congr_deriv ?_
      simp
    exact (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      _).hasDerivAt).comp s h1
  have hd := hχ.div (hasDerivAt_id s) hs.ne'
  rw [show chiC ε / id = psiC ε from rfl] at hd
  rw [hd.deriv]
  simp only [id, mul_one]
  have hχ0 := Real.smoothTransition.nonneg (2 * s / ε ^ 2 - 1)
  have hχ1 := Real.smoothTransition.le_one (2 * s / ε ^ 2 - 1)
  have key : |deriv Real.smoothTransition (2 * s / ε ^ 2 - 1) * (2 / ε ^ 2) * s| ≤ cutM - 1 := by
    rcases le_or_gt s (ε ^ 2) with h | h
    · rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / ε ^ 2), abs_of_pos hs]
      have hd' := abs_deriv_smoothTransition_le (2 * s / ε ^ 2 - 1)
      have h2 : 2 / ε ^ 2 * s ≤ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      have h3 : 0 ≤ |deriv Real.smoothTransition (2 * s / ε ^ 2 - 1)| := abs_nonneg _
      calc |deriv Real.smoothTransition (2 * s / ε ^ 2 - 1)| * (2 / ε ^ 2) * s
          = |deriv Real.smoothTransition (2 * s / ε ^ 2 - 1)| * (2 / ε ^ 2 * s) := by ring
        _ ≤ (cutM - 1) / 2 * 2 := mul_le_mul hd' h2 (by positivity) (by linarith)
        _ = cutM - 1 := by ring
    · have ht : 1 < 2 * s / ε ^ 2 - 1 := by
        have : 2 < 2 * s / ε ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      rw [deriv_smoothTransition_of_gt ht]
      have := cutM_pos
      simp only [zero_mul, abs_zero]
      linarith [show (1:ℝ) ≤ cutM by unfold cutM; linarith
        [(exists_deriv_smoothTransition_bound).choose_spec.1]]
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < s ^ 2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc |deriv Real.smoothTransition (2 * s / ε ^ 2 - 1) * (2 / ε ^ 2) * s - chiC ε s|
      ≤ |deriv Real.smoothTransition (2 * s / ε ^ 2 - 1) * (2 / ε ^ 2) * s| + |chiC ε s| :=
        abs_sub _ _
    _ ≤ (cutM - 1) + 1 := by
        unfold chiC
        exact add_le_add key (by rw [abs_of_nonneg hχ0]; exact hχ1)
    _ = cutM := by ring

/-- `|ψ_ε'(s)| s ≤ 2M/ε²` for every `s ≥ 0`. -/
lemma abs_deriv_psiC_mul_le {s : ℝ} (hs : 0 ≤ s) : |deriv (psiC ε) s| * s ≤ 2 * cutM / ε ^ 2 := by
  rcases lt_or_ge s (ε ^ 2 / 2) with h | h
  · rw [deriv_psiC_of_lt hε h, abs_zero, zero_mul]; have := cutM_pos; positivity
  · have hs0 : 0 < s := lt_of_lt_of_le (by positivity) h
    have h1 := abs_deriv_psiC_le hε hs0
    calc |deriv (psiC ε) s| * s ≤ cutM / s ^ 2 * s := mul_le_mul_of_nonneg_right h1 hs
      _ = cutM / s := by field_simp
      _ ≤ cutM / (ε ^ 2 / 2) := div_le_div_of_nonneg_left cutM_pos.le (by positivity) h
      _ = 2 * cutM / ε ^ 2 := by field_simp

end Cutoff

/-! ### The cut-off kernel and its derivative -/

/-- The rank-one map `v ↦ ⟨a, v⟩ a`. -/
def rk1 (a : Fit.E3) : Fit.E3 →L[ℝ] Fit.E3 := (innerSL ℝ a).smulRight a

lemma rk1_apply (a v : Fit.E3) : rk1 a v = inner ℝ a v • a := rfl

lemma norm_rk1_le (a : Fit.E3) : ‖rk1 a‖ ≤ ‖a‖ ^ 2 := by
  rw [rk1, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, sq]

lemma continuous_rk1 : Continuous rk1 := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [rk1_apply]
  fun_prop

/-- **The cut-off kernel** `K_ε(z, y) = 2ψ_ε(|z - y|²)(z - y) - z`, smooth in the ambient `z`. -/
def Kc (ε : ℝ) (z y : Fit.E3) : Fit.E3 := (2 * psiC ε (‖z - y‖ ^ 2)) • (z - y) - z

/-- The derivative of the cut-off kernel in `z`. -/
def DKc (ε : ℝ) (z y : Fit.E3) : Fit.E3 →L[ℝ] Fit.E3 :=
  (2 * psiC ε (‖z - y‖ ^ 2) - 1) • ContinuousLinearMap.id ℝ Fit.E3 +
    (4 * deriv (psiC ε) (‖z - y‖ ^ 2)) • rk1 (z - y)

/-- The derivative in `z` of the classical kernel `2(z - y)/|z - y|² - z`. -/
def DK (z y : Fit.E3) : Fit.E3 →L[ℝ] Fit.E3 :=
  (2 * (‖z - y‖ ^ 2)⁻¹ - 1) • ContinuousLinearMap.id ℝ Fit.E3 -
    (4 * ((‖z - y‖ ^ 2) ^ 2)⁻¹) • rk1 (z - y)

section Kernel

variable {ε : ℝ} (hε : 0 < ε)
include hε

theorem hasFDerivAt_Kc (y z : Fit.E3) : HasFDerivAt (fun z => Kc ε z y) (DKc ε z y) z := by
  have hv : HasFDerivAt (fun z : Fit.E3 => z - y) (ContinuousLinearMap.id ℝ Fit.E3) z :=
    (hasFDerivAt_id z).sub_const y
  have hs := hv.norm_sq
  have hp := (hasDerivAt_psiC hε (‖z - y‖ ^ 2)).comp_hasFDerivAt z hs
  have hc := hp.const_mul 2
  have hm := hc.smul hv
  have h := hm.sub (hasFDerivAt_id z)
  refine h.congr_fderiv ?_
  ext1 v
  simp only [DKc, sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    rk1_apply, Function.comp_apply]
  module

lemma continuous_Kc : Continuous fun p : Fit.E3 × Fit.E3 => Kc ε p.1 p.2 := by
  have := continuous_psiC hε
  unfold Kc; fun_prop

lemma continuous_DKc : Continuous fun p : Fit.E3 × Fit.E3 => DKc ε p.1 p.2 := by
  have h1 := continuous_psiC hε
  have h2 := continuous_deriv_psiC hε
  have h3 := continuous_rk1
  unfold DKc
  refine ((by fun_prop : Continuous fun p : Fit.E3 × Fit.E3 =>
    2 * psiC ε (‖p.1 - p.2‖ ^ 2) - 1).smul continuous_const).add
      ((by fun_prop : Continuous fun p : Fit.E3 × Fit.E3 =>
        4 * deriv (psiC ε) (‖p.1 - p.2‖ ^ 2)).smul (h3.comp (by fun_prop)))

omit hε in
lemma norm_smul_id_le (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ Fit.E3‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

/-- The global bound of the cut-off derivative, for fixed `ε`. -/
lemma norm_DKc_le (z y : Fit.E3) : ‖DKc ε z y‖ ≤ 4 / ε ^ 2 + 1 + 8 * cutM / ε ^ 2 := by
  unfold DKc
  set s := ‖z - y‖ ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_smul_id_le _).trans ?_
    have h1 := psiC_nonneg (ε := ε) hs
    have h2 := psiC_le hε s
    have h3 : 0 ≤ 4 / ε ^ 2 := by positivity
    have h4 : 2 * (2 / ε ^ 2) = 4 / ε ^ 2 := by ring
    rw [abs_le]; constructor <;> linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have h1 := abs_deriv_psiC_mul_le hε hs
    have h2 := norm_rk1_le (z - y)
    calc 4 * |deriv (psiC ε) s| * ‖rk1 (z - y)‖ ≤ 4 * |deriv (psiC ε) s| * s :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * (|deriv (psiC ε) s| * s) := by ring
      _ ≤ 4 * (2 * cutM / ε ^ 2) := by gcongr
      _ = 8 * cutM / ε ^ 2 := by ring

/-- The singular bound of the cut-off derivative, uniform in `ε`. -/
lemma norm_DKc_le_inv {z y : Fit.E3} (h : 0 < ‖z - y‖) :
    ‖DKc ε z y‖ ≤ (2 + 4 * cutM) / ‖z - y‖ ^ 2 + 1 := by
  set s := ‖z - y‖ ^ 2 with hs_def
  have hs : 0 < s := by positivity
  unfold DKc
  refine (norm_add_le _ _).trans ?_
  have hA : ‖(2 * psiC ε s - 1) • ContinuousLinearMap.id ℝ Fit.E3‖ ≤ 2 / s + 1 := by
    refine (norm_smul_id_le _).trans ?_
    have h1 := psiC_nonneg (ε := ε) hs.le
    have h2 := psiC_le_inv (ε := ε) hs
    rw [abs_le]; constructor
    · linarith [show 0 ≤ 2 / s by positivity]
    · rw [div_eq_mul_inv]; linarith
  have hB : ‖(4 * deriv (psiC ε) s) • rk1 (z - y)‖ ≤ 4 * cutM / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have h1 := abs_deriv_psiC_le hε hs
    have h2 := norm_rk1_le (z - y)
    calc 4 * |deriv (psiC ε) s| * ‖rk1 (z - y)‖ ≤ 4 * (cutM / s ^ 2) * s :=
          mul_le_mul (by gcongr) h2 (norm_nonneg _) (by have := cutM_pos; positivity)
      _ = 4 * cutM / s := by field_simp
  calc _ ≤ 2 / s + 1 + 4 * cutM / s := add_le_add hA hB
    _ = (2 + 4 * cutM) / s + 1 := by ring

omit hε in
/-- The singular bound of the classical derivative. -/
lemma norm_DK_le {z y : Fit.E3} (h : 0 < ‖z - y‖) : ‖DK z y‖ ≤ 6 / ‖z - y‖ ^ 2 + 1 := by
  set s := ‖z - y‖ ^ 2 with hs_def
  have hs : 0 < s := by positivity
  unfold DK
  refine (norm_sub_le _ _).trans ?_
  have hA : ‖(2 * s⁻¹ - 1) • ContinuousLinearMap.id ℝ Fit.E3‖ ≤ 2 / s + 1 := by
    refine (norm_smul_id_le _).trans ?_
    have : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
    rw [abs_le]; constructor
    · rw [div_eq_mul_inv]; linarith
    · rw [div_eq_mul_inv]; linarith
  have hB : ‖(4 * (s ^ 2)⁻¹) • rk1 (z - y)‖ ≤ 4 / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 4 * (s ^ 2)⁻¹ * ‖rk1 (z - y)‖ ≤ 4 * (s ^ 2)⁻¹ * s :=
          mul_le_mul_of_nonneg_left (norm_rk1_le _) (by positivity)
      _ = 4 / s := by field_simp
  calc _ ≤ 2 / s + 1 + 4 / s := add_le_add hA hB
    _ = 6 / s + 1 := by ring

/-- Off the `ε`-ball the cut-off derivative is the classical one. -/
lemma DKc_eq_DK {z y : Fit.E3} (h : ε < ‖z - y‖) : DKc ε z y = DK z y := by
  have hs : ε ^ 2 < ‖z - y‖ ^ 2 := pow_lt_pow_left₀ h hε.le two_ne_zero
  unfold DKc DK
  rw [psiC_eq_inv hε hs.le, deriv_psiC_of_gt hε hs, mul_neg, neg_smul, ← sub_eq_add_neg]

/-- Off the `ε`-ball the cut-off kernel is the Green kernel. -/
lemma Kc_eq_gK {z y : Sph} (h : ε ≤ ‖(z : Fit.E3) - y‖) : Kc ε z y = gK z y := by
  have hzy : (z : Fit.E3) ≠ y := fun e => by
    rw [e, sub_self, norm_zero] at h; linarith
  have hs : ε ^ 2 ≤ ‖(z : Fit.E3) - y‖ ^ 2 := pow_le_pow_left₀ hε.le h 2
  rw [gK_eq z y hzy, Kc, psiC_eq_inv hε hs, div_eq_mul_inv]

omit hε in
lemma norm_Kc_le (z y : Sph) : ‖Kc ε z y‖ ≤ 2 / ‖(z : Fit.E3) - y‖ + 1 := by
  unfold Kc
  refine (norm_sub_le _ _).trans ?_
  rw [norm_sph, norm_smul, Real.norm_eq_abs]
  gcongr
  rcases eq_or_lt_of_le (norm_nonneg ((z : Fit.E3) - y)) with h | h
  · rw [← h]; simp
  · have hs : 0 < ‖(z : Fit.E3) - y‖ ^ 2 := by positivity
    rw [abs_of_nonneg (by have := psiC_nonneg (ε := ε) hs.le; positivity)]
    have := psiC_le_inv (ε := ε) hs
    calc 2 * psiC ε (‖(z : Fit.E3) - y‖ ^ 2) * ‖(z : Fit.E3) - y‖ ≤
        2 * (‖(z : Fit.E3) - y‖ ^ 2)⁻¹ * ‖(z : Fit.E3) - y‖ := by gcongr
      _ = 2 / ‖(z : Fit.E3) - y‖ := by field_simp

end Kernel

/-! ### The cut-off Green fields and the mean of the cut-off kernel -/

lemma integrable_of_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Sph → E}
    (hF : Continuous F) : Integrable F skyMeasure :=
  integrableOn_univ.1 (hF.continuousOn.integrableOn_compact isCompact_univ)

/-- The cut-off Green field `z ↦ ∫ g(y) K_ε(z, y) dσ(y)/(4π)`, at every ambient point `z`. -/
def greenC (ε : ℝ) (g : SF) (z : Fit.E3) : Fit.E3 := ∫ y, g y • Kc ε z y ∂skyMeasure

/-- The scalar of `∫ K_ε(z, y) dσ(y)/(4π) = a_ε z` on the sky. -/
def aC (ε : ℝ) : ℝ := dotE (greenC ε 1 north) north

/-- The half-turn about the `z`-axis. -/
def zTurn : SkyRot := SkyRot.ofFam rotZFam π

lemma zTurn_north : zTurn.map north = north := by
  apply sph_ext
  show rotZ π (pt north) = pt north
  rw [pt_north]; exact rotZ_e3 π

lemma sph_ne_zero (y : Sph) : (y : Fit.E3) ≠ 0 := by
  intro h; have := norm_sph y; rw [h, norm_zero] at this; norm_num at this

section GreenC

variable {ε : ℝ} (hε : 0 < ε)
include hε

lemma continuous_Kc_right (z : Fit.E3) : Continuous fun y : Sph => Kc ε z y :=
  (continuous_Kc hε).comp (f := fun y : Sph => (z, (y : Fit.E3)))
    (continuous_const.prodMk continuous_subtype_val)

lemma continuous_DKc_right (z : Fit.E3) : Continuous fun y : Sph => DKc ε z y :=
  (continuous_DKc hε).comp (f := fun y : Sph => (z, (y : Fit.E3)))
    (continuous_const.prodMk continuous_subtype_val)

lemma continuous_DKc_left (y : Fit.E3) : Continuous fun z : Fit.E3 => DKc ε z y :=
  (continuous_DKc hε).comp (f := fun z : Fit.E3 => (z, y)) (continuous_id.prodMk continuous_const)

/-- **Differentiation under the integral** for the smooth cut-off kernel. -/
theorem hasFDerivAt_greenC (g : SF) (z₀ : Fit.E3) :
    HasFDerivAt (greenC ε g) (∫ y, g y • DKc ε z₀ y ∂skyMeasure) z₀ := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F' := fun z y => g y • DKc ε z y)
    (bound := fun _ => ‖g‖ * (4 / ε ^ 2 + 1 + 8 * cutM / ε ^ 2)) Filter.univ_mem ?_ ?_ ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun z =>
      (g.continuous.smul (continuous_Kc_right hε z)).aestronglyMeasurable
  · exact integrable_of_cont (g.continuous.smul (continuous_Kc_right hε z₀))
  · exact (g.continuous.smul (continuous_DKc_right hε z₀)).aestronglyMeasurable
  · refine Eventually.of_forall fun y z _ => ?_
    rw [norm_smul]
    exact mul_le_mul (g.norm_coe_le_norm y) (norm_DKc_le hε z y) (norm_nonneg _) (norm_nonneg _)
  · exact Eventually.of_forall fun y z _ => (hasFDerivAt_Kc hε y z).const_smul (g y)

lemma continuous_integral_DKc (g : SF) :
    Continuous fun z => ∫ y, g y • DKc ε z y ∂skyMeasure := by
  refine continuous_of_dominated (bound := fun _ => ‖g‖ * (4 / ε ^ 2 + 1 + 8 * cutM / ε ^ 2))
    (fun z => (g.continuous.smul (continuous_DKc_right hε z)).aestronglyMeasurable)
    (fun z => Eventually.of_forall fun y => ?_) (integrable_const _)
    (Eventually.of_forall fun y => (continuous_DKc_left hε (y : Fit.E3)).const_smul (g y))
  rw [norm_smul]
  exact mul_le_mul (g.norm_coe_le_norm y) (norm_DKc_le hε z y) (norm_nonneg _) (norm_nonneg _)

omit hε in
lemma Kc_liftE (T : SkyRot) (z y : Fit.E3) :
    Kc ε (liftE T.R z) (liftE T.R y) = liftE T.R (Kc ε z y) := by
  unfold Kc
  have e : liftE T.R z - liftE T.R y = liftE T.R (z - y) := (map_sub _ _ _).symm
  rw [e, norm_liftE T.hdot]
  conv_rhs => rw [map_sub, map_smul]

/-- **Equivariance of the cut-off mean.** -/
lemma greenC_one_map (T : SkyRot) (z : Sph) :
    greenC ε 1 (T.map z) = liftE T.R (greenC ε 1 z) := by
  unfold greenC
  simp only [ContinuousMap.one_apply, one_smul]
  rw [← T.integral_comp (fun y => Kc ε ((T.map z : Sph) : Fit.E3) y)]
  have hi : Integrable (fun y : Sph => Kc ε z y) skyMeasure :=
    integrable_of_cont (continuous_Kc_right hε z)
  rw [← (liftE T.R).integral_comp_comm hi]
  congr 1; funext y
  show Kc ε (liftE T.R z) (liftE T.R y) = _
  exact Kc_liftE T z y

lemma greenC_one_north : greenC ε 1 north = aC ε • (north : Fit.E3) := by
  set w := greenC ε 1 north with hw
  have h := greenC_one_map hε zTurn north
  rw [zTurn_north, ← hw] at h
  have hc : ∀ i, WithLp.ofLp w i = rotZ π (WithLp.ofLp w) i := fun i => by
    conv_lhs => rw [h]
    rfl
  have h0 := hc 0
  have h1 := hc 1
  simp only [rotZ_apply, rotZf, cos_pi, sin_pi, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have e0 : WithLp.ofLp w 0 = 0 := by linarith
  have e1 : WithLp.ofLp w 1 = 0 := by linarith
  apply ofLp_inj
  intro i
  have hn := north_coe
  unfold aC
  rw [← hw]
  simp only [dotE, hn, dot3, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [e0, e1]

/-- **The cut-off mean is radial**: `∫ K_ε(z, y) dσ(y)/(4π) = a_ε z` at every sky point. -/
theorem greenC_one_sph (z : Sph) : greenC ε 1 z = aC ε • (z : Fit.E3) := by
  obtain ⟨T, rfl⟩ := exists_skyRot z
  rw [greenC_one_map hε, greenC_one_north hε, map_smul]
  rfl

/-- **The cut-off mean is small**: `|a_ε| ≤ ε²/4`. -/
theorem abs_aC_le : |aC ε| ≤ ε ^ 2 / 4 := by
  have hi : Integrable (fun y : Sph => Kc ε north y) skyMeasure :=
    integrable_of_cont (continuous_Kc_right hε _)
  have e : aC ε = ∫ y, dotE (Kc ε north y) north ∂skyMeasure := by
    unfold aC greenC
    simp only [ContinuousMap.one_apply, one_smul]
    exact ((dotL (north : Fit.E3)).integral_comp_comm hi).symm
  obtain ⟨hint, hcap⟩ := integral_cap_one north (R := ε) hε.le
  have hpt : ∀ y : Sph, |dotE (Kc ε north y) north| ≤
      indicator (Iic ε) (fun _ => (1 : ℝ)) ‖(y : Fit.E3) - north‖ := by
    intro y
    set ρ := ‖(y : Fit.E3) - north‖
    have hval : dotE (Kc ε north y) north =
        ‖(north : Fit.E3) - y‖ ^ 2 * psiC ε (‖(north : Fit.E3) - y‖ ^ 2) - 1 := by
      unfold Kc
      rw [dotE_eq_inner, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_sph,
        inner_sub_left, real_inner_self_eq_norm_sq, norm_sph, ← dotE_eq_inner (y : Fit.E3),
        dotE_comm, show (1:ℝ) ^ 2 - dotE north y = ‖(north : Fit.E3) - y‖ ^ 2 / 2 by
          rw [← one_sub_dotE]; ring]
      simp only [RCLike.conj_to_real]
      ring
    have hm := mul_psiC_mem (ε := ε) (sq_nonneg ‖(north : Fit.E3) - y‖)
    rw [hval]
    by_cases hρ : ρ ≤ ε
    · rw [indicator_of_mem (show ρ ∈ Iic ε from hρ), abs_le]
      constructor <;> linarith [hm.1, hm.2]
    · push Not at hρ
      rw [indicator_of_notMem (show ρ ∉ Iic ε from not_le.2 hρ)]
      have hs : ε ^ 2 ≤ ‖(north : Fit.E3) - y‖ ^ 2 := by
        rw [norm_sub_rev]; exact pow_le_pow_left₀ hε.le hρ.le 2
      have hpos : 0 < ‖(north : Fit.E3) - y‖ ^ 2 := lt_of_lt_of_le (by positivity) hs
      rw [psiC_eq_inv hε hs, mul_inv_cancel₀ hpos.ne', sub_self, abs_zero]
  rw [e]
  calc |∫ y, dotE (Kc ε north y) north ∂skyMeasure|
      ≤ ∫ y, |dotE (Kc ε north y) north| ∂skyMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ y, indicator (Iic ε) (fun _ => (1 : ℝ)) ‖(y : Fit.E3) - north‖ ∂skyMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) hint
          (Eventually.of_forall hpt)
    _ ≤ ε ^ 2 / 4 := hcap

end GreenC

/-! ### The radial projection in `E3` -/

/-- The radial projection `x/|x|`. -/
def nrmE (x : Fit.E3) : Fit.E3 := ‖x‖⁻¹ • x

lemma norm_nrmE {x : Fit.E3} (hx : x ≠ 0) : ‖nrmE x‖ = 1 := by
  rw [nrmE, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

lemma contDiffAt_nrmE {x : Fit.E3} (hx : x ≠ 0) {n : ℕ∞} : ContDiffAt ℝ n nrmE x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

lemma isOpen_ne_zero : IsOpen {x : Fit.E3 | x ≠ 0} := isOpen_ne

lemma contDiffOn_nrmE : ContDiffOn ℝ 1 nrmE {x : Fit.E3 | x ≠ 0} := fun _ hx =>
  (contDiffAt_nrmE (n := 1) hx).contDiffWithinAt

lemma hasFDerivAt_nrmE {x : Fit.E3} (hx : x ≠ 0) : HasFDerivAt nrmE (fderiv ℝ nrmE x) x :=
  ((contDiffAt_nrmE (n := 1) hx).differentiableAt one_ne_zero).hasFDerivAt

lemma continuousOn_fderiv_nrmE : ContinuousOn (fderiv ℝ nrmE) {x : Fit.E3 | x ≠ 0} :=
  contDiffOn_nrmE.continuousOn_fderiv_of_isOpen isOpen_ne_zero le_rfl

lemma nrmE_sph (y : Sph) : nrmE y = y := by rw [nrmE, norm_sph, inv_one, one_smul]

/-- The sky point of a nonzero vector. -/
def sphOf (x : Fit.E3) (hx : x ≠ 0) : Sph := ⟨nrmE x, mem_sphere_zero_iff_norm.2 (norm_nrmE hx)⟩

open scoped Classical in
/-- The radial projection onto the sky (the north pole at the origin). -/
def radE (x : Fit.E3) : Sph := if hx : x = 0 then north else sphOf x hx

lemma radE_eq {x : Fit.E3} (hx : x ≠ 0) : radE x = sphOf x hx := by
  simp only [radE, hx, dite_false]

lemma radE_coe {x : Fit.E3} (hx : x ≠ 0) : (radE x : Fit.E3) = nrmE x := by
  rw [radE_eq hx]; rfl

lemma radE_sph (y : Sph) : radE y = y := Subtype.ext (by rw [radE_coe (sph_ne_zero y), nrmE_sph])

/-- The derivative identity of the cut-off mean: `(∫ D_z K_ε)∘D(x/|x|) = a_ε D(x/|x|)`. -/
theorem integral_DKc_one_comp {ε : ℝ} (hε : 0 < ε) {x : Fit.E3} (hx : x ≠ 0) :
    (∫ y, (1 : SF) y • DKc ε (nrmE x) y ∂skyMeasure).comp (fderiv ℝ nrmE x) =
      aC ε • fderiv ℝ nrmE x := by
  have h1 := (hasFDerivAt_greenC hε 1 (nrmE x)).comp x (hasFDerivAt_nrmE hx)
  have h2 := (hasFDerivAt_nrmE hx).const_smul (aC ε)
  have h3 : (greenC ε 1 ∘ nrmE) =ᶠ[𝓝 x] aC ε • nrmE := by
    filter_upwards [isOpen_ne_zero.mem_nhds hx] with x' hx'
    show greenC ε 1 ((sphOf x' hx' : Sph) : Fit.E3) = _
    rw [greenC_one_sph hε]; rfl
  exact h1.unique (h2.congr_of_eventuallyEq h3)

/-! ## 5. The gain `C^{0,1/2} → C¹` -/

/-- **The degree-zero ambient extension** `x ↦ G f(x/|x|)` of the Green field. -/
def greenE (f : SF) (x : Fit.E3) : Fit.E3 := greenOp f (radE x)

/-- The cut-off approximations `x ↦ ∫ f(y) K_ε(x/|x|, y) dσ(y)/(4π)`. -/
def phiC (ε : ℝ) (f : SF) (x : Fit.E3) : Fit.E3 := greenC ε f (nrmE x)

/-- The derivatives of the cut-off approximations. -/
def DphiC (ε : ℝ) (f : SF) (x : Fit.E3) : Fit.E3 →L[ℝ] Fit.E3 :=
  (∫ y, f y • DKc ε (nrmE x) y ∂skyMeasure).comp (fderiv ℝ nrmE x)

/-- **The derivative of the Green field at a sky point**, the absolutely convergent singular
integral `∫ (f(y) - f(z)) D_z K(z, y) dσ(y)/(4π)` (on tangent vectors). -/
def Lg (f : SF) (z : Sph) : Fit.E3 →L[ℝ] Fit.E3 := ∫ y, (f y - f z) • DK z y ∂skyMeasure

/-- The derivative of `greenE f`. -/
def greenE' (f : SF) (x : Fit.E3) : Fit.E3 →L[ℝ] Fit.E3 := (Lg f (radE x)).comp (fderiv ℝ nrmE x)

lemma greenE_sph (f : SF) (y : Sph) : greenE f y = greenOp f y := by rw [greenE, radE_sph]

/-- The constant of the derivative estimate. -/
def CD : ℝ := 16 + 4 * cutM

lemma sqrt_div_sq {ρ : ℝ} (hρ : 0 < ρ) : Real.sqrt ρ / ρ ^ 2 = (ρ * Real.sqrt ρ)⁻¹ := by
  have hs := Real.sq_sqrt hρ.le
  have hs0 : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  generalize Real.sqrt ρ = r at hs hs0 ⊢
  subst hs
  field_simp

lemma aestronglyMeasurable_DK (z : Fit.E3) :
    AEStronglyMeasurable (fun y : Sph => DK z y) skyMeasure := by
  have h1 : Measurable fun y : Sph => 2 * (‖z - (y : Fit.E3)‖ ^ 2)⁻¹ - 1 := by fun_prop
  have h2 : Measurable fun y : Sph => 4 * ((‖z - (y : Fit.E3)‖ ^ 2) ^ 2)⁻¹ := by fun_prop
  have h3 : Continuous fun y : Sph => rk1 (z - (y : Fit.E3)) :=
    continuous_rk1.comp (continuous_const.sub continuous_subtype_val)
  exact (h1.aestronglyMeasurable.smul aestronglyMeasurable_const).sub
    (h2.aestronglyMeasurable.smul h3.aestronglyMeasurable)

section Holder

variable {f : SF} {H : ℝ} (hH : HolderHalf f H) (hH0 : 0 ≤ H)
include hH hH0

/-- The singular integrand of `Lg` is dominated by `10 H |y - z|^{-3/2}`. -/
theorem integrable_Lg (z : Sph) :
    Integrable (fun y : Sph => (f y - f z) • DK z y) skyMeasure := by
  obtain ⟨hint, -⟩ := integral_cap_pow z (R := 2) (by norm_num)
  refine (hint.const_mul (10 * H)).mono'
    ((f.continuous.sub continuous_const).aestronglyMeasurable.smul (aestronglyMeasurable_DK z))
    (Eventually.of_forall fun y => ?_)
  have h2 : ‖(y : Fit.E3) - z‖ ≤ 2 := norm_sub_le_two y z
  rw [indicator_of_mem (show ‖(y : Fit.E3) - z‖ ∈ Iic 2 from h2), norm_smul]
  rcases eq_or_lt_of_le (norm_nonneg ((y : Fit.E3) - z)) with h | h
  · have hyz : y = z := sph_eq_of_norm_sub h.symm
    subst hyz
    simp
  · have hf := hH y z
    have hD := norm_DK_le (z := (z : Fit.E3)) (y := (y : Fit.E3)) (by rw [norm_sub_rev]; exact h)
    rw [norm_sub_rev (z : Fit.E3)] at hD
    set ρ := ‖(y : Fit.E3) - z‖
    have hD' : ‖DK z y‖ ≤ 10 / ρ ^ 2 := by
      have : 1 ≤ 4 / ρ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      calc ‖DK z y‖ ≤ 6 / ρ ^ 2 + 1 := hD
        _ ≤ 6 / ρ ^ 2 + 4 / ρ ^ 2 := by linarith
        _ = 10 / ρ ^ 2 := by ring
    calc ‖f y - f z‖ * ‖DK z y‖ ≤ (H * Real.sqrt ρ) * (10 / ρ ^ 2) :=
          mul_le_mul hf hD' (norm_nonneg _) (by positivity)
      _ = 10 * H * (Real.sqrt ρ / ρ ^ 2) := by ring
      _ = 10 * H * (ρ * Real.sqrt ρ)⁻¹ := by rw [sqrt_div_sq h]

/-- The pointwise error of the cut-off derivative. -/
lemma norm_DKc_sub_DK_le {ε : ℝ} (hε : 0 < ε) (z y : Sph) :
    ‖(f y - f z) • (DKc ε z y - DK z y)‖ ≤
      CD * H * indicator (Iic ε) (fun ρ => (ρ * Real.sqrt ρ)⁻¹) ‖(y : Fit.E3) - z‖ := by
  set ρ := ‖(y : Fit.E3) - z‖ with hρ_def
  by_cases hρε : ρ ≤ ε
  · rw [indicator_of_mem (show ρ ∈ Iic ε from hρε), norm_smul]
    rcases eq_or_lt_of_le (norm_nonneg ((y : Fit.E3) - z)) with h | h
    · have hyz : y = z := sph_eq_of_norm_sub h.symm
      subst hyz
      simp only [sub_self, norm_zero, zero_mul]
      have : 0 ≤ CD := by unfold CD; have := cutM_pos; linarith
      positivity
    · have hf := hH y z
      have hzy : 0 < ‖(z : Fit.E3) - y‖ := by rw [norm_sub_rev]; exact h
      have h1 := norm_DKc_le_inv hε hzy
      have h2 := norm_DK_le hzy
      rw [norm_sub_rev (z : Fit.E3)] at h1 h2
      have h2le : ρ ≤ 2 := norm_sub_le_two y z
      have hD : ‖DKc ε z y - DK z y‖ ≤ CD / ρ ^ 2 := by
        have : 2 ≤ 8 / ρ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        calc ‖DKc ε z y - DK z y‖ ≤ ‖DKc ε z y‖ + ‖DK z y‖ := norm_sub_le _ _
          _ ≤ (2 + 4 * cutM) / ρ ^ 2 + 1 + (6 / ρ ^ 2 + 1) := add_le_add h1 h2
          _ ≤ (2 + 4 * cutM) / ρ ^ 2 + 6 / ρ ^ 2 + 8 / ρ ^ 2 := by linarith
          _ = CD / ρ ^ 2 := by unfold CD; ring
      have hCD : 0 ≤ CD := by unfold CD; have := cutM_pos; linarith
      calc ‖f y - f z‖ * ‖DKc ε z y - DK z y‖ ≤ (H * Real.sqrt ρ) * (CD / ρ ^ 2) :=
            mul_le_mul hf hD (norm_nonneg _) (by positivity)
        _ = CD * H * (Real.sqrt ρ / ρ ^ 2) := by ring
        _ = CD * H * (ρ * Real.sqrt ρ)⁻¹ := by rw [sqrt_div_sq h]
  · push Not at hρε
    rw [indicator_of_notMem (show ρ ∉ Iic ε from not_le.2 hρε), mul_zero,
      DKc_eq_DK hε (by rw [norm_sub_rev]; exact hρε), sub_self, smul_zero, norm_zero]

/-- `|∫ (f(y) - f(z)) (D K_ε - D K)| ≤ C_D H √ε`. -/
theorem norm_integral_DKc_sub_le {ε : ℝ} (hε : 0 < ε) (z : Sph) :
    ‖∫ y, (f y - f z) • (DKc ε z y - DK z y) ∂skyMeasure‖ ≤ CD * H * Real.sqrt ε := by
  obtain ⟨hint, hcap⟩ := integral_cap_pow z (R := ε) hε.le
  have hCD : 0 ≤ CD := by unfold CD; have := cutM_pos; linarith
  calc ‖∫ y, (f y - f z) • (DKc ε z y - DK z y) ∂skyMeasure‖
      ≤ ∫ y, ‖(f y - f z) • (DKc ε z y - DK z y)‖ ∂skyMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, CD * H * indicator (Iic ε) (fun ρ => (ρ * Real.sqrt ρ)⁻¹)
          ‖(y : Fit.E3) - z‖ ∂skyMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
          (hint.const_mul _) (Eventually.of_forall fun y => norm_DKc_sub_DK_le hH hH0 hε z y)
    _ = CD * H * ∫ y, indicator (Iic ε) (fun ρ => (ρ * Real.sqrt ρ)⁻¹)
          ‖(y : Fit.E3) - z‖ ∂skyMeasure := integral_const_mul _ _
    _ ≤ CD * H * Real.sqrt ε := mul_le_mul_of_nonneg_left hcap (by positivity)

/-- The decomposition of the cut-off derivative integral. -/
lemma integral_fDKc_decomp {ε : ℝ} (hε : 0 < ε) (z : Sph) :
    ∫ y, f y • DKc ε z y ∂skyMeasure =
      (∫ y, (f y - f z) • (DKc ε z y - DK z y) ∂skyMeasure) + Lg f z +
        f z • ∫ y, (1 : SF) y • DKc ε z y ∂skyMeasure := by
  have iC : Integrable (fun y : Sph => (f y - f z) • DKc ε z y) skyMeasure :=
    integrable_of_cont ((f.continuous.sub continuous_const).smul (continuous_DKc_right hε z))
  have iL := integrable_Lg hH hH0 z
  have i1 : Integrable (fun y : Sph => (f y - f z) • (DKc ε z y - DK z y)) skyMeasure := by
    have := iC.sub iL
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, smul_sub]
  have i3 : Integrable (fun y : Sph => (1 : SF) y • DKc ε z y) skyMeasure :=
    integrable_of_cont ((1 : SF).continuous.smul (continuous_DKc_right hε z))
  calc ∫ y, f y • DKc ε z y ∂skyMeasure
      = ∫ y, ((f y - f z) • (DKc ε z y - DK z y) + (f y - f z) • DK z y +
          f z • ((1 : SF) y • DKc ε z y)) ∂skyMeasure := by
        congr 1; funext y
        simp only [ContinuousMap.one_apply, one_smul, smul_sub]
        rw [sub_smul]; abel
    _ = ∫ y, ((f y - f z) • (DKc ε z y - DK z y) + (f y - f z) • DK z y) ∂skyMeasure +
          ∫ y, f z • ((1 : SF) y • DKc ε z y) ∂skyMeasure :=
        integral_add (i1.add iL) (i3.smul (f z))
    _ = _ := by
        rw [integral_add (f := fun y => (f y - f z) • (DKc ε z y - DK z y))
          (g := fun y => (f y - f z) • DK z y) i1 iL,
          integral_smul (f z) (fun y => (1 : SF) y • DKc ε z y), Lg]

/-- **Uniform convergence of the derivatives.** -/
theorem norm_DphiC_sub_le {ε : ℝ} (hε : 0 < ε) {x : Fit.E3} (hx : x ≠ 0) :
    ‖DphiC ε f x - greenE' f x‖ ≤
      (CD * H * Real.sqrt ε + ‖f‖ * (ε ^ 2 / 4)) * ‖fderiv ℝ nrmE x‖ := by
  obtain ⟨z, hz0⟩ : ∃ z : Sph, z = sphOf x hx := ⟨_, rfl⟩
  have hz : nrmE x = (z : Fit.E3) := by rw [hz0]; rfl
  have hone := integral_DKc_one_comp hε hx
  rw [hz] at hone
  have e : DphiC ε f x - greenE' f x =
      (∫ y, (f y - f z) • (DKc ε z y - DK z y) ∂skyMeasure).comp (fderiv ℝ nrmE x) +
        f z • (aC ε • fderiv ℝ nrmE x) := by
    unfold DphiC greenE'
    rw [radE_eq hx, ← hz0, hz, integral_fDKc_decomp hH hH0 hε z, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, hone]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  have h1 := ContinuousLinearMap.opNorm_comp_le
    (∫ y, (f y - f z) • (DKc ε z y - DK z y) ∂skyMeasure) (fderiv ℝ nrmE x)
  have h2 := norm_integral_DKc_sub_le hH hH0 hε z
  have h3 := abs_aC_le hε
  have h4 : ‖f z‖ ≤ ‖f‖ := f.norm_coe_le_norm z
  rw [Real.norm_eq_abs] at h4
  have hn := norm_nonneg (fderiv ℝ nrmE x)
  calc ‖(∫ y, (f y - f z) • (DKc ε z y - DK z y) ∂skyMeasure).comp (fderiv ℝ nrmE x)‖ +
        ‖f z‖ * (|aC ε| * ‖fderiv ℝ nrmE x‖)
      ≤ CD * H * Real.sqrt ε * ‖fderiv ℝ nrmE x‖ + ‖f‖ * (ε ^ 2 / 4 * ‖fderiv ℝ nrmE x‖) := by
        gcongr
        · exact h1.trans (mul_le_mul_of_nonneg_right h2 hn)
        · rw [Real.norm_eq_abs]; exact h4
    _ = _ := by ring

end Holder

/-- **Convergence of the values.** -/
theorem norm_phiC_sub_le {ε : ℝ} (hε : 0 < ε) (f : SF) {x : Fit.E3} (hx : x ≠ 0) :
    ‖phiC ε f x - greenE f x‖ ≤ ‖f‖ * (2 * ε + ε ^ 2 / 4) := by
  obtain ⟨z, hz0⟩ : ∃ z : Sph, z = sphOf x hx := ⟨_, rfl⟩
  have hz : nrmE x = (z : Fit.E3) := by rw [hz0]; rfl
  unfold phiC greenE greenC
  rw [radE_eq hx, ← hz0, hz, greenOp_apply, ← integral_sub (f := fun y => f y • Kc ε z y)
    (g := fun y => f y • gK z y)
    (integrable_of_cont (f.continuous.smul (continuous_Kc_right hε z)))
    (integrable_smul_kernel f (integrable_gK z))]
  obtain ⟨iA, hA⟩ := integral_cap_inv z (R := ε) hε.le
  obtain ⟨iB, hB⟩ := integral_cap_one z (R := ε) hε.le
  set A : Sph → ℝ := fun y => indicator (Iic ε) (fun ρ => ρ⁻¹) ‖(y : Fit.E3) - z‖
  set B : Sph → ℝ := fun y => indicator (Iic ε) (fun _ => (1:ℝ)) ‖(y : Fit.E3) - z‖
  have hpt : ∀ y : Sph, ‖f y • Kc ε z y - f y • gK z y‖ ≤ ‖f‖ * (4 * A y + B y) := by
    intro y
    rw [← smul_sub, norm_smul]
    refine mul_le_mul (f.norm_coe_le_norm y) ?_ (norm_nonneg _) (norm_nonneg _)
    by_cases hρ : ‖(y : Fit.E3) - z‖ ≤ ε
    · have eA : A y = ‖(y : Fit.E3) - z‖⁻¹ := indicator_of_mem (show _ ∈ Iic ε from hρ) _
      have eB : B y = 1 := indicator_of_mem (show _ ∈ Iic ε from hρ) _
      have k1 := norm_Kc_le (ε := ε) z y
      have k2 := norm_gK_le z y
      rw [norm_sub_rev (z : Fit.E3)] at k1 k2
      rw [eA, eB]
      calc ‖Kc ε z y - gK z y‖ ≤ ‖Kc ε z y‖ + ‖gK z y‖ := norm_sub_le _ _
        _ ≤ 2 / ‖(y : Fit.E3) - z‖ + 1 + 2 / ‖(y : Fit.E3) - z‖ := add_le_add k1 k2
        _ = 4 * ‖(y : Fit.E3) - z‖⁻¹ + 1 := by rw [div_eq_mul_inv]; ring
    · push Not at hρ
      rw [Kc_eq_gK hε (by rw [norm_sub_rev]; exact hρ.le), sub_self, norm_zero]
      have : 0 ≤ A y := inv_nonneg_indicator _ _ (inv_nonneg.2 (norm_nonneg _))
      have : 0 ≤ B y := inv_nonneg_indicator _ _ zero_le_one
      positivity
  have isum : Integrable (fun y => ‖f‖ * (4 * A y + B y)) skyMeasure :=
    ((iA.const_mul 4).add iB).const_mul _
  calc ‖∫ y, (f y • Kc ε z y - f y • gK z y) ∂skyMeasure‖
      ≤ ∫ y, ‖f y • Kc ε z y - f y • gK z y‖ ∂skyMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f‖ * (4 * A y + B y) ∂skyMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) isum
          (Eventually.of_forall hpt)
    _ = ‖f‖ * (4 * ∫ y, A y ∂skyMeasure + ∫ y, B y ∂skyMeasure) := by
        rw [integral_const_mul, integral_add (f := fun y => 4 * A y) (iA.const_mul 4) iB,
          integral_const_mul]
    _ ≤ ‖f‖ * (4 * (ε / 2) + ε ^ 2 / 4) := by gcongr
    _ = ‖f‖ * (2 * ε + ε ^ 2 / 4) := by ring

/-! ### The `C¹` theorem -/

section Main

variable {f : SF} {H : ℝ} (hH : HolderHalf f H) (hH0 : 0 ≤ H)
include hH hH0

/-- **Step 2 of the Schauder bootstrap, pointwise form**: at every `x₀ ≠ 0` the ambient Green
field `greenE f` has derivative `greenE' f x₀`, and `greenE' f` is continuous at `x₀`. The cut-off
fields `phiC ε f` are `C¹` with derivatives converging uniformly on a shell around `x₀`. -/
theorem hasFDerivAt_greenE {x₀ : Fit.E3} (hx₀ : x₀ ≠ 0) :
    HasFDerivAt (greenE f) (greenE' f x₀) x₀ ∧ ContinuousAt (greenE' f) x₀ := by
  set r := ‖x₀‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hx₀
  set s : Set Fit.E3 := {x | r / 2 < ‖x‖ ∧ ‖x‖ < 2 * r}
  have hs : IsOpen s :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hx₀s : x₀ ∈ s := ⟨by linarith, by linarith⟩
  set K : Set Fit.E3 := {x | r / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * r}
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (Metric.isBounded_closedBall (x := (0 : Fit.E3)) (r := 2 * r) |>.subset fun x hx =>
      mem_closedBall_zero_iff.2 hx.2)
  have hK0 : K ⊆ {x | x ≠ 0} := fun x hx h0 => by
    have h1 := hx.1
    rw [h0, norm_zero] at h1
    linarith
  have hsK : s ⊆ K := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hs0 : s ⊆ {x | x ≠ 0} := hsK.trans hK0
  obtain ⟨Bn, hBn⟩ := hK.exists_bound_of_continuousOn (continuousOn_fderiv_nrmE.mono hK0)
  set B := max Bn 0
  have hB : ∀ x ∈ K, ‖fderiv ℝ nrmE x‖ ≤ B := fun x hx => (hBn x hx).trans (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have hte : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hCD : 0 ≤ CD := by unfold CD; have := cutM_pos; linarith
  have hb : Tendsto (fun n => (CD * H * Real.sqrt (e n) + ‖f‖ * (e n ^ 2 / 4)) * B) atTop
      (𝓝 0) := by
    have hc : Continuous fun t : ℝ => (CD * H * Real.sqrt t + ‖f‖ * (t ^ 2 / 4)) * B := by
      fun_prop
    have h0 : (CD * H * Real.sqrt 0 + ‖f‖ * ((0:ℝ) ^ 2 / 4)) * B = 0 := by simp
    have := (hc.tendsto 0).comp hte
    rw [h0] at this
    exact this
  have hunif : TendstoUniformlyOn (fun n => DphiC (e n) f) (greenE' f) atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(tendsto_order.1 hb).2 δ hδ] with n hn x hx
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hn
    refine (norm_DphiC_sub_le hH hH0 (he n) (hs0 hx)).trans ?_
    have hc0 : 0 ≤ CD * H * Real.sqrt (e n) + ‖f‖ * (e n ^ 2 / 4) := by positivity
    exact mul_le_mul_of_nonneg_left (hB x (hsK hx)) hc0
  have hderiv : ∀ n, ∀ x ∈ s, HasFDerivAt (phiC (e n) f) (DphiC (e n) f x) x := fun n x hx =>
    (hasFDerivAt_greenC (he n) f (nrmE x)).comp x (hasFDerivAt_nrmE (hs0 hx))
  have hval : ∀ x ∈ s, Tendsto (fun n => phiC (e n) f x) atTop (𝓝 (greenE f x)) := by
    intro x hx
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_phiC_sub_le (he n) f (hs0 hx)) ?_
    have hc : Continuous fun t : ℝ => ‖f‖ * (2 * t + t ^ 2 / 4) := by fun_prop
    have h0 : ‖f‖ * (2 * (0:ℝ) + (0:ℝ) ^ 2 / 4) = 0 := by simp
    have := (hc.tendsto 0).comp hte
    rw [h0] at this
    exact this
  have hcont : ∀ n, ContinuousOn (DphiC (e n) f) s := fun n => by
    unfold DphiC
    exact ((continuous_integral_DKc (he n) f).comp_continuousOn
      ((contDiffOn_nrmE.continuousOn).mono hs0)).clm_comp (continuousOn_fderiv_nrmE.mono hs0)
  refine ⟨hasFDerivAt_of_tendstoUniformlyOn hs hunif hderiv hval hx₀s, ?_⟩
  exact (hunif.continuousOn (Frequently.of_forall hcont)).continuousAt (hs.mem_nhds hx₀s)

/-- **Step 2 of the Schauder bootstrap (`C^{0,1/2} → C¹`)**: for every `1/2`-Hölder source `f`,
the degree-zero ambient extension `x ↦ G f(x/|x|)` of the Green field is `C¹` off the origin. -/
theorem contDiffOn_greenE : ContDiffOn ℝ 1 (greenE f) {x | x ≠ 0} := by
  have h := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := greenE f) (n := 0)
    isOpen_ne_zero
  rw [zero_add] at h
  refine h.2 ⟨fun x hx => (hasFDerivAt_greenE hH hH0 hx).1.differentiableAt.differentiableWithinAt,
    fun h0 => absurd h0 (by simp), ?_⟩
  rw [contDiffOn_zero]
  exact ContinuousOn.congr (f := greenE' f)
    (fun x hx => (hasFDerivAt_greenE hH hH0 hx).2.continuousWithinAt)
    (fun x hx => (hasFDerivAt_greenE hH hH0 hx).1.fderiv)

end Main

end

end NullPenrose.Potential.Schauder
