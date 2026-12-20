module

public import NullPenrose.Uniformization.SkyVolume

/-!
# Radial extension of a sphere map

A smooth homeomorphism on directions extends to a bijection of the
punctured ball which preserves the radial coordinate. The Euclidean
Jacobian equals the tangent area distortion computed in a moving frame.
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

namespace AngularMeasure

def mag (p : V3) := Real.sqrt (p ⬝ᵥ p)

def extend (F : V3 → V3) (p : V3) := mag p • F (nrm p)

lemma mag_pos {p : V3} (hp : p ∈ region) : 0 < mag p :=
  Real.sqrt_pos.mpr hp.1

lemma mag_sq (p : V3) : mag p ^ 2 = p ⬝ᵥ p := Real.sq_sqrt (dot_self_nonneg' _)

lemma mag_scale {r : ℝ} (hr : 0 < r) (x : Sph) : mag (r • pt x) = r := by
  rw [mag, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ofLp_dot_self,
    mul_one, ← sq, Real.sqrt_sq hr.le]

lemma nrm_scale {r : ℝ} (hr : 0 < r) (x : Sph) : nrm (r • pt x) = pt x := by
  change (mag _ )⁻¹ • _ = _
  rw [mag_scale hr, inv_smul_smul₀ hr.ne']

lemma scale_nrm {p : V3} (hp : p ∈ region) : mag p • nrm p = p :=
  smul_inv_smul₀ (mag_pos hp).ne' p

lemma scale_radial {p : V3} (hp : p ∈ region) : mag p • pt (radialSph p) = p := by
  rw [pt_radialSph hp.1.ne', scale_nrm hp]

variable {F : V3 → V3} {φ : Sph ≃ₜ Sph}

lemma extend_val (hφ : ∀ x, pt (φ x) = F (pt x)) {p : V3} (hp : p ∈ region) :
    extend F p = mag p • pt (φ (radialSph p)) := by
  rw [extend, hφ, pt_radialSph hp.1.ne']

lemma mag_extend (hφ : ∀ x, pt (φ x) = F (pt x)) {p : V3} (hp : p ∈ region) :
    mag (extend F p) = mag p := by
  rw [extend_val hφ hp, mag_scale (mag_pos hp)]

lemma extend_mem (hφ : ∀ x, pt (φ x) = F (pt x)) {p : V3} (hp : p ∈ region) :
    extend F p ∈ region := by
  have he : extend F p ⬝ᵥ extend F p = p ⬝ᵥ p := by rw [← mag_sq, mag_extend hφ hp, mag_sq]
  simpa [region, he] using hp

lemma extend_radial (hφ : ∀ x, pt (φ x) = F (pt x)) {p : V3} (hp : p ∈ region) :
    radialSph (extend F p) = φ (radialSph p) := by
  apply sph_ext
  rw [pt_radialSph (extend_mem hφ hp).1.ne', extend_val hφ hp, nrm_scale (mag_pos hp)]

lemma extend_inj (hφ : ∀ x, pt (φ x) = F (pt x)) : InjOn (extend F) region := by
  intro p hp q hq he
  have h₁ := congrArg mag he
  have h₂ := congrArg radialSph he
  rw [mag_extend hφ hp, mag_extend hφ hq] at h₁
  rw [extend_radial hφ hp, extend_radial hφ hq, φ.injective.eq_iff] at h₂
  exact (scale_radial hp).symm.trans (by rw [h₁, h₂, scale_radial hq])

lemma extend_image (hφ : ∀ x, pt (φ x) = F (pt x)) : extend F '' region = region := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ hp => extend_mem hφ hp) ?_
  intro p hp
  let x := φ.symm (radialSph p)
  refine ⟨mag p • pt x, ?_, ?_⟩
  · have he : (mag p • pt x) ⬝ᵥ (mag p • pt x) = p ⬝ᵥ p := by
      rw [← mag_sq, mag_scale (mag_pos hp), mag_sq]
    simpa [region, he] using hp
  · rw [extend, mag_scale (mag_pos hp), nrm_scale (mag_pos hp), ← hφ,
      show φ x = radialSph p from φ.apply_symm_apply _, scale_radial hp]

def line (p u : V3) (t : ℝ) := p + t • u

lemma line_zero (p u : V3) : line p u 0 = p := by simp [line]

lemma line_deriv (p u : V3) : HasDerivAt (line p u) u 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p)

lemma mag_line {p : V3} (hp : p ∈ region) (u : V3) :
    HasDerivAt (mag ∘ line p u) (nrm p ⬝ᵥ u) 0 := by
  have h := (hasDerivAt_dot (line_deriv p u) (line_deriv p u)).sqrt
    (show line p u 0 ⬝ᵥ line p u 0 ≠ 0 from by rw [line_zero]; exact hp.1.ne')
  rw [line_zero, dotProduct_comm u p] at h
  convert h using 1
  · rfl
  change (mag p)⁻¹ • p ⬝ᵥ u = _ / (2 * mag p)
  rw [smul_dotProduct, smul_eq_mul]
  field_simp [(mag_pos hp).ne']
  ring

lemma nrm_line {p : V3} (hp : p ∈ region) (u : V3) :
    HasDerivAt (nrm ∘ line p u)
      ((mag p)⁻¹ • (u - (nrm p ⬝ᵥ u) • nrm p)) 0 := by
  have h := ((mag_line hp u).inv (by
    rw [Function.comp_apply, line_zero]
    exact (mag_pos hp).ne')).smul (line_deriv p u)
  simp only [Pi.inv_apply, Function.comp_apply, line_zero] at h
  convert h using 1
  · rfl
  change (mag p)⁻¹ • (u - (nrm p ⬝ᵥ u) • ((mag p)⁻¹ • p)) =
    (mag p)⁻¹ • u + (-(nrm p ⬝ᵥ u) / mag p ^ 2) • p
  rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

lemma extend_deriv {p : V3} (hp : p ∈ region)
    (hF : DifferentiableAt ℝ F (nrm p)) :
    HasFDerivAt (extend F) (fderiv ℝ (extend F) p) p := by
  have hm : ContDiffAt ℝ 1 mag p :=
    (contDiff_dot_self (k := 1)).contDiffAt.sqrt hp.1.ne'
  exact ((hm.differentiableAt one_ne_zero).smul
    (hF.comp p ((contDiffAt_nrm (k := 1) hp.1.ne').differentiableAt one_ne_zero))).hasFDerivAt

lemma extend_apply {p : V3} (hp : p ∈ region) (hF : DifferentiableAt ℝ F (nrm p)) (u : V3) :
    fderiv ℝ (extend F) p u = fderiv ℝ F (nrm p) (u - (nrm p ⬝ᵥ u) • nrm p) +
      (nrm p ⬝ᵥ u) • F (nrm p) := by
  have h₁ : HasFDerivAt (extend F) (fderiv ℝ (extend F) p) (line p u 0) := by
    rw [line_zero]; exact extend_deriv hp hF
  have h₂ : HasFDerivAt F (fderiv ℝ F (nrm p)) ((nrm ∘ line p u) 0) := by
    rw [Function.comp_apply, line_zero]; exact hF.hasFDerivAt
  have h := (mag_line hp u).smul (h₂.comp_hasDerivAt 0 (nrm_line hp u))
  simp only [Function.comp_apply, line_zero, map_smul, smul_inv_smul₀ (mag_pos hp).ne'] at h
  exact (h₁.comp_hasDerivAt 0 (line_deriv p u)).unique h

lemma deriv_tangent (hφ : ∀ x, pt (φ x) = F (pt x)) {p : V3} (hp : p ∈ region)
    (hF : DifferentiableAt ℝ F (nrm p)) {u : V3} (hu : nrm p ⬝ᵥ u = 0) :
    F (nrm p) ⬝ᵥ fderiv ℝ F (nrm p) u = 0 := by
  have h₂ : HasFDerivAt F (fderiv ℝ F (nrm p)) ((nrm ∘ line p u) 0) := by
    rw [Function.comp_apply, line_zero]; exact hF.hasFDerivAt
  have h := h₂.comp_hasDerivAt 0 (nrm_line hp u)
  have hz : HasDerivAt (fun t => (F ∘ nrm ∘ line p u) t ⬝ᵥ (F ∘ nrm ∘ line p u) t) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
    have hloc : ∀ᶠ t in 𝓝 (0:ℝ), line p u t ∈ region :=
      (line_deriv p u).continuousAt.eventually (region_open.eventually_mem (by
        rw [line_zero]; exact hp))
    filter_upwards [hloc] with t ht
    simp only [Function.comp_apply, ← pt_radialSph ht.1.ne', ← hφ, pt_dot_self]
  have he := (hasDerivAt_dot h h).unique hz
  simp only [Function.comp_apply, line_zero, hu, zero_smul, sub_zero, map_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at he
  rw [dotProduct_comm (fderiv ℝ F (nrm p) u)] at he
  exact (mul_eq_zero.mp (show (mag p)⁻¹ * (F (nrm p) ⬝ᵥ fderiv ℝ F (nrm p) u) = 0
    from by linarith)).resolve_left (inv_ne_zero (mag_pos hp).ne')

lemma extend_det_sq (hφ : ∀ x, pt (φ x) = F (pt x)) {p : V3} (hp : p ∈ region)
    (hF : DifferentiableAt ℝ F (nrm p)) {u v : V3} (h : Frame u v (nrm p)) :
    let L := fderiv ℝ F (nrm p)
    (fderiv ℝ (extend F) p).det ^ 2 = (L u ⬝ᵥ L u) * (L v ⬝ᵥ L v) - (L u ⬝ᵥ L v) ^ 2 := by
  have hu : nrm p ⬝ᵥ u = 0 := by rw [dotProduct_comm, h.hux]
  have hv : nrm p ⬝ᵥ v = 0 := by rw [dotProduct_comm, h.hvx]
  have hx : F (nrm p) ⬝ᵥ F (nrm p) = 1 := by
    rw [← pt_radialSph hp.1.ne', ← hφ, pt_dot_self]
  rw [determinant_frame _ h, extend_apply hp hF, extend_apply hp hF, extend_apply hp hF]
  simp only [hu, hv, h.hxx, zero_smul, one_smul, sub_zero, add_zero, sub_self, map_zero, zero_add]
  exact triple_square hx (deriv_tangent hφ hp hF hu) (deriv_tangent hφ hp hF hv)

/-- Tangent area distortion determines the pushforward of the normalized
area measure. No particular spherical coordinate patch is required. -/
theorem change_of_sky (hφ : ∀ x, pt (φ x) = F (pt x))
    (hF : ∀ x, DifferentiableAt ℝ F (pt x)) {J : Sph → ℝ}
    (hJ : Measurable J) (hn : ∀ x, 0 ≤ J x)
    (ha : ∀ x : Sph, ∃ u v, Frame u v (pt x) ∧
      let L := fderiv ℝ F (pt x)
      (L u ⬝ᵥ L u) * (L v ⬝ᵥ L v) - (L u ⬝ᵥ L v) ^ 2 = J x ^ 2) :
    MeasurePreserving φ (skyMeasure.withDensity fun x => ENNReal.ofReal (J x)) skyMeasure := by
  have hD (p : V3) (hp : p ∈ region) : DifferentiableAt ℝ F (nrm p) := by
    rw [← pt_radialSph hp.1.ne']; exact hF _
  refine sky_change φ.continuous.measurable hJ.ennreal_ofReal
    (extend_image hφ) (extend_inj hφ) (fun p hp => extend_deriv hp (hD p hp))
    (fun _ hp => extend_radial hφ hp) ?_
  intro p hp
  obtain ⟨u,v,huv,he⟩ := ha (radialSph p)
  rw [pt_radialSph hp.1.ne'] at huv he
  rw [← Real.sqrt_sq_eq_abs, extend_det_sq hφ hp (hD p hp) huv, he, Real.sqrt_sq (hn _)]

/-- Round sky coordinates pull back a density by the reciprocal
of the change-of-sky Jacobian. -/
theorem inverse_sky {J R : Sph → ℝ≥0∞} (h : MeasurePreserving φ (skyMeasure.withDensity J)
    skyMeasure) (hJ : Measurable J) (hR : Measurable R) (hJR : ∀ x, J x * R x = 1) :
    let G := φ.symm ∘ skyPt
    MeasurePreserving G (skyProb.withDensity (R ∘ G)) skyMeasure := by
  let G := φ.symm ∘ skyPt
  have hG : Measurable G := φ.symm.continuous.measurable.comp continuous_skyPt.measurable
  have hg : Measure.map G skyProb = skyMeasure.withDensity J := by
    rw [show G = φ.symm ∘ skyPt from rfl,
      ← Measure.map_map φ.symm.continuous.measurable continuous_skyPt.measurable]
    change Measure.map φ.symm skyMeasure = _
    conv_lhs => rw [← h.map_eq]
    rw [Measure.map_map φ.symm.continuous.measurable h.measurable]
    simp
  refine ⟨hG, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have hm := lintegral_map (hR.mul hf) hG (μ := skyProb)
  rw [hg, lintegral_withDensity_eq_lintegral_mul skyMeasure hJ (hR.mul hf)] at hm
  rw [lintegral_map hf hG]
  change (∫⁻ a, (f ∘ G) a ∂skyProb.withDensity (R ∘ G)) = _
  rw [lintegral_withDensity_eq_lintegral_mul skyProb (hR.comp hG) (hf.comp hG)]
  refine hm.symm.trans ?_
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, ← mul_assoc, hJR, one_mul]

end AngularMeasure

end NullPenrose.Uniformization.Bondi
