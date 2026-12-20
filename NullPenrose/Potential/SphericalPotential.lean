module

public import NullPenrose.SphereGreenOperator

/-!
# Spherical potential theory: the Green operator inverts `div_S` and `curl_S` on all of `C¹(𝕊²)`

`SphereGreenOperator` constructs the compact tangent Green operator
`G f(x) = ∫ f(y) K(x, y) dσ(y)/(4π)`, `K(x, y) = ((x·y) x - y)/(1 - x·y)`, and proves that it
inverts the spherical divergence on the `ℓ = 1` modes. This module proves the inversion for
**every** source.

* **The Green representation formula** (`greenRep`): for every ambient `C¹` function `h` and every
  sky point `y`, `∫ Dh(x)[K(x, y)] dσ(x)/(4π) = ⟨h⟩ - h(y)`. At the north pole `K(n, e₃)` is
  `sin θ/(1 - cos θ) e_θ`, so against the density `sin θ` the integrand is the *bounded*
  `(1 + cos θ) ∂_θ h`, and one integration by parts in `θ` gives the formula with no excision
  of a cap. The curl companion `∫ Dh(x)[x × K(x, y)] = 0` (`greenRep_curl`) is a `φ`-period.
  Rotations (which preserve the sky measure, the kernel and the cross product) carry both from
  the pole to every point.
* **The weak equations, for every continuous source** (`weak_div_greenOp`, `weak_curl_greenOp`):
  `∫ Dh(x)[G f(x)] = ⟨f⟩⟨h⟩ - ⟨f h⟩` and `∫ Dh(x)[x × G f(x)] = 0`, by Fubini on the
  integrable kernel (`∫∫ ‖K‖ ≤ 4`).
* **Weak-to-strong** (`divS_eq_of_trace_greenOp`, `curlS_eq_of_trace_greenOp`): if `G f` is the
  trace of an ambient `C¹` tangent field `B`, then `div_S B = f - ⟨f⟩` and `curl_S B = 0` at every
  point of the sky (Stokes for `h B`, Stone–Weierstrass density of `C¹` traces, and positivity of
  the sky measure on coordinate rectangles).
* **Regularity by the rotation trick** (`greenExt`, `contDiff_greenExt`): the Rodrigues rotation
  `M(n)` (`rodF`) taking `e₃` to `n` is rational in `n` off the south pole and equals
  `R_z(φ) R_y(θ) R_z(-φ)`, so it preserves the sky measure and
  `G f(n) = M(n) ∫ K(e₃, y) f(M(n) y) dσ(y)/(4π)`: the singular kernel is frozen at the pole and
  only the smooth source moves. Differentiation under the integral sign
  (`ContDiffOn.parametric_integral`, after splitting the integrable weight into positive parts)
  shows that for every `Cⁿ` source the field `G f` is the trace of an ambient `Cⁿ` tangent field
  `greenExt F` (a cut-off radial extension), for every `n : ℕ∞`.
* **The full inversion** (`greenOp_inverts`, `hodgeOp_inverts`): for every ambient `Cⁿ` source
  `F` (`n ≥ 1`), `greenExt F` is `Cⁿ`, tangent, has trace `G F`, `div_S = F - ⟨F⟩` and
  `curl_S = 0` everywhere; the Hodge field `G f + x × G g` has `div_S = f - ⟨f⟩`,
  `curl_S = g - ⟨g⟩`.
-/

@[expose] public section

namespace NullPenrose.Potential

noncomputable section

open Real MeasureTheory Set Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

/-! ## 1. Preliminaries -/

/-- The ambient coordinates of a sky point. -/
abbrev pt (x : Sph) : V3 := WithLp.ofLp (x : Fit.E3)

lemma continuous_pt : Continuous pt :=
  (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val

lemma pt_skyPt (ω : ℝ × ℝ) : pt (skyPt ω) = nVec ω.1 ω.2 := rfl

lemma pt_dot_self (x : Sph) : pt x ⬝ᵥ pt x = 1 := ofLp_dot_self x

/-- The north pole `e₃` as a vector. -/
def e3 : V3 := ![0, 0, 1]

lemma pt_north : pt north = e3 := north_coe

lemma nVec_zero (φ : ℝ) : nVec 0 φ = e3 := by
  ext i; fin_cases i <;> simp [nVec, e3]

lemma nVec_pi (φ : ℝ) : nVec π φ = ![0, 0, -1] := by
  ext i; fin_cases i <;> simp [nVec]

/-- The trace on the sky of an ambient continuous function. -/
def trace (F : V3 → ℝ) (hF : Continuous F) : SF := ⟨fun x => F (pt x), hF.comp continuous_pt⟩

lemma trace_apply (F : V3 → ℝ) (hF : Continuous F) (x : Sph) : trace F hF x = F (pt x) := rfl

/-- A continuous linear functional applied to a measurable vector is measurable. -/
lemma measurable_clm_apply {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {L : α → V3 →L[ℝ] ℝ} {v : α → V3} (hL : Continuous L)
    (hv : Measurable v) : Measurable fun a => L a (v a) := by
  have h : (fun a => L a (v a)) = fun a => ∑ i : Fin 3, v a i * L a (Pi.single i 1) := by
    funext a
    conv_lhs => rw [show v a = ∑ i : Fin 3, v a i • (Pi.single i 1 : V3) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul]
  rw [h]
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_pi_apply i |>.comp hv).mul
    ((hL.clm_apply continuous_const).measurable)

/-- Joint measurability of the Green kernel. -/
lemma measurable_gK_prod : Measurable fun p : Fit.E3 × Fit.E3 => gK p.1 p.2 := by
  have hc : Continuous fun p : Fit.E3 × Fit.E3 => dotE p.1 p.2 :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_fst).dotProduct
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have h1 : Measurable fun p : Fit.E3 × Fit.E3 => (1 - dotE p.1 p.2)⁻¹ :=
    (continuous_const.sub hc).measurable.inv
  have h2 : Continuous fun p : Fit.E3 × Fit.E3 => dotE p.1 p.2 • p.1 - p.2 :=
    (hc.smul continuous_fst).sub continuous_snd
  exact h1.smul h2.measurable

lemma continuous_pair_sph : Continuous fun p : Sph × Sph => ((p.1 : Fit.E3), (p.2 : Fit.E3)) :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

lemma measurable_gK_sph : Measurable fun p : Sph × Sph => gK (p.1 : Fit.E3) p.2 :=
  measurable_gK_prod.comp (f := fun p : Sph × Sph => ((p.1 : Fit.E3), (p.2 : Fit.E3)))
    continuous_pair_sph.measurable

lemma measurable_ofLp_gK_left (y : Fit.E3) :
    Measurable fun x : Sph => WithLp.ofLp (gK (x : Fit.E3) y) := by
  have h1 : Measurable fun x : Sph => gK (x : Fit.E3) y :=
    measurable_gK_prod.comp (f := fun x : Sph => ((x : Fit.E3), y))
      (continuous_subtype_val.prodMk continuous_const).measurable
  exact (PiLp.continuous_ofLp 2 _).measurable.comp (f := fun x : Sph => gK (x : Fit.E3) y) h1

lemma measurable_cross {α : Type*} [MeasurableSpace α] {u v : α → V3} (hu : Measurable u)
    (hv : Measurable v) : Measurable fun a => u a ⨯₃ v a :=
  (continuous_cross continuous_fst continuous_snd).measurable.comp
    (f := fun a => (u a, v a)) (hu.prodMk hv)

/-! ## 2. The Green representation formula at the north pole -/

/-- `cos θ n - e₃ = sin θ e_θ`. -/
lemma cos_nVec_sub_e3 (θ φ : ℝ) : cos θ • nVec θ φ - e3 = sin θ • eθ θ φ := by
  have h := sin_sq_add_cos_sq θ
  ext i; fin_cases i <;> simp [nVec, eθ, e3] <;> nlinarith

/-- `n × e_θ = e_φ`. -/
lemma nVec_cross_eθ (θ φ : ℝ) : nVec θ φ ⨯₃ eθ θ φ = eφ θ φ := by
  have h := sin_sq_add_cos_sq θ
  ext i; fin_cases i <;> simp [nVec, eθ, eφ, cross_apply]
  · linear_combination (-sin φ) * h
  · linear_combination (cos φ) * h
  · ring

/-- **The kernel at the north pole in spherical coordinates**:
`K(n(θ, φ), e₃) = sin θ/(1 - cos θ) e_θ`. -/
lemma ofLp_gK_skyPt_north (ω : ℝ × ℝ) :
    WithLp.ofLp (gK (skyPt ω) north) = ((1 - cos ω.1)⁻¹ * sin ω.1) • eθ ω.1 ω.2 := by
  unfold gK
  rw [dotE_comm, dotE_north]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, ofLp_skyPt, north_coe]
  rw [show (![0, 0, 1] : V3) = e3 from rfl, cos_nVec_sub_e3, smul_smul]

/-- The weighted integrand: `sin θ · Dh(n)[K(n, e₃)] = (1 + cos θ) Dh(n)[e_θ]` off the pole. -/
lemma sin_mul_dK_north (L : V3 →L[ℝ] ℝ) {p : ℝ × ℝ} (hp : p ∈ skyDomain) (h0 : p.1 ≠ 0) :
    sin p.1 * L (WithLp.ofLp (gK (skyPt p) north)) = (1 + cos p.1) * L (eθ p.1 p.2) := by
  rw [ofLp_gK_skyPt_north, map_smul, smul_eq_mul]
  have hc := cos_lt_one_of_mem hp h0
  rw [← sin_sq_div _ hc]
  field_simp

/-- The weighted curl integrand: `sin θ · Dh(n)[n × K(n, e₃)] = (1 + cos θ) Dh(n)[e_φ]`. -/
lemma sin_mul_dKcross_north (L : V3 →L[ℝ] ℝ) {p : ℝ × ℝ} (hp : p ∈ skyDomain) (h0 : p.1 ≠ 0) :
    sin p.1 * L (nVec p.1 p.2 ⨯₃ WithLp.ofLp (gK (skyPt p) north)) =
      (1 + cos p.1) * L (eφ p.1 p.2) := by
  rw [ofLp_gK_skyPt_north, LinearMap.map_smul_of_tower, nVec_cross_eθ, map_smul, smul_eq_mul]
  have hc := cos_lt_one_of_mem hp h0
  rw [← sin_sq_div _ hc]
  field_simp

section Ambient

variable {h : V3 → ℝ} (hh : ContDiff ℝ 1 h)
include hh

lemma continuous_fderiv_h : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero

lemma hasDerivAt_h_θ (θ φ : ℝ) :
    HasDerivAt (fun θ => h (nVec θ φ)) (fderiv ℝ h (nVec θ φ) (eθ θ φ)) θ :=
  ((hh.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_nVec_θ θ φ)

lemma hasDerivAt_h_φ (θ φ : ℝ) :
    HasDerivAt (fun φ => h (nVec θ φ)) (fderiv ℝ h (nVec θ φ) (sin θ • eφ θ φ)) φ :=
  ((hh.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_nVec_φ θ φ)

lemma continuous_dθ : Continuous fun p : ℝ × ℝ => fderiv ℝ h (nVec p.1 p.2) (eθ p.1 p.2) :=
  ((continuous_fderiv_h hh).comp continuous_nVec).clm_apply continuous_eθ

lemma continuous_dφ : Continuous fun p : ℝ × ℝ => fderiv ℝ h (nVec p.1 p.2) (eφ p.1 p.2) :=
  ((continuous_fderiv_h hh).comp continuous_nVec).clm_apply continuous_eφ

lemma continuous_h_nVec : Continuous fun p : ℝ × ℝ => h (nVec p.1 p.2) :=
  hh.continuous.comp continuous_nVec

/-- **Integration by parts in `θ`**:
`∫_0^π (1 + cos θ) ∂_θ h(n(θ, φ)) dθ = -2 h(e₃) + ∫_0^π sin θ h(n(θ, φ)) dθ`. -/
lemma ibp_θ (φ : ℝ) :
    ∫ θ in (0:ℝ)..π, (1 + cos θ) * fderiv ℝ h (nVec θ φ) (eθ θ φ) =
      -(2 * h e3) + ∫ θ in (0:ℝ)..π, sin θ * h (nVec θ φ) := by
  have hc : Continuous fun θ => fderiv ℝ h (nVec θ φ) (eθ θ φ) :=
    (continuous_dθ hh).comp (f := fun θ : ℝ => (θ, φ)) (continuous_id.prodMk continuous_const)
  have hu : ∀ θ ∈ uIcc (0:ℝ) π, HasDerivAt (fun θ => 1 + cos θ) (-sin θ) θ := fun θ _ => by
    simpa using (hasDerivAt_cos θ).const_add 1
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun θ _ => hasDerivAt_h_θ hh θ φ)
    (continuous_sin.neg.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have e : ∫ θ in (0:ℝ)..π, -sin θ * h (nVec θ φ) = -∫ θ in (0:ℝ)..π, sin θ * h (nVec θ φ) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext θ; ring
  rw [key, e, cos_pi, cos_zero, nVec_zero]
  ring

omit hh in
lemma integrable_uncurry {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    IntegrableOn (Function.uncurry F) (uIoc a b ×ˢ uIoc c d) :=
  integrableOn_uIoc_prod hF a b c d

/-- **The Green representation formula at the north pole**:
`∫ Dh(x)[K(x, e₃)] dσ(x)/(4π) = ⟨h⟩ - h(e₃)` for every ambient `C¹` function `h`. -/
theorem greenRep_north :
    ∫ x, fderiv ℝ h (pt x) (WithLp.ofLp (gK x north)) ∂skyMeasure =
      (∫ x, h (pt x) ∂skyMeasure) - h (pt north) := by
  rw [pt_north]
  have hm : Measurable fun x : Sph => fderiv ℝ h (pt x) (WithLp.ofLp (gK x north)) :=
    measurable_clm_apply ((continuous_fderiv_h hh).comp continuous_pt)
      (measurable_ofLp_gK_left _)
  rw [integral_skyMeasure hm.aestronglyMeasurable,
    integral_skyMeasure (f := fun x => h (pt x))
      (hh.continuous.comp continuous_pt).aestronglyMeasurable]
  simp only [pt_skyPt]
  have hG : Continuous fun p : ℝ × ℝ => (1 + cos p.1) * fderiv ℝ h (nVec p.1 p.2) (eθ p.1 p.2) :=
    (continuous_const.add (continuous_cos.comp continuous_fst)).mul (continuous_dθ hh)
  rw [integral_skyProb_of_sin_mul hG fun p hp h0 => sin_mul_dK_north _ hp h0,
    integral_skyProb (continuous_h_nVec hh).continuousOn]
  simp only
  have hsw1 := intervalIntegral_intervalIntegral_swap (a := 0) (b := π) (c := 0) (d := 2 * π)
    (F := fun θ φ => (1 + cos θ) * fderiv ℝ h (nVec θ φ) (eθ θ φ))
    (integrable_uncurry (F := fun θ φ => (1 + cos θ) * fderiv ℝ h (nVec θ φ) (eθ θ φ)) hG _ _ _ _)
  have hcs : Continuous fun p : ℝ × ℝ => sin p.1 * h (nVec p.1 p.2) :=
    (continuous_sin.comp continuous_fst).mul (continuous_h_nVec hh)
  have hsw2 := intervalIntegral_intervalIntegral_swap (a := 0) (b := π) (c := 0) (d := 2 * π)
    (F := fun θ φ => sin θ * h (nVec θ φ))
    (integrable_uncurry (F := fun θ φ => sin θ * h (nVec θ φ)) hcs _ _ _ _)
  rw [hsw1, hsw2]
  simp_rw [ibp_θ hh]
  have hint : IntervalIntegrable (fun φ => ∫ θ in (0:ℝ)..π, sin θ * h (nVec θ φ)) volume 0
      (2 * π) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun φ θ => sin θ * h (nVec θ φ))
      (hcs.comp (continuous_snd.prodMk continuous_fst)) 0 π).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

/-- **The curl companion at the north pole**: `∫ Dh(x)[x × K(x, e₃)] dσ(x)/(4π) = 0`. -/
theorem greenRep_curl_north :
    ∫ x, fderiv ℝ h (pt x) (pt x ⨯₃ WithLp.ofLp (gK x north)) ∂skyMeasure = 0 := by
  have hm : Measurable fun x : Sph => fderiv ℝ h (pt x) (pt x ⨯₃ WithLp.ofLp (gK x north)) := by
    have hcr : Measurable fun x : Sph => pt x ⨯₃ WithLp.ofLp (gK x north) :=
      measurable_cross continuous_pt.measurable (measurable_ofLp_gK_left _)
    exact measurable_clm_apply ((continuous_fderiv_h hh).comp continuous_pt) hcr
  rw [integral_skyMeasure hm.aestronglyMeasurable]
  simp only [pt_skyPt]
  have hG : Continuous fun p : ℝ × ℝ => (1 + cos p.1) * fderiv ℝ h (nVec p.1 p.2) (eφ p.1 p.2) :=
    (continuous_const.add (continuous_cos.comp continuous_fst)).mul (continuous_dφ hh)
  rw [integral_skyProb_of_sin_mul hG fun p hp h0 => sin_mul_dKcross_north _ hp h0]
  suffices h0 : ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π,
      (1 + cos θ) * fderiv ℝ h (nVec θ φ) (eφ θ φ) = 0 by
    rw [h0, mul_zero]
  have hφ : ∀ θ, sin θ * ∫ φ in (0:ℝ)..2 * π, fderiv ℝ h (nVec θ φ) (eφ θ φ) = 0 := fun θ => by
    have hc : Continuous fun φ => fderiv ℝ h (nVec θ φ) (eφ θ φ) :=
      (continuous_dφ hh).comp (f := fun φ : ℝ => (θ, φ)) (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_const_mul]
    have e : ∀ φ, sin θ * fderiv ℝ h (nVec θ φ) (eφ θ φ) =
        fderiv ℝ h (nVec θ φ) (sin θ • eφ θ φ) := fun φ => by rw [map_smul, smul_eq_mul]
    have hc' : Continuous fun φ => sin θ * fderiv ℝ h (nVec θ φ) (eφ θ φ) := continuous_const.mul hc
    have hi : IntervalIntegrable (fun φ => fderiv ℝ h (nVec θ φ) (sin θ • eφ θ φ)) volume 0
        (2 * π) := by
      simp_rw [← e]; exact hc'.intervalIntegrable _ _
    simp_rw [e]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hasDerivAt_h_φ hh θ φ) hi]
    rw [← zero_add (2 * π), nVec_periodic, sub_self]
  refine (intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ => ?_)).trans
    intervalIntegral.integral_zero
  rw [uIoc_of_le pi_pos.le] at hθ
  rw [intervalIntegral.integral_const_mul]
  rcases eq_or_lt_of_le hθ.2 with he | hlt
  · rw [he, cos_pi]; ring
  · have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 hlt).ne'
    have := hφ θ
    rw [mul_eq_zero] at this
    rw [this.resolve_left hs, mul_zero]

end Ambient

/-! ## 3. Transport to every sky point by orientation-preserving rotations -/

lemma rotY_cross (α : ℝ) (a b : V3) : rotY α (a ⨯₃ b) = rotY α a ⨯₃ rotY α b := by
  have hsc := sin_sq_add_cos_sq α
  ext i; fin_cases i <;> simp [rotY_apply, rotYf, cross_apply]
  · ring
  · linear_combination (a 0 * b 2 - a 2 * b 0) * hsc
  · ring

lemma rotZ_cross (α : ℝ) (a b : V3) : rotZ α (a ⨯₃ b) = rotZ α a ⨯₃ rotZ α b := by
  have hsc := sin_sq_add_cos_sq α
  ext i; fin_cases i <;> simp [rotZ_apply, rotZf, cross_apply]
  · ring
  · ring
  · linear_combination (a 1 * b 0 - a 0 * b 1) * hsc

/-- **Every sky point is the image of the north pole under a sky rotation that preserves the
cross product.** -/
theorem exists_skyRot_cross (x : Sph) : ∃ T : SkyRot, T.map north = x ∧
    ∀ a b : V3, T.R (a ⨯₃ b) = T.R a ⨯₃ T.R b := by
  obtain ⟨θ, φ, h⟩ := exists_nVec_eq (ofLp_dot_self x)
  refine ⟨(SkyRot.ofFam rotZFam φ).comp (SkyRot.ofFam rotYFam θ), Subtype.ext ?_, fun a b => ?_⟩
  · show WithLp.toLp 2 (rotZ φ (rotY θ (WithLp.ofLp (north : Fit.E3)))) = (x : Fit.E3)
    rw [north_coe, rotZ_rotY_north, h]
  · show rotZ φ (rotY θ (a ⨯₃ b)) = rotZ φ (rotY θ a) ⨯₃ rotZ φ (rotY θ b)
    rw [rotY_cross, rotZ_cross]

lemma pt_map (T : SkyRot) (x : Sph) : pt (T.map x) = T.R (pt x) := rfl

section Transport

variable {h : V3 → ℝ} (hh : ContDiff ℝ 1 h)
include hh

lemma fderiv_comp_clm (R : V3 →L[ℝ] V3) (v : V3) :
    fderiv ℝ (fun w => h (R w)) v = (fderiv ℝ h (R v)).comp R :=
  (((hh.differentiable one_ne_zero) (R v)).hasFDerivAt.comp v R.hasFDerivAt).fderiv

lemma contDiff_comp_clm (R : V3 →L[ℝ] V3) : ContDiff ℝ 1 fun w => h (R w) := hh.comp R.contDiff

/-- **The Green representation formula**: for every ambient `C¹` function `h` and every sky point
`y`, `∫ Dh(x)[K(x, y)] dσ(x)/(4π) = ⟨h⟩ - h(y)`. -/
theorem greenRep (y : Sph) :
    ∫ x, fderiv ℝ h (pt x) (WithLp.ofLp (gK x y)) ∂skyMeasure =
      (∫ x, h (pt x) ∂skyMeasure) - h (pt y) := by
  obtain ⟨T, rfl, -⟩ := exists_skyRot_cross y
  rw [← T.integral_comp (fun x => fderiv ℝ h (pt x) (WithLp.ofLp (gK x (T.map north))))]
  have e : ∀ x : Sph,
      fderiv ℝ h (pt (T.map x)) (WithLp.ofLp (gK (T.map x) (T.map north))) =
        fderiv ℝ (fun w => h (T.R w)) (pt x) (WithLp.ofLp (gK x north)) := fun x => by
    rw [fderiv_comp_clm hh]
    simp only [SkyRot.map_coe, gK_equiv T.R T.hdot, ofLp_liftE]
    rfl
  simp_rw [e]
  rw [greenRep_north (contDiff_comp_clm hh T.R), ← T.integral_comp (fun x => h (pt x))]
  rfl

/-- **The curl companion of the representation formula**: `∫ Dh(x)[x × K(x, y)] dσ(x) = 0`. -/
theorem greenRep_curl (y : Sph) :
    ∫ x, fderiv ℝ h (pt x) (pt x ⨯₃ WithLp.ofLp (gK x y)) ∂skyMeasure = 0 := by
  obtain ⟨T, rfl, hT⟩ := exists_skyRot_cross y
  rw [← T.integral_comp
    (fun x => fderiv ℝ h (pt x) (pt x ⨯₃ WithLp.ofLp (gK x (T.map north))))]
  have e : ∀ x : Sph,
      fderiv ℝ h (pt (T.map x)) (pt (T.map x) ⨯₃ WithLp.ofLp (gK (T.map x) (T.map north))) =
        fderiv ℝ (fun w => h (T.R w)) (pt x) (pt x ⨯₃ WithLp.ofLp (gK x north)) := fun x => by
    rw [fderiv_comp_clm hh]
    simp only [SkyRot.map_coe, gK_equiv T.R T.hdot, ofLp_liftE]
    rw [ContinuousLinearMap.comp_apply, hT]
    rfl
  simp_rw [e]
  exact greenRep_curl_north (contDiff_comp_clm hh T.R)

end Transport

/-! ## 4. The weak equations for every continuous source (Fubini) -/

/-- `ofLp` as a continuous linear map. -/
def ofLpL : Fit.E3 →L[ℝ] V3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap

lemma ofLpL_apply (v : Fit.E3) : ofLpL v = WithLp.ofLp v := rfl

lemma norm_ofLp_le (v : Fit.E3) : ‖WithLp.ofLp v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => PiLp.norm_apply_le v i

lemma integrable_of_continuous {g : Sph → ℝ} (hg : Continuous g) : Integrable g skyMeasure :=
  integrableOn_univ.1 (hg.continuousOn.integrableOn_compact isCompact_univ)

lemma measurable_ofLp_gK_sph :
    Measurable fun p : Sph × Sph => WithLp.ofLp (gK (p.1 : Fit.E3) p.2) :=
  (PiLp.continuous_ofLp 2 _).measurable.comp
    (f := fun p : Sph × Sph => gK (p.1 : Fit.E3) p.2) measurable_gK_sph

/-- The kernel norm is integrable on `𝕊² × 𝕊²`. -/
lemma integrable_norm_gK_prod :
    Integrable (fun p : Sph × Sph => ‖gK (p.1 : Fit.E3) p.2‖) (skyMeasure.prod skyMeasure) := by
  rw [integrable_prod_iff measurable_gK_sph.norm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => (integrable_gK x).norm, ?_⟩
  simp only [norm_norm]
  have e : (fun x : Sph => ∫ y, ‖gK (x : Fit.E3) y‖ ∂skyMeasure) =
      fun _ => ∫ y, ‖gK north y‖ ∂skyMeasure := funext fun x => integral_norm_of_equiv gK_equiv x
  rw [e]
  exact integrable_const _

/-- **Fubini for the Green operator against a field of covectors**: for a bounded measurable
family `Λ x` of covectors, `∫ Λ_x[G f(x)] = ∫ f(y) ∫ Λ_x[K(x, y)] dσ(x) dσ(y)`. -/
theorem integral_clm_greenOp (Λ : Sph → V3 →L[ℝ] ℝ) {C : ℝ} (hΛb : ∀ x, ‖Λ x‖ ≤ C)
    (hΛm : Measurable fun p : Sph × Sph => Λ p.1 (WithLp.ofLp (gK (p.1 : Fit.E3) p.2)))
    (f : SF) :
    ∫ x, Λ x (WithLp.ofLp (greenOp f x)) ∂skyMeasure =
      ∫ y, f y * ∫ x, Λ x (WithLp.ofLp (gK x y)) ∂skyMeasure ∂skyMeasure := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hΛb north)
  have h1 : ∀ x, Λ x (WithLp.ofLp (greenOp f x)) =
      ∫ y, f y * Λ x (WithLp.ofLp (gK x y)) ∂skyMeasure := fun x => by
    rw [greenOp_apply]
    have hi := integrable_smul_kernel f (integrable_gK x)
    have e := ((Λ x).comp ofLpL).integral_comp_comm hi
    simp only [ContinuousLinearMap.comp_apply, ofLpL_apply, map_smul, smul_eq_mul] at e
    exact e.symm
  rw [integral_congr_ae (ae_of_all _ h1)]
  have hint : Integrable (uncurry fun x y => f y * Λ x (WithLp.ofLp (gK (x : Fit.E3) y)))
      (skyMeasure.prod skyMeasure) := by
    have hmeas : AEStronglyMeasurable
        (uncurry fun x y => f y * Λ x (WithLp.ofLp (gK (x : Fit.E3) y)))
        (skyMeasure.prod skyMeasure) :=
      ((f.continuous.comp continuous_snd).measurable.mul hΛm).aestronglyMeasurable
    refine (integrable_norm_gK_prod.const_mul (‖f‖ * C)).mono' hmeas (ae_of_all _ fun p => ?_)
    show ‖f p.2 * Λ p.1 (WithLp.ofLp (gK (p.1 : Fit.E3) p.2))‖ ≤
      ‖f‖ * C * ‖gK (p.1 : Fit.E3) p.2‖
    rw [norm_mul]
    have h2 : ‖Λ p.1 (WithLp.ofLp (gK (p.1 : Fit.E3) p.2))‖ ≤ C * ‖gK (p.1 : Fit.E3) p.2‖ :=
      ((Λ p.1).le_opNorm _).trans (mul_le_mul (hΛb _) (norm_ofLp_le _) (norm_nonneg _) hC)
    calc ‖f p.2‖ * ‖Λ p.1 (WithLp.ofLp (gK (p.1 : Fit.E3) p.2))‖
        ≤ ‖f‖ * (C * ‖gK (p.1 : Fit.E3) p.2‖) :=
          mul_le_mul (f.norm_coe_le_norm _) h2 (norm_nonneg _) (norm_nonneg _)
      _ = ‖f‖ * C * ‖gK (p.1 : Fit.E3) p.2‖ := by ring
  rw [integral_integral_swap hint]
  simp_rw [MeasureTheory.integral_const_mul]

/-- The cross product with `u` as a continuous linear map. -/
def crossL (u : V3) : V3 →L[ℝ] V3 := LinearMap.toContinuousLinearMap (crossProduct u)

lemma crossL_apply (u v : V3) : crossL u v = u ⨯₃ v := rfl

lemma norm_crossL_pt_le (x : Sph) : ‖crossL (pt x)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [crossL_apply]
  have hx : ∀ i, |pt x i| ≤ 1 := abs_coord_le x
  have hv : ∀ i, |v i| ≤ ‖v‖ := fun i => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have key : ∀ a b c d : ℝ, |a| ≤ 1 → |b| ≤ 1 → |c| ≤ ‖v‖ → |d| ≤ ‖v‖ →
      |a * c - b * d| ≤ 2 * ‖v‖ := fun a b c d ha hb hc hd => by
    calc |a * c - b * d| ≤ |a * c| + |b * d| := abs_sub _ _
      _ = |a| * |c| + |b| * |d| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := by gcongr
      _ = 2 * ‖v‖ := by ring
  fin_cases i <;> simp only [cross_apply] <;> exact key _ _ _ _ (hx _) (hx _) (hv _) (hv _)

section Weak

variable {h : V3 → ℝ} (hh : ContDiff ℝ 1 h)
include hh

lemma exists_bound_fderiv : ∃ C, ∀ x : Sph, ‖fderiv ℝ h (pt x)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Sph)).exists_bound_of_continuousOn
    ((continuous_fderiv_h hh).comp continuous_pt).continuousOn
  exact ⟨C, fun x => by simpa using hC x (mem_univ x)⟩

/-- **The weak divergence equation for every continuous source**:
`∫ Dh(x)[G f(x)] dσ(x)/(4π) = ⟨f⟩⟨h⟩ - ⟨f h⟩` for every ambient `C¹` function `h`, i.e.
`div_S (G f) = f - ⟨f⟩` in the sense of distributions. -/
theorem weak_div_greenOp (f : SF) :
    ∫ x, fderiv ℝ h (pt x) (WithLp.ofLp (greenOp f x)) ∂skyMeasure =
      (∫ y, f y ∂skyMeasure) * (∫ x, h (pt x) ∂skyMeasure) -
        ∫ y, f y * h (pt y) ∂skyMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_fderiv hh
  have hm : Measurable fun p : Sph × Sph =>
      fderiv ℝ h (pt p.1) (WithLp.ofLp (gK (p.1 : Fit.E3) p.2)) :=
    measurable_clm_apply ((continuous_fderiv_h hh).comp (continuous_pt.comp continuous_fst))
      measurable_ofLp_gK_sph
  rw [integral_clm_greenOp (fun x => fderiv ℝ h (pt x)) hC hm f]
  simp_rw [greenRep hh, mul_sub]
  have i1 : Integrable (fun y => f y * ∫ x, h (pt x) ∂skyMeasure) skyMeasure :=
    integrable_of_continuous (f.continuous.mul continuous_const)
  have i2 : Integrable (fun y => f y * h (pt y)) skyMeasure :=
    integrable_of_continuous (f.continuous.mul (hh.continuous.comp continuous_pt))
  rw [integral_sub i1 i2, MeasureTheory.integral_mul_const]

/-- **The weak curl equation for every continuous source**: `∫ Dh(x)[x × G f(x)] = 0`, i.e.
`curl_S (G f) = 0` in the sense of distributions. -/
theorem weak_curl_greenOp (f : SF) :
    ∫ x, fderiv ℝ h (pt x) (pt x ⨯₃ WithLp.ofLp (greenOp f x)) ∂skyMeasure = 0 := by
  obtain ⟨C, hC⟩ := exists_bound_fderiv hh
  have hb : ∀ x, ‖(fderiv ℝ h (pt x)).comp (crossL (pt x))‖ ≤ C * 2 := fun x =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hC x) (norm_crossL_pt_le x) (norm_nonneg _)
        ((norm_nonneg _).trans (hC x)))
  have hm : Measurable fun p : Sph × Sph =>
      fderiv ℝ h (pt p.1) (pt p.1 ⨯₃ WithLp.ofLp (gK (p.1 : Fit.E3) p.2)) :=
    measurable_clm_apply ((continuous_fderiv_h hh).comp (continuous_pt.comp continuous_fst))
      (measurable_cross (continuous_pt.comp continuous_fst).measurable measurable_ofLp_gK_sph)
  have e := integral_clm_greenOp (fun x => (fderiv ℝ h (pt x)).comp (crossL (pt x))) hb
    (hΛm := hm) f
  simp only [ContinuousLinearMap.comp_apply, crossL_apply] at e
  rw [e]
  simp_rw [greenRep_curl hh, mul_zero, integral_zero]

end Weak

/-! ## 5. From the weak to the pointwise equations -/

lemma nVec_cross_eφ (θ φ : ℝ) : nVec θ φ ⨯₃ eφ θ φ = -eθ θ φ := by
  have h := sin_sq_add_cos_sq φ
  ext i; fin_cases i <;> simp [nVec, eθ, eφ, cross_apply]
  · linear_combination sin θ * h

lemma map_tangent_decomp (L : V3 →L[ℝ] ℝ) {v : V3} (θ φ : ℝ) (hv : v ⬝ᵥ nVec θ φ = 0) :
    L v = (v ⬝ᵥ eθ θ φ) * L (eθ θ φ) + (v ⬝ᵥ eφ θ φ) * L (eφ θ φ) := by
  have hd := (frameS θ φ).decomp v
  rw [hv, zero_smul, add_zero] at hd
  conv_lhs => rw [hd]
  simp only [map_add, map_smul, smul_eq_mul]

lemma cross_tangent (θ φ : ℝ) {v : V3} (hv : v ⬝ᵥ nVec θ φ = 0) :
    nVec θ φ ⨯₃ v = (v ⬝ᵥ eθ θ φ) • eφ θ φ - (v ⬝ᵥ eφ θ φ) • eθ θ φ := by
  have hd := (frameS θ φ).decomp v
  rw [hv, zero_smul, add_zero] at hd
  conv_lhs => rw [hd]
  rw [map_add, map_smul, map_smul, nVec_cross_eθ, nVec_cross_eφ, smul_neg, ← sub_eq_add_neg]

lemma continuous_divA {B : V3 → V3} (hB : ContDiff ℝ 1 B) : Continuous (divA B) := by
  have hf := hB.continuous_fderiv one_ne_zero
  unfold divA
  refine Continuous.sub (continuous_finsetSum _ fun i _ => ?_) ?_
  · exact (continuous_apply i).comp (hf.clm_apply continuous_const)
  · exact (hf.clm_apply continuous_id).dotProduct continuous_id

lemma continuous_curlA {B : V3 → V3} (hB : ContDiff ℝ 1 B) : Continuous (curlA B) := by
  have hf := hB.continuous_fderiv one_ne_zero
  have hc : ∀ i j : Fin 3, Continuous fun x => fderiv ℝ B x (Pi.single j 1) i := fun i j =>
    (continuous_apply i).comp (hf.clm_apply continuous_const)
  unfold curlA curlVec
  refine Continuous.dotProduct ?_ continuous_id
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact (hc 2 1).sub (hc 1 2)
  · exact (hc 0 2).sub (hc 2 0)
  · exact (hc 1 0).sub (hc 0 1)

section Stokes

variable {h : V3 → ℝ} {B : V3 → V3} (hh : ContDiff ℝ 1 h) (hB : ContDiff ℝ 1 B)
  (htan : ∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0)
include hh hB

lemma hasFDerivAt_smul_field (x : V3) :
    HasFDerivAt (fun y => h y • B y) (h x • fderiv ℝ B x + (fderiv ℝ h x).smulRight (B x)) x :=
  ((hh.differentiable one_ne_zero) x).hasFDerivAt.smul
    ((hB.differentiable one_ne_zero) x).hasFDerivAt

include htan in
/-- `div_S (h B) = h div_S B + Dh[B]` for a tangent field. -/
lemma divS_smul_field (θ φ : ℝ) :
    divS (fun y => h y • B y) θ φ =
      h (nVec θ φ) * divS B θ φ + fderiv ℝ h (nVec θ φ) (B (nVec θ φ)) := by
  unfold divS
  rw [(hasFDerivAt_smul_field hh hB _).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  rw [map_tangent_decomp _ θ φ (htan _ (nVec_dot_self θ φ))]
  ring

include htan in
/-- `curl_S (h B) = h curl_S B - Dh[n × B]` for a tangent field. -/
lemma curlS_smul_field (θ φ : ℝ) :
    curlS (fun y => h y • B y) θ φ =
      h (nVec θ φ) * curlS B θ φ - fderiv ℝ h (nVec θ φ) (nVec θ φ ⨯₃ B (nVec θ φ)) := by
  unfold curlS
  rw [(hasFDerivAt_smul_field hh hB _).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  rw [cross_tangent θ φ (htan _ (nVec_dot_self θ φ)), map_sub, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  ring

lemma integrable_h_divS :
    Integrable (fun ω : ℝ × ℝ => h (nVec ω.1 ω.2) * divS B ω.1 ω.2) skyProb :=
  integrable_skyProb ((continuous_h_nVec hh).mul (continuous_divS hB)).continuousOn

lemma integrable_h_curlS :
    Integrable (fun ω : ℝ × ℝ => h (nVec ω.1 ω.2) * curlS B ω.1 ω.2) skyProb :=
  integrable_skyProb ((continuous_h_nVec hh).mul (continuous_curlS hB)).continuousOn

lemma continuous_dh_B : Continuous fun ω : ℝ × ℝ => fderiv ℝ h (nVec ω.1 ω.2) (B (nVec ω.1 ω.2)) :=
  ((continuous_fderiv_h hh).comp continuous_nVec).clm_apply (hB.continuous.comp continuous_nVec)

lemma continuous_dh_crossB :
    Continuous fun ω : ℝ × ℝ =>
      fderiv ℝ h (nVec ω.1 ω.2) (nVec ω.1 ω.2 ⨯₃ B (nVec ω.1 ω.2)) :=
  ((continuous_fderiv_h hh).comp continuous_nVec).clm_apply
    (continuous_cross continuous_nVec (hB.continuous.comp continuous_nVec))

include htan in
/-- **Stokes, weak divergence form**: `⟨h div_S B⟩ = -⟨Dh[B]⟩` for a tangent `C¹` field. -/
theorem integral_mul_divS :
    ∫ ω, h (nVec ω.1 ω.2) * divS B ω.1 ω.2 ∂skyProb =
      -∫ ω, fderiv ℝ h (nVec ω.1 ω.2) (B (nVec ω.1 ω.2)) ∂skyProb := by
  have hhB : ContDiff ℝ 1 fun y => h y • B y := hh.smul hB
  have htan' : ∀ x : V3, x ⬝ᵥ x = 1 → (h x • B x) ⬝ᵥ x = 0 := fun x hx => by
    rw [smul_dotProduct, htan x hx, smul_zero]
  have key := integral_divS_skyProb hhB htan'
  simp_rw [divS_smul_field hh hB htan] at key
  have e := integral_add (integrable_h_divS hh hB)
    (integrable_skyProb (continuous_dh_B hh hB).continuousOn)
  rw [e] at key
  linarith

include htan in
/-- **Stokes, weak curl form**: `⟨h curl_S B⟩ = ⟨Dh[n × B]⟩` for a tangent `C¹` field. -/
theorem integral_mul_curlS :
    ∫ ω, h (nVec ω.1 ω.2) * curlS B ω.1 ω.2 ∂skyProb =
      ∫ ω, fderiv ℝ h (nVec ω.1 ω.2) (nVec ω.1 ω.2 ⨯₃ B (nVec ω.1 ω.2)) ∂skyProb := by
  have hhB : ContDiff ℝ 1 fun y => h y • B y := hh.smul hB
  have key := integral_curlS_skyProb hhB
  simp_rw [curlS_smul_field hh hB htan] at key
  have e := integral_sub (integrable_h_curlS hh hB)
    (integrable_skyProb (continuous_dh_crossB hh hB).continuousOn)
  rw [e] at key
  linarith

end Stokes

/-- **Spherical coordinates on the closed rectangle are onto the sphere.** -/
theorem exists_skyDomain_eq (x : Sph) : ∃ p ∈ skyDomain, skyPt p = x := by
  set v := pt x
  have hv : v ⬝ᵥ v = 1 := pt_dot_self x
  rw [dot3] at hv
  set z : ℂ := ⟨v 0, v 1⟩
  have hz : ‖z‖ = Real.sqrt (1 - v 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1; linarith
  have h2 : v 2 ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  have hlo : -1 ≤ v 2 := by nlinarith
  have hhi : v 2 ≤ 1 := by nlinarith
  have hs : sin (Real.arccos (v 2)) = ‖z‖ := by rw [Real.sin_arccos, hz]
  have hθ : Real.arccos (v 2) ∈ Icc 0 π := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hnv : ∀ φ, cos φ = cos (Complex.arg z) → sin φ = sin (Complex.arg z) →
      skyPt (Real.arccos (v 2), φ) = x := fun φ hc hsn => by
    apply Subtype.ext
    show WithLp.toLp 2 (nVec (Real.arccos (v 2)) φ) = (x : Fit.E3)
    have e : nVec (Real.arccos (v 2)) φ = v := by
      ext i; fin_cases i
      · show sin (Real.arccos (v 2)) * cos φ = v 0
        rw [hc, hs, Complex.norm_mul_cos_arg]
      · show sin (Real.arccos (v 2)) * sin φ = v 1
        rw [hsn, hs, Complex.norm_mul_sin_arg]
      · show cos (Real.arccos (v 2)) = v 2
        exact Real.cos_arccos hlo hhi
    rw [e]
  rcases le_or_gt 0 (Complex.arg z) with ha | ha
  · refine ⟨(Real.arccos (v 2), Complex.arg z), ⟨hθ, ha, ?_⟩, hnv _ rfl rfl⟩
    linarith [Complex.arg_le_pi z, pi_pos]
  · refine ⟨(Real.arccos (v 2), Complex.arg z + 2 * π), ⟨hθ, ?_, ?_⟩,
      hnv _ (cos_add_two_pi _) (sin_add_two_pi _)⟩
    · linarith [Complex.neg_pi_lt_arg z]
    · linarith

/-- **Positivity of the sky measure**: a continuous function with `⟨g²⟩ = 0` vanishes. -/
theorem eq_zero_of_integral_sq {g : Sph → ℝ} (hg : Continuous g)
    (h0 : ∫ x, g x ^ 2 ∂skyMeasure = 0) (x : Sph) : g x = 0 := by
  have hgc : Continuous fun p : ℝ × ℝ => g (skyPt p) := hg.comp continuous_skyPt
  have hGc : Continuous fun p : ℝ × ℝ => (skyDens p : ℝ) * g (skyPt p) ^ 2 :=
    continuous_skyDens.mul (hgc.pow 2)
  have h1 : ∫ p in skyDomain, (skyDens p : ℝ) * g (skyPt p) ^ 2 = 0 := by
    rw [← integral_skyProb_eq (fun p => g (skyPt p) ^ 2),
      ← integral_skyMeasure (f := fun x => g x ^ 2) (hg.pow 2).aestronglyMeasurable]
    exact h0
  have hGnn : ∀ p : ℝ × ℝ, 0 ≤ (skyDens p : ℝ) * g (skyPt p) ^ 2 := fun p =>
    mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hGnn)
    (hGc.continuousOn.integrableOn_compact isCompact_skyDomain)).1 h1
  set U : Set (ℝ × ℝ) := Ioo 0 π ×ˢ Ioo 0 (2 * π)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUs : U ⊆ skyDomain := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hae' : (fun p : ℝ × ℝ => (skyDens p : ℝ) * g (skyPt p) ^ 2) =ᵐ[volume.restrict U] 0 :=
    ae_restrict_of_ae_restrict_of_subset hUs hae
  have heq := Measure.eqOn_open_of_ae_eq hae' hU hGc.continuousOn continuousOn_const
  have hzero : ∀ p ∈ U, g (skyPt p) = 0 := fun p hp => by
    have h2 := heq hp
    simp only [Pi.zero_apply] at h2
    have hs : 0 < (skyDens p : ℝ) := by
      rw [skyDens_coe (hUs hp)]
      exact div_pos (sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2) (by positivity)
    have h3 := (mul_eq_zero.1 h2).resolve_left hs.ne'
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
  have hcl : closure U = skyDomain := by
    rw [closure_prod_eq, closure_Ioo pi_pos.ne, closure_Ioo (by positivity : (0:ℝ) ≠ 2 * π)]
    rfl
  obtain ⟨p, hp, rfl⟩ := exists_skyDomain_eq x
  rw [← hcl] at hp
  exact (isClosed_eq hgc continuous_const).closure_subset_iff.2 hzero hp

/-- **The fundamental lemma on the sky**: a continuous function orthogonal to every `C¹` trace
vanishes. -/
theorem eq_zero_of_forall_c1 {D : SF}
    (hD : ∀ h : V3 → ℝ, ContDiff ℝ 1 h → ∫ x, D x * h (pt x) ∂skyMeasure = 0) : D = 0 := by
  set Φ : SF → ℝ := fun g => ∫ x, D x * g x ∂skyMeasure
  have hint : ∀ g : SF, Integrable (fun x => D x * g x) skyMeasure := fun g =>
    integrable_of_continuous (D.continuous.mul g.continuous)
  have hA : ∀ g ∈ c1Alg, Φ g = 0 := by
    rintro g ⟨h, hh, e⟩
    simp only [Φ, e]
    exact hD h hh
  have hsub : ∀ g g' : SF, Φ g - Φ g' = Φ (g - g') := fun g g' => by
    simp only [Φ, ContinuousMap.sub_apply, mul_sub]
    exact (integral_sub (hint g) (hint g')).symm
  have hb : ∀ g : SF, |Φ g| ≤ ‖D‖ * ‖g‖ := fun g => by
    have h1 := norm_integral_le_of_norm_le_const (μ := skyMeasure) (f := fun x => D x * g x)
      (C := ‖D‖ * ‖g‖) (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul (D.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _)
          (norm_nonneg _))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1
  have key : Φ D = 0 := by
    by_contra hne
    have hδ : 0 < |Φ D| := abs_pos.2 hne
    set ε := |Φ D| / (2 * (‖D‖ + 1))
    have hε : 0 < ε := by positivity
    obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      c1Alg c1Alg_separates D D.continuous ε hε
    have hn : ‖D - (g : SF)‖ ≤ ε :=
      (ContinuousMap.norm_le _ hε.le).2 fun x => by
        rw [ContinuousMap.sub_apply, norm_sub_rev]; exact (hg x).le
    have h1 := hb (D - (g : SF))
    rw [← hsub, hA g g.2, sub_zero] at h1
    have h2 : ‖D‖ * ‖D - (g : SF)‖ ≤ ‖D‖ * ε := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    have h3 : ‖D‖ * ε < |Φ D| := by
      simp only [ε]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg D]
    linarith
  have hsq : ∫ x, D x ^ 2 ∂skyMeasure = 0 := by
    simpa only [Φ, sq] using key
  ext x
  exact eq_zero_of_integral_sq D.continuous hsq x

/-- The sky mean against `skyMeasure`. -/
lemma integral_eq_avg (f : SF) : ∫ x, f x ∂skyMeasure = avg f :=
  integral_skyMeasure f.continuous.aestronglyMeasurable

section Strong

variable {B : V3 → V3} (hB : ContDiff ℝ 1 B) (htan : ∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0)
  {f : SF} (htr : ∀ x : Sph, WithLp.toLp 2 (B (pt x)) = greenOp f x)
include hB htan htr

omit hB htan in
lemma B_pt_eq (x : Sph) : B (pt x) = WithLp.ofLp (greenOp f x) := by
  rw [← htr x]

/-- **The pointwise divergence equation**: if `G f` is the trace of an ambient `C¹` tangent field
`B`, then `div_S B = f - ⟨f⟩` at every point of the sky. -/
theorem divS_eq_of_trace_greenOp (θ φ : ℝ) : divS B θ φ = f (skyPt (θ, φ)) - avg f := by
  set D : SF := ⟨fun x => divA B (pt x) - (f x - avg f),
    ((continuous_divA hB).comp continuous_pt).sub (f.continuous.sub continuous_const)⟩
  suffices hD : D = 0 by
    have := congrArg (fun g : SF => g (skyPt (θ, φ))) hD
    simp only [D, ContinuousMap.coe_mk, ContinuousMap.zero_apply] at this
    rw [divS_eq_divA]
    exact sub_eq_zero.1 this
  refine eq_zero_of_forall_c1 fun h hh => ?_
  have ec : Continuous fun x : Sph => D x * h (pt x) :=
    D.continuous.mul (hh.continuous.comp continuous_pt)
  rw [integral_skyMeasure (f := fun x => D x * h (pt x)) ec.aestronglyMeasurable]
  have e1 : ∀ ω : ℝ × ℝ, D (skyPt ω) * h (pt (skyPt ω)) =
      h (nVec ω.1 ω.2) * divS B ω.1 ω.2 - (f (skyPt ω) - avg f) * h (nVec ω.1 ω.2) := fun ω => by
    simp only [D, ContinuousMap.coe_mk, pt_skyPt, divS_eq_divA]
    ring
  simp_rw [e1]
  have i2 : Integrable (fun ω : ℝ × ℝ => (f (skyPt ω) - avg f) * h (nVec ω.1 ω.2)) skyProb :=
    integrable_skyProb (((f.continuous.comp continuous_skyPt).sub continuous_const).mul
      (continuous_h_nVec hh)).continuousOn
  rw [integral_sub (integrable_h_divS hh hB) i2, integral_mul_divS hh hB htan]
  have e2 : ∫ ω, fderiv ℝ h (nVec ω.1 ω.2) (B (nVec ω.1 ω.2)) ∂skyProb =
      ∫ x, fderiv ℝ h (pt x) (WithLp.ofLp (greenOp f x)) ∂skyMeasure := by
    rw [integral_skyMeasure (f := fun x => fderiv ℝ h (pt x) (WithLp.ofLp (greenOp f x)))
      (((continuous_fderiv_h hh).comp continuous_pt).clm_apply
        ((PiLp.continuous_ofLp 2 _).comp (greenOp f).continuous)).aestronglyMeasurable]
    congr 1; funext ω
    rw [← B_pt_eq htr]
    rfl
  rw [e2, weak_div_greenOp hh, integral_eq_avg]
  have e3 : ∫ ω, (f (skyPt ω) - avg f) * h (nVec ω.1 ω.2) ∂skyProb =
      ∫ y, f y * h (pt y) ∂skyMeasure - avg f * ∫ x, h (pt x) ∂skyMeasure := by
    have i3 : Integrable (fun ω : ℝ × ℝ => f (skyPt ω) * h (nVec ω.1 ω.2)) skyProb :=
      integrable_skyProb ((f.continuous.comp continuous_skyPt).mul
        (continuous_h_nVec hh)).continuousOn
    have i4 : Integrable (fun ω : ℝ × ℝ => avg f * h (nVec ω.1 ω.2)) skyProb :=
      integrable_skyProb (continuous_const.mul (continuous_h_nVec hh)).continuousOn
    simp_rw [sub_mul]
    rw [integral_sub i3 i4, MeasureTheory.integral_const_mul,
      integral_skyMeasure (f := fun y => f y * h (pt y))
        (f.continuous.mul (hh.continuous.comp continuous_pt)).aestronglyMeasurable,
      integral_skyMeasure (f := fun x => h (pt x)) (hh.continuous.comp continuous_pt).aestronglyMeasurable]
    rfl
  rw [e3]
  ring

/-- **The pointwise curl equation**: if `G f` is the trace of an ambient `C¹` tangent field `B`,
then `curl_S B = 0` at every point of the sky. -/
theorem curlS_eq_of_trace_greenOp (θ φ : ℝ) : curlS B θ φ = 0 := by
  set D : SF := ⟨fun x => curlA B (pt x), (continuous_curlA hB).comp continuous_pt⟩
  suffices hD : D = 0 by
    have := congrArg (fun g : SF => g (skyPt (θ, φ))) hD
    simp only [D, ContinuousMap.coe_mk, ContinuousMap.zero_apply] at this
    rw [curlS_eq_curlA]
    exact this
  refine eq_zero_of_forall_c1 fun h hh => ?_
  have ec : Continuous fun x : Sph => D x * h (pt x) :=
    D.continuous.mul (hh.continuous.comp continuous_pt)
  rw [integral_skyMeasure (f := fun x => D x * h (pt x)) ec.aestronglyMeasurable]
  have e1 : ∀ ω : ℝ × ℝ, D (skyPt ω) * h (pt (skyPt ω)) =
      h (nVec ω.1 ω.2) * curlS B ω.1 ω.2 := fun ω => by
    simp only [D, ContinuousMap.coe_mk, pt_skyPt, curlS_eq_curlA]
    ring
  simp_rw [e1]
  rw [integral_mul_curlS hh hB htan]
  have e2 : ∫ ω, fderiv ℝ h (nVec ω.1 ω.2) (nVec ω.1 ω.2 ⨯₃ B (nVec ω.1 ω.2)) ∂skyProb =
      ∫ x, fderiv ℝ h (pt x) (pt x ⨯₃ WithLp.ofLp (greenOp f x)) ∂skyMeasure := by
    rw [integral_skyMeasure (f := fun x => fderiv ℝ h (pt x) (pt x ⨯₃ WithLp.ofLp (greenOp f x)))
      (((continuous_fderiv_h hh).comp continuous_pt).clm_apply
        (continuous_cross continuous_pt ((PiLp.continuous_ofLp 2 _).comp
          (greenOp f).continuous))).aestronglyMeasurable]
    congr 1; funext ω
    rw [← B_pt_eq htr]
    rfl
  rw [e2, weak_curl_greenOp hh]

end Strong

/-! ## 6. Regularity by the rotation trick -/

lemma pt_mem_S2 (x : Sph) : pt x ∈ S2 := ofLp_dot_self x

lemma contDiffOn_integral_weight_nonneg {U : Set V3} (hU : IsOpen U) {Φ : V3 → V3 → ℝ}
    {k : ℕ∞} (hΦ : ContDiffOn ℝ k (uncurry Φ) (U ×ˢ univ)) {w : Sph → ℝ} (hwm : Measurable w)
    (hwi : Integrable w skyMeasure) (hw0 : ∀ y, 0 ≤ w y) :
    ContDiffOn ℝ k (fun n => ∫ y, Φ n (pt y) * w y ∂skyMeasure) U := by
  set μw : Measure Sph := skyMeasure.withDensity fun y => ((w y).toNNReal : ENNReal)
  set ν : Measure V3 := Measure.map pt μw
  have hS2 : MeasurableSet S2 := isCompact_S2.isClosed.measurableSet
  have hnull : ν S2ᶜ = 0 := by
    rw [Measure.map_apply continuous_pt.measurable hS2.compl]
    have : pt ⁻¹' S2ᶜ = ∅ := by
      ext y; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact pt_mem_S2 y
    rw [this, measure_empty]
  have hrestr : ν.restrict S2 = ν :=
    Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hnull |>.mono
      fun z hz => by simpa using hz)
  have hfin : ν S2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ S2))
    rw [Measure.map_apply continuous_pt.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hwi.lintegral_lt_top.ne
  have key := ContDiffOn.parametric_integral (μ := ν) hU isCompact_S2 subset_rfl
    (hΦ.mono (prod_mono subset_rfl (subset_univ _))) hfin
  refine key.congr fun n hn => ?_
  have hcont : Continuous (Φ n) := by
    rw [← continuousOn_univ]
    exact hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z _ => ⟨hn, mem_univ _⟩
  show ∫ y, Φ n (pt y) * w y ∂skyMeasure = ∫ z in S2, Φ n z ∂ν
  rw [hrestr, integral_map continuous_pt.measurable.aemeasurable hcont.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hwm.real_toNNReal]
  congr 1; funext y
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hw0 y), mul_comm]

/-- **Smooth parametric integrals against an integrable weight on the sky.** -/
theorem contDiffOn_integral_weight {U : Set V3} (hU : IsOpen U) {Φ : V3 → V3 → ℝ} {k : ℕ∞}
    (hΦ : ContDiffOn ℝ k (uncurry Φ) (U ×ˢ univ)) {w : Sph → ℝ} (hwm : Measurable w)
    (hwi : Integrable w skyMeasure) :
    ContDiffOn ℝ k (fun n => ∫ y, Φ n (pt y) * w y ∂skyMeasure) U := by
  have hp := contDiffOn_integral_weight_nonneg hU hΦ (w := fun y => max (w y) 0)
    (hwm.max measurable_const) hwi.pos_part fun y => le_max_right _ _
  have hn := contDiffOn_integral_weight_nonneg hU hΦ (w := fun y => max (-w y) 0)
    (hwm.neg.max measurable_const) hwi.neg_part fun y => le_max_right _ _
  refine (hp.sub hn).congr fun n hn' => ?_
  have hcont : Continuous fun y : Sph => Φ n (pt y) := by
    have h1 : Continuous (Φ n) := by
      rw [← continuousOn_univ]
      exact hΦ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z _ => ⟨hn', mem_univ _⟩
    exact h1.comp continuous_pt
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Sph)).exists_bound_of_continuousOn hcont.continuousOn
  have hb : ∀ᵐ y ∂skyMeasure, ‖Φ n (pt y)‖ ≤ C := ae_of_all _ fun y => hC y (mem_univ _)
  have i1 : Integrable (fun y => Φ n (pt y) * max (w y) 0) skyMeasure :=
    hwi.pos_part.bdd_mul hcont.aestronglyMeasurable hb
  have i2 : Integrable (fun y => Φ n (pt y) * max (-w y) 0) skyMeasure :=
    hwi.neg_part.bdd_mul hcont.aestronglyMeasurable hb
  show ∫ y, Φ n (pt y) * w y ∂skyMeasure =
    (∫ y, Φ n (pt y) * max (w y) 0 ∂skyMeasure) - ∫ y, Φ n (pt y) * max (-w y) 0 ∂skyMeasure
  rw [← integral_sub i1 i2]
  congr 1; funext y
  rw [← mul_sub]
  congr 1
  rcases le_total 0 (w y) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-! ### The Rodrigues rotation and the frozen kernel -/

def rodC (n v : V3) : ℝ := (n 0 * v 1 - n 1 * v 0) / (1 + n 2)

def rodF (n v : V3) : V3 :=
  ![n 2 * v 0 + n 0 * v 2 - n 1 * rodC n v, n 2 * v 1 + n 1 * v 2 + n 0 * rodC n v,
    n 2 * v 2 - n 0 * v 0 - n 1 * v 1]

lemma rodF_eq_rot {θ φ : ℝ} (hθ : 1 + cos θ ≠ 0) (v : V3) :
    rodF (nVec θ φ) v = rotZ φ (rotY θ (rotZ (-φ) v)) := by
  have hθ' := sin_sq_add_cos_sq θ
  have hφ := sin_sq_add_cos_sq φ
  ext i; fin_cases i <;> simp [rodF, rodC, nVec, rotZ_apply, rotY_apply, rotZf, rotYf]
  · field_simp
    linear_combination (sin φ ^ 2 * v 0 - cos φ * sin φ * v 1) * hθ' +
      (-cos θ * v 0 - cos θ ^ 2 * v 0) * hφ
  · field_simp
    linear_combination (cos φ ^ 2 * v 1 - cos φ * sin φ * v 0) * hθ' +
      (-cos θ * v 1 - cos θ ^ 2 * v 1) * hφ
  · ring

lemma contDiffAt_rodF {k : ℕ∞} {p : V3 × V3} (hp : 1 + p.1 2 ≠ 0) :
    ContDiffAt ℝ k (fun q : V3 × V3 => rodF q.1 q.2) p := by
  have hC : ContDiffAt ℝ k (fun q : V3 × V3 => rodC q.1 q.2) p := by
    unfold rodC
    exact ContDiffAt.div (by fun_prop) (by fun_prop) hp
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i <;> simp only [rodF] <;> simp <;> fun_prop

/-- The rotation `R_z(φ) R_y(θ) R_z(-φ)` as a sky rotation. -/
def chartRot (θ φ : ℝ) : SkyRot :=
  (SkyRot.ofFam rotZFam φ).comp ((SkyRot.ofFam rotYFam θ).comp (SkyRot.ofFam rotZFam (-φ)))

lemma chartRot_R (θ φ : ℝ) (v : V3) :
    (chartRot θ φ).R v = rotZ φ (rotY θ (rotZ (-φ) v)) := rfl

lemma rotZ_e3 (α : ℝ) : rotZ α ![0, 0, 1] = ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [rotZ_apply, rotZf]

lemma chartRot_north (θ φ : ℝ) : pt ((chartRot θ φ).map north) = nVec θ φ := by
  show (chartRot θ φ).R (pt north) = nVec θ φ
  rw [chartRot_R, show pt north = ![0, 0, 1] from north_coe, rotZ_e3, rotZ_rotY_north]

/-- The frozen-kernel field `Ψ_F(n) = ∫ F(M(n) y) K(e₃, y) dσ(y)/(4π)`, in coordinates. -/
def psi (F : V3 → ℝ) (n : V3) : V3 :=
  fun i => ∫ y, F (rodF n (pt y)) * WithLp.ofLp (gK north y) i ∂skyMeasure

lemma continuous_rodF (n : V3) : Continuous (rodF n) := by
  have hc : Continuous (rodC n) := by unfold rodC; fun_prop
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [rodF] <;> simp <;> fun_prop

/-- **The rotation trick (frozen kernel).** At a sky point `x` off the south pole,
`G F(x) = M(x) ∫ F(M(x) y) K(e₃, y) dσ(y)/(4π)`. -/
theorem greenOp_chart (F : V3 → ℝ) (hF : Continuous F) (x : Sph) (hx : 1 + pt x 2 ≠ 0) :
    WithLp.ofLp (greenOp (trace F hF) x) = rodF (pt x) (psi F (pt x)) := by
  obtain ⟨θ, φ, hθφ⟩ := exists_nVec_eq (ofLp_dot_self x)
  have hc : 1 + cos θ ≠ 0 := by
    have : nVec θ φ 2 = cos θ := by simp [nVec]
    rw [← this, hθφ]; exact hx
  set T := chartRot θ φ
  have hT : T.map north = x := Subtype.ext (by
    have h1 := chartRot_north θ φ
    rw [hθφ] at h1
    show WithLp.toLp 2 (pt (T.map north)) = (x : Fit.E3)
    rw [h1])
  have hR : ∀ v, T.R v = rodF (pt x) v := fun v => by
    rw [chartRot_R, ← rodF_eq_rot hc, hθφ]
  have hk := kerFun_map gK_equiv T (trace F hF) north (integrable_gK north)
  rw [hT] at hk
  rw [greenOp_apply, show (∫ y, (trace F hF) y • gK (x : Fit.E3) y ∂skyMeasure) =
    kerFun gK (trace F hF) x from rfl, hk, ofLp_liftE, hR]
  congr 1
  ext i
  have hi : Integrable (fun y : Sph => (trace F hF) (T.map y) • gK north y) skyMeasure :=
    integrable_smul_kernel ((trace F hF).comp ⟨T.map, T.continuous_map⟩) (integrable_gK north)
  unfold kerFun psi
  rw [show WithLp.ofLp (∫ y, (trace F hF) (T.map y) • gK north y ∂skyMeasure) i =
    coordL i (∫ y, (trace F hF) (T.map y) • gK north y ∂skyMeasure) from rfl,
    ← (coordL i).integral_comp_comm hi]
  congr 1; funext y
  show (trace F hF) (T.map y) * WithLp.ofLp (gK north y) i = _
  rw [show (trace F hF) (T.map y) = F (T.R (pt y)) from rfl, hR]

lemma contDiffOn_psi (F : V3 → ℝ) {k : ℕ∞} (hF : ContDiff ℝ k F) :
    ContDiffOn ℝ k (psi F) {n : V3 | 1 + n 2 ≠ 0} := by
  have hU : IsOpen {n : V3 | 1 + n 2 ≠ 0} :=
    isOpen_ne_fun (continuous_const.add (continuous_apply 2)) continuous_const
  have hΦ : ContDiffOn ℝ k (uncurry fun n z : V3 => F (rodF n z))
      ({n : V3 | 1 + n 2 ≠ 0} ×ˢ univ) := fun p hp =>
    (hF.contDiffAt.comp p (contDiffAt_rodF (k := k) hp.1)).contDiffWithinAt
  refine contDiffOn_pi.2 fun i => ?_
  refine contDiffOn_integral_weight hU hΦ (w := fun y => WithLp.ofLp (gK north y) i) ?_ ?_
  · exact (continuous_apply i).measurable.comp
      ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_gK _))
  · exact (coordL i).integrable_comp (integrable_gK north)

lemma contDiff_dot_self {k : ℕ∞} : ContDiff ℝ k fun x : V3 => x ⬝ᵥ x := by
  simp only [dot3]; fun_prop

/-- The radial projection `x/|x|`. -/
def nrm (x : V3) : V3 := (Real.sqrt (x ⬝ᵥ x))⁻¹ • x

lemma nrm_dot_self {x : V3} (hx : x ⬝ᵥ x ≠ 0) : nrm x ⬝ᵥ nrm x = 1 := by
  have h0 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg' x) (Ne.symm hx)
  have hs := Real.sq_sqrt h0.le
  have hs0 : Real.sqrt (x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  unfold nrm
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  exact hs.symm

lemma nrm_of_unit {x : V3} (hx : x ⬝ᵥ x = 1) : nrm x = x := by
  simp [nrm, hx]

lemma contDiffAt_nrm {k : ℕ∞} {x : V3} (hx : x ⬝ᵥ x ≠ 0) : ContDiffAt ℝ k nrm x := by
  have h0 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg' x) (Ne.symm hx)
  have hs : ContDiffAt ℝ k (fun y : V3 => Real.sqrt (y ⬝ᵥ y)) x :=
    contDiff_dot_self.contDiffAt.sqrt hx
  exact (hs.inv (Real.sqrt_pos.2 h0).ne').smul contDiffAt_id

lemma nrm_map {R : V3 →L[ℝ] V3} (hR : ∀ v w, R v ⬝ᵥ R w = v ⬝ᵥ w) (x : V3) :
    nrm (R x) = R (nrm x) := by
  unfold nrm; rw [hR, map_smul]

lemma sph_ext {a b : Sph} (h : pt a = pt b) : a = b :=
  Subtype.ext (by simpa using congrArg (WithLp.toLp 2) h)

open scoped Classical in
/-- The radial projection onto the sky (the north pole at the origin). -/
def radialSph (x : V3) : Sph :=
  if hx : x ⬝ᵥ x = 0 then north
  else ⟨WithLp.toLp 2 (nrm x), mem_sphere_zero_iff_norm.2 (norm_toLp_eq_one (nrm_dot_self hx))⟩

lemma pt_radialSph {x : V3} (hx : x ⬝ᵥ x ≠ 0) : pt (radialSph x) = nrm x := by
  simp only [radialSph, hx, dite_false]

lemma radialSph_pt (y : Sph) : radialSph (pt y) = y := by
  have h1 : pt y ⬝ᵥ pt y = 1 := ofLp_dot_self y
  apply sph_ext
  rw [pt_radialSph (by rw [h1]; norm_num), nrm_of_unit h1]

/-- The cut-off profile: `0` for `|x|² ≤ 1/4`, `1` for `|x|² ≥ 1/2`. -/
def cutoff (x : V3) : ℝ := Real.smoothTransition (4 * (x ⬝ᵥ x) - 1)

lemma contDiff_cutoff {k : ℕ∞} : ContDiff ℝ k cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_dot_self).sub contDiff_const)

lemma cutoff_of_unit {x : V3} (hx : x ⬝ᵥ x = 1) : cutoff x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [hx]; norm_num)

/-- **The ambient extension of the Green field**: `x ↦ χ(|x|²) G f(x/|x|)`. -/
def greenExt (f : SF) (x : V3) : V3 := cutoff x • WithLp.ofLp (greenOp f (radialSph x))

lemma greenExt_pt (f : SF) (y : Sph) : greenExt f (pt y) = WithLp.ofLp (greenOp f y) := by
  rw [greenExt, cutoff_of_unit (ofLp_dot_self y), radialSph_pt, one_smul]

lemma greenExt_trace (f : SF) (y : Sph) : WithLp.toLp 2 (greenExt f (pt y)) = greenOp f y := by
  rw [greenExt_pt]

lemma greenExt_tangent (f : SF) (x : V3) (hx : x ⬝ᵥ x = 1) : greenExt f x ⬝ᵥ x = 0 := by
  set y : Sph := ⟨WithLp.toLp 2 x, mem_sphere_zero_iff_norm.2 (norm_toLp_eq_one hx)⟩
  have hy : pt y = x := rfl
  rw [← hy, greenExt_pt]
  exact greenOp_tangent f y

/-- **North chart**: the Green field is `Cᵏ` near every point off the negative `z`-axis. -/
theorem contDiffAt_greenField_north (F : V3 → ℝ) {k : ℕ∞} (hF : ContDiff ℝ k F) {x₀ : V3}
    (hx₀ : x₀ ⬝ᵥ x₀ ≠ 0) (hpos : 1 + nrm x₀ 2 ≠ 0) :
    ContDiffAt ℝ k (fun x => WithLp.ofLp (greenOp (trace F hF.continuous) (radialSph x))) x₀ := by
  have hnrm : ContDiffAt ℝ k nrm x₀ := contDiffAt_nrm hx₀
  have hU : IsOpen {n : V3 | 1 + n 2 ≠ 0} :=
    isOpen_ne_fun (continuous_const.add (continuous_apply 2)) continuous_const
  have hpsi : ContDiffAt ℝ k (psi F) (nrm x₀) := (contDiffOn_psi F hF).contDiffAt
    (hU.mem_nhds hpos)
  have hcomp : ContDiffAt ℝ k (fun x => rodF (nrm x) (psi F (nrm x))) x₀ :=
    (contDiffAt_rodF (k := k) (p := (nrm x₀, psi F (nrm x₀))) hpos).comp x₀
      (g := fun q : V3 × V3 => rodF q.1 q.2) (f := fun x => (nrm x, psi F (nrm x)))
      (hnrm.prodMk (hpsi.comp x₀ hnrm))
  refine hcomp.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ x in 𝓝 x₀, x ⬝ᵥ x ≠ 0 :=
    (contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_ne hx₀
  have h2 : ∀ᶠ x in 𝓝 x₀, 1 + nrm x 2 ≠ 0 :=
    (continuous_const.add (continuous_apply 2)).continuousAt.comp
      (f := nrm) hnrm.continuousAt |>.eventually_ne hpos
  filter_upwards [h1, h2] with x hx1 hx2
  rw [greenOp_chart F hF.continuous _ (by rw [pt_radialSph hx1]; exact hx2), pt_radialSph hx1]

/-- The half-turn about the `y`-axis as a sky rotation. -/
def halfTurn : SkyRot := SkyRot.ofFam rotYFam π

lemma halfTurn_R (v : V3) : halfTurn.R v = rotY π v := rfl

lemma radialSph_halfTurn {x : V3} (hx : x ⬝ᵥ x ≠ 0) :
    radialSph x = halfTurn.map (radialSph (rotY (-π) x)) := by
  have hx' : rotY (-π) x ⬝ᵥ rotY (-π) x ≠ 0 := by rw [rotY_dot]; exact hx
  apply sph_ext
  rw [pt_map, halfTurn_R, pt_radialSph hx', nrm_map (rotY_dot _), rotY_inv, pt_radialSph hx]

lemma greenField_halfTurn (F : V3 → ℝ) (hF : Continuous F) {x : V3} (hx : x ⬝ᵥ x ≠ 0) :
    WithLp.ofLp (greenOp (trace F hF) (radialSph x)) =
      rotY π (WithLp.ofLp (greenOp (trace (fun v => F (rotY π v)) (hF.comp (rotY π).continuous))
        (radialSph (rotY (-π) x)))) := by
  rw [radialSph_halfTurn hx, greenOp_apply,
    show (∫ y, (trace F hF) y • gK ((halfTurn.map (radialSph (rotY (-π) x)) : Sph) : Fit.E3) y
      ∂skyMeasure) = kerFun gK (trace F hF) (halfTurn.map (radialSph (rotY (-π) x))) from rfl,
    kerFun_map gK_equiv halfTurn (trace F hF) _ (integrable_gK _), ofLp_liftE]
  rfl

/-- **The Green field is `Cᵏ` off the origin for every `Cᵏ` source.** -/
theorem contDiffAt_greenField (F : V3 → ℝ) {k : ℕ∞} (hF : ContDiff ℝ k F) {x₀ : V3}
    (hx₀ : x₀ ⬝ᵥ x₀ ≠ 0) :
    ContDiffAt ℝ k (fun x => WithLp.ofLp (greenOp (trace F hF.continuous) (radialSph x))) x₀ := by
  by_cases hpos : 1 + nrm x₀ 2 ≠ 0
  · exact contDiffAt_greenField_north F hF hx₀ hpos
  push Not at hpos
  have hF' : ContDiff ℝ k fun v => F (rotY π v) := hF.comp (rotY π).contDiff
  have hx₀' : rotY (-π) x₀ ⬝ᵥ rotY (-π) x₀ ≠ 0 := by rw [rotY_dot]; exact hx₀
  have hpos' : 1 + nrm (rotY (-π) x₀) 2 ≠ 0 := by
    rw [nrm_map (rotY_dot _), rotY_apply]
    simp only [rotYf, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sin_neg, cos_neg,
      sin_pi, cos_pi]
    have : nrm x₀ 2 = -1 := by linarith
    rw [this]; norm_num
  have hS := contDiffAt_greenField_north (fun v => F (rotY π v)) hF' hx₀' hpos'
  have hcomp : ContDiffAt ℝ k (fun x => rotY π (WithLp.ofLp (greenOp
      (trace (fun v => F (rotY π v)) hF'.continuous) (radialSph (rotY (-π) x))))) x₀ :=
    (rotY π).contDiff.contDiffAt.comp x₀
      (hS.comp x₀ (rotY (-π)).contDiff.contDiffAt)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_ne hx₀]
    with x hx
  exact greenField_halfTurn F hF.continuous hx

/-- **Regularity of the Green operator**: for every `Cᵏ` ambient source `F`, the ambient extension
of `G F` is `Cᵏ`. -/
theorem contDiff_greenExt (F : V3 → ℝ) {k : ℕ∞} (hF : ContDiff ℝ k F) :
    ContDiff ℝ k (greenExt (trace F hF.continuous)) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  rcases lt_or_ge (x₀ ⬝ᵥ x₀) (1 / 4) with h | h
  · refine contDiffAt_const (c := (0 : V3)).congr_of_eventuallyEq ?_
    filter_upwards [(contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_lt
      continuousAt_const h] with x hx
    rw [greenExt, cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  · have hx₀ : x₀ ⬝ᵥ x₀ ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
    exact contDiff_cutoff.contDiffAt.smul (contDiffAt_greenField F hF hx₀)

/-! ## 7. The full inversion of `div_S` and `curl_S` -/

/-- **The Green operator inverts the spherical divergence and curl on every `C¹` source.** For every
ambient `Cᵏ` function `F` (`1 ≤ k ≤ ∞`), the ambient extension `greenExt F` of `G F` is `Cᵏ`,
tangent to the sphere, has trace `G F` on the sky, and satisfies **at every point of the sky**
`div_S (greenExt F) = F - ⟨F⟩` and `curl_S (greenExt F) = 0`. -/
theorem greenOp_inverts (F : V3 → ℝ) {k : ℕ∞} (hF : ContDiff ℝ k F) (hk : 1 ≤ k) :
    ContDiff ℝ k (greenExt (trace F hF.continuous)) ∧
      (∀ x : V3, x ⬝ᵥ x = 1 → greenExt (trace F hF.continuous) x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, WithLp.toLp 2 (greenExt (trace F hF.continuous) (pt x)) =
        greenOp (trace F hF.continuous) x) ∧
      (∀ θ φ : ℝ, divS (greenExt (trace F hF.continuous)) θ φ =
        F (nVec θ φ) - avg (trace F hF.continuous)) ∧
      ∀ θ φ : ℝ, curlS (greenExt (trace F hF.continuous)) θ φ = 0 := by
  have hB := contDiff_greenExt F hF
  have hB1 : ContDiff ℝ 1 (greenExt (trace F hF.continuous)) :=
    hB.of_le (by exact_mod_cast hk)
  have htan := greenExt_tangent (trace F hF.continuous)
  have htr := greenExt_trace (trace F hF.continuous)
  exact ⟨hB, htan, htr, fun θ φ => divS_eq_of_trace_greenOp hB1 htan htr θ φ,
    fun θ φ => curlS_eq_of_trace_greenOp hB1 htan htr θ φ⟩

/-! ### The Hodge operator -/

/-- The cross product as a continuous bilinear map. -/
def crossBL : V3 →L[ℝ] V3 →L[ℝ] V3 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V3 →ₗ[ℝ] V3) ≃ₗ[ℝ] (V3 →L[ℝ] V3)).toLinearMap ∘ₗ
      crossProduct)

lemma crossBL_apply (u v : V3) : crossBL u v = u ⨯₃ v := rfl

lemma fderiv_cross_field {C : V3 → V3} {x : V3} (hC : DifferentiableAt ℝ C x) (u : V3) :
    fderiv ℝ (fun y => y ⨯₃ C y) x u = u ⨯₃ C x + x ⨯₃ fderiv ℝ C x u := by
  have h := (crossBL.isBoundedBilinearMap.hasFDerivAt (x, C x)).comp x
    ((hasFDerivAt_id x).prodMk hC.hasFDerivAt)
  have h' : HasFDerivAt (fun y => y ⨯₃ C y) _ x := h
  rw [h'.fderiv, ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq, crossBL_apply]
  rw [add_comm]

lemma nVec_cross_dot_eθ (θ φ : ℝ) (a : V3) : (nVec θ φ ⨯₃ a) ⬝ᵥ eθ θ φ = -(a ⬝ᵥ eφ θ φ) := by
  have h := sin_sq_add_cos_sq θ
  simp only [nVec, eθ, eφ, cross_apply, dot3]
  simp
  linear_combination (sin φ * a 0 - cos φ * a 1) * h

lemma nVec_cross_dot_eφ (θ φ : ℝ) (a : V3) : (nVec θ φ ⨯₃ a) ⬝ᵥ eφ θ φ = a ⬝ᵥ eθ θ φ := by
  have h := sin_sq_add_cos_sq φ
  simp only [nVec, eθ, eφ, cross_apply, dot3]
  simp
  linear_combination (-(sin θ * a 2)) * h

lemma eθ_cross_dot_eφ (θ φ : ℝ) (c : V3) : (eθ θ φ ⨯₃ c) ⬝ᵥ eφ θ φ = -(c ⬝ᵥ nVec θ φ) := by
  have h := sin_sq_add_cos_sq φ
  simp only [nVec, eθ, eφ, cross_apply, dot3]
  simp
  linear_combination (-(cos θ * c 2)) * h

lemma eφ_cross_dot_eθ (θ φ : ℝ) (c : V3) : (eφ θ φ ⨯₃ c) ⬝ᵥ eθ θ φ = c ⬝ᵥ nVec θ φ := by
  have h := sin_sq_add_cos_sq φ
  simp only [nVec, eθ, eφ, cross_apply, dot3]
  simp
  linear_combination (cos θ * c 2) * h

lemma cross_self_dot (u c : V3) : (u ⨯₃ c) ⬝ᵥ u = 0 := by
  rw [dotProduct_comm, dot_self_cross]

section CrossField

variable {C : V3 → V3} (hC : ContDiff ℝ 1 C)
include hC

/-- `div_S (x × C) = -curl_S C`. -/
lemma divS_cross_field (θ φ : ℝ) : divS (fun y => y ⨯₃ C y) θ φ = -curlS C θ φ := by
  have hd := (hC.differentiable one_ne_zero) (nVec θ φ)
  unfold divS curlS
  rw [fderiv_cross_field hd, fderiv_cross_field hd, add_dotProduct, add_dotProduct,
    cross_self_dot, cross_self_dot, nVec_cross_dot_eθ, nVec_cross_dot_eφ]
  ring

/-- `curl_S (x × C) = div_S C - 2⟨C, n⟩`. -/
lemma curlS_cross_field (θ φ : ℝ) :
    curlS (fun y => y ⨯₃ C y) θ φ = divS C θ φ - 2 * (C (nVec θ φ) ⬝ᵥ nVec θ φ) := by
  have hd := (hC.differentiable one_ne_zero) (nVec θ φ)
  unfold divS curlS
  rw [fderiv_cross_field hd, fderiv_cross_field hd, add_dotProduct, add_dotProduct,
    eθ_cross_dot_eφ, eφ_cross_dot_eθ, nVec_cross_dot_eθ, nVec_cross_dot_eφ]
  ring

omit hC in
lemma contDiff_cross_field {k : ℕ∞} (hCk : ContDiff ℝ k C) : ContDiff ℝ k fun y => y ⨯₃ C y :=
  crossBL.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk hCk)

end CrossField

lemma divS_add {B W : V3 → V3} (hB : ContDiff ℝ 1 B) (hW : ContDiff ℝ 1 W) (θ φ : ℝ) :
    divS (fun y => B y + W y) θ φ = divS B θ φ + divS W θ φ := by
  have h : HasFDerivAt (fun y => B y + W y)
      (fderiv ℝ B (nVec θ φ) + fderiv ℝ W (nVec θ φ)) (nVec θ φ) :=
    ((hB.differentiable one_ne_zero) (nVec θ φ)).hasFDerivAt.add
      ((hW.differentiable one_ne_zero) (nVec θ φ)).hasFDerivAt
  unfold divS
  rw [h.fderiv]
  simp only [add_apply, add_dotProduct]
  ring

lemma curlS_add {B W : V3 → V3} (hB : ContDiff ℝ 1 B) (hW : ContDiff ℝ 1 W) (θ φ : ℝ) :
    curlS (fun y => B y + W y) θ φ = curlS B θ φ + curlS W θ φ := by
  have h : HasFDerivAt (fun y => B y + W y)
      (fderiv ℝ B (nVec θ φ) + fderiv ℝ W (nVec θ φ)) (nVec θ φ) :=
    ((hB.differentiable one_ne_zero) (nVec θ φ)).hasFDerivAt.add
      ((hW.differentiable one_ne_zero) (nVec θ φ)).hasFDerivAt
  unfold curlS
  rw [h.fderiv]
  simp only [add_apply, add_dotProduct]
  ring

/-- **The ambient extension of the Hodge field** `G f + x × G g`. -/
def hodgeExt (f g : SF) (x : V3) : V3 := greenExt f x + x ⨯₃ greenExt g x

/-- **The Hodge operator inverts `(div_S, curl_S)` on every pair of `C¹` sources.** For ambient
`Cᵏ` functions `F, G` (`1 ≤ k ≤ ∞`), the ambient extension of `hodgeOp (F, G) = G F + x × G G` is
`Cᵏ`, tangent, has trace `hodgeOp (F, G)`, and satisfies `div_S = F - ⟨F⟩`, `curl_S = G - ⟨G⟩`
at every point of the sky. -/
theorem hodgeOp_inverts (F G : V3 → ℝ) {k : ℕ∞} (hF : ContDiff ℝ k F) (hG : ContDiff ℝ k G)
    (hk : 1 ≤ k) :
    ContDiff ℝ k (hodgeExt (trace F hF.continuous) (trace G hG.continuous)) ∧
      (∀ x : V3, x ⬝ᵥ x = 1 →
        hodgeExt (trace F hF.continuous) (trace G hG.continuous) x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, WithLp.toLp 2 (hodgeExt (trace F hF.continuous) (trace G hG.continuous) (pt x)) =
        hodgeOp (trace F hF.continuous, trace G hG.continuous) x) ∧
      (∀ θ φ : ℝ, divS (hodgeExt (trace F hF.continuous) (trace G hG.continuous)) θ φ =
        F (nVec θ φ) - avg (trace F hF.continuous)) ∧
      ∀ θ φ : ℝ, curlS (hodgeExt (trace F hF.continuous) (trace G hG.continuous)) θ φ =
        G (nVec θ φ) - avg (trace G hG.continuous) := by
  obtain ⟨hBF, htF, htrF, hdF, hcF⟩ := greenOp_inverts F hF hk
  obtain ⟨hBG, htG, htrG, hdG, hcG⟩ := greenOp_inverts G hG hk
  have h1 : ∀ {B : V3 → V3}, ContDiff ℝ k B → ContDiff ℝ 1 B := fun h =>
    h.of_le (by exact_mod_cast hk)
  have hW := contDiff_cross_field (k := k) hBG
  refine ⟨hBF.add hW, fun x hx => ?_, fun x => ?_, fun θ φ => ?_, fun θ φ => ?_⟩
  · rw [hodgeExt, add_dotProduct, htF x hx, cross_self_dot, add_zero]
  · rw [hodgeExt, WithLp.toLp_add, htrF x, hodgeOp_apply, greenExt_pt]
    rfl
  · unfold hodgeExt
    rw [divS_add (h1 hBF) (contDiff_cross_field (h1 hBG)), hdF,
      divS_cross_field (h1 hBG), hcG, neg_zero, add_zero]
  · unfold hodgeExt
    rw [curlS_add (h1 hBF) (contDiff_cross_field (h1 hBG)), hcF,
      curlS_cross_field (h1 hBG), hdG, htG _ (nVec_dot_self θ φ), mul_zero, sub_zero, zero_add]

end

end NullPenrose.Potential
