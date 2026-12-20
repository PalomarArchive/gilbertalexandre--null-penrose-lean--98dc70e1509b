module

public import NullPenrose.Characteristic.ChargedAndResolution
public import NullPenrose.Characteristic.SkyDesign

/-!
# The charged cap energy as a sum of identical zonal profiles

Strict separation allows evaluation of the two-jet at each point in a single
cap. The calculation includes the spherical Laplacian and the gradient square.
-/

@[expose] public section
set_option autoImplicit false

namespace NullPenrose.Characteristic.ChargedResolution
noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.Characteristic.ZonalCaps NullPenrose.Characteristic.CapFamily

variable {P : ℝ → ℝ} {c x : V3} {t : Finset V3} {ν Q R₀ δ s : ℝ}

/-- The round two-dimensional Laplacian applied to a function of height. -/
def zLap (F : ℝ → ℝ) (z : ℝ) := (1 - z ^ 2) * deriv (deriv F) z - 2 * z * deriv F z

lemma zLap_continuous (hP : ContDiff ℝ 2 P) : Continuous (zLap P) := by
  have h₁ : ContDiff ℝ 1 (deriv P) := hP.deriv'
  have h₂ := h₁.continuous_deriv le_rfl
  have h₃ := h₁.continuous
  unfold zLap
  fun_prop

lemma grad_height (hP : ContDiff ℝ 1 P) (c x : V3) :
    grad (fun y => P (y ⬝ᵥ c)) x = deriv P (x ⬝ᵥ c) • c := by
  have h := ((hP.differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_dot c x)
  simp only [Function.comp_def] at h
  ext i
  simp only [grad, h.fderiv, smul_apply, dotL_apply]
  simp [dotProduct, Pi.single_apply]

lemma grad_zonal_near {f : V3 → ℝ} (hP : ContDiff ℝ 1 P)
    (h : f =ᶠ[𝓝 x] fun y => P (y ⬝ᵥ c)) :
    grad f =ᶠ[𝓝 x] fun y => deriv P (y ⬝ᵥ c) • c := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [← grad_height hP]
  ext i
  exact congrArg (fun D : V3 →L[ℝ] ℝ => D (Pi.single i 1)) hy

lemma tgrad_zonal_near {f : V3 → ℝ} (hP : ContDiff ℝ 1 P)
    (h : f =ᶠ[𝓝 x] fun y => P (y ⬝ᵥ c)) (hx : x ⬝ᵥ x = 1) (hc : c ⬝ᵥ c = 1) :
    tgrad f x ⬝ᵥ tgrad f x = deriv P (x ⬝ᵥ c) ^ 2 * (1 - (x ⬝ᵥ c) ^ 2) := by
  simp only [tgrad, (grad_zonal_near hP h).eq_of_nhds, tproj_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, tproj_sq hx, hc]
  ring

theorem lapS_zonal_near {f : V3 → ℝ} {θ φ : ℝ} (hP : ContDiff ℝ 2 P)
    (h : f =ᶠ[𝓝 (nVec θ φ)] fun y => P (y ⬝ᵥ c)) (hc : c ⬝ᵥ c = 1) :
    lapS f θ φ = zLap P (nVec θ φ ⬝ᵥ c) := by
  have h₁ : ContDiff ℝ 1 (deriv P) := hP.deriv'
  have hg := grad_zonal_near (hP.of_le (by norm_num)) h
  have hd := (((h₁.differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt (nVec θ φ)
    (hasFDerivAt_dot c _)).smul_const c
  have e := (frameS θ φ).dot_eq c c
  rw [hc, dotProduct_comm c (nVec θ φ)] at e
  rw [lapS, divS, hg.fderiv_eq (𝕜 := ℝ), hg.eq_of_nhds]
  simp only [Function.comp_def] at hd
  simp only [hd.fderiv, ContinuousLinearMap.smulRight_apply, smul_apply,
    dotL_apply, smul_dotProduct, smul_eq_mul, dotProduct_comm (eθ θ φ) c,
    dotProduct_comm (eφ θ φ) c, dotProduct_comm c (nVec θ φ), zLap]
  linear_combination -deriv (deriv P) (nVec θ φ ⬝ᵥ c) * e

lemma single_center (H : CapFamily.Sep t (2 * δ)) (ht : t.Nonempty) (hx : x ⬝ᵥ x = 1) :
    ∃ c ∈ t, ∀ d ∈ t, d ≠ c → δ < 1 - x ⬝ᵥ d := by
  have h0 := H.pos
  by_cases h : ∃ c ∈ t, 1 - x ⬝ᵥ c ≤ δ
  · obtain ⟨c, hc, hk⟩ := h
    refine ⟨c, hc, fun d hd hne => lt_of_not_ge fun hl => ?_⟩
    exact hne (H.eq_of_near hx hd hc (by linarith) (by linarith))
  · obtain ⟨c, hc⟩ := ht
    exact ⟨c, hc, fun d hd _ => lt_of_not_ge fun hl => h ⟨d, hd, hl⟩⟩

lemma capk_local (H : CapFamily.Sep t δ) (hc : c ∈ t) (hs : ∀ d ∈ t, d ≠ c → δ < 1 - x ⬝ᵥ d) :
    capk δ t =ᶠ[𝓝 x] fun y => capκ δ (y ⬝ᵥ c) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ d ∈ t, d ≠ c → δ < 1 - y ⬝ᵥ d := by
    refine (Finset.eventually_all t).mpr fun d hd => ?_
    by_cases h : d = c
    · simp [h]
    exact ((continuous_const.sub (continuous_dotc d)).continuousAt.eventually
      (lt_mem_nhds (hs d hd h))).mono fun y hy _ => hy
  filter_upwards [he] with y hy
  exact Finset.sum_eq_single_of_mem c hc fun d hd hne =>
    capκ_eq_zero H.pos H.lt_one (hy d hd hne).le

lemma beta_far (h₀ : 0 < δ) (h₁ : δ < 1) {z : ℝ} (hz : δ < 1 - z) : capβ δ z = 0 := by
  by_contra h
  nlinarith [capβ_ne_zero h₀ h]

def capU (R₀ δ s z : ℝ) := (s + (resS R₀ δ - s) * capκ δ z) ^ 2

def uniformWeight (t : Finset V3) (_ : V3) : ℝ := (t.card : ℝ)⁻¹

def capCharge (t : Finset V3) (Q δ z : ℝ) :=
  (Q * (t.card : ℝ)⁻¹ / capM δ) * capβ δ z

/-- Subtract the constant background outside each cap once. -/
def capEnergy (t : Finset V3) (ν Q R₀ δ s z : ℝ) :=
  capU R₀ δ s z + ν * capU R₀ δ s z ^ 3 +
    4 * (resS R₀ δ - s) ^ 2 * (deriv (capκ δ) z ^ 2 * (1 - z ^ 2)) +
    resC R₀ δ * capCharge t Q δ z ^ 2 - zLap (capU R₀ δ s) z - (s ^ 2 + ν * s ^ 6)

lemma smooth_capU (h₀ : 0 < δ) (h₁ : δ < 1) : ContDiff ℝ 2 (capU R₀ δ s) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_capκ h₀ h₁))).pow 2

lemma continuous_capCharge : Continuous (capCharge t Q δ) :=
  continuous_const.mul continuous_capβ

lemma continuous_capEnergy (h₀ : 0 < δ) (h₁ : δ < 1) :
    Continuous (capEnergy t ν Q R₀ δ s) := by
  have hu := (smooth_capU (R₀ := R₀) (s := s) h₀ h₁).continuous
  have hg := continuous_capCharge (t := t) (Q := Q) (δ := δ)
  have hl := zLap_continuous (smooth_capU (R₀ := R₀) (s := s) h₀ h₁)
  have hk := continuous_deriv_capκ h₀ h₁
  unfold capEnergy
  fun_prop

lemma energy_far (h₀ : 0 < δ) (h₁ : δ < 1) {z : ℝ} (hz : δ < 1 - z) :
    capEnergy t ν Q R₀ δ s z = 0 := by
  have hk : capκ δ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually
      (lt_mem_nhds hz)] with y hy
    exact capκ_eq_zero h₀ h₁ (le_of_lt hy)
  have hu : capU R₀ δ s =ᶠ[𝓝 z] fun _ => s ^ 2 := by
    filter_upwards [hk] with y hy
    simp [capU, hy]
  rw [capEnergy, zLap, hu.deriv.deriv_eq, hu.deriv_eq, hu.eq_of_nhds, hk.deriv_eq,
    capCharge, beta_far h₀ h₁ hz]
  simp only [deriv_const']
  ring

lemma charge_sum (t : Finset V3) (Q δ : ℝ) (x : V3) :
    resG t (uniformWeight t) Q δ x = ∑ c ∈ t, capCharge t Q δ (x ⬝ᵥ c) := rfl

/-- At each good scale the energy is a constant plus a sum of identical
profiles at the chosen centers, including all second-derivative terms. -/
theorem energy_sum (G : Good t R₀ δ) (H : CapFamily.Sep t (2 * δ)) (ht : t.Nonempty)
    (hs : 0 < s) (hsS : s ≤ resS R₀ δ) (θ φ : ℝ) :
    chDensity ν R₀ (resu t R₀ δ s) (resG t (uniformWeight t) Q δ) θ φ =
    s ^ 2 + ν * s ^ 6 + ∑ c ∈ t, capEnergy t ν Q R₀ δ s (nVec θ φ ⬝ᵥ c) := by
  have hx := nVec_unit θ φ
  obtain ⟨c, hc, hs'⟩ := single_center H ht hx
  have h₀ := G.sep.pos
  have h₁ := G.sep.lt_one
  have hu := G.sep.unit c hc
  have hk := capk_local G.sep hc hs'
  have he : resu t R₀ δ s =ᶠ[𝓝 (nVec θ φ)] fun y => capU R₀ δ s (y ⬝ᵥ c) := by
    filter_upwards [hk] with y hy
    rw [resu, capU, hy]
  have hg : resG t (uniformWeight t) Q δ (nVec θ φ) = capCharge t Q δ (nVec θ φ ⬝ᵥ c) := by
    rw [charge_sum]
    refine Finset.sum_eq_single_of_mem c hc fun d hd hne => ?_
    rw [capCharge, beta_far h₀ h₁ (hs' d hd hne), mul_zero]
  rw [Finset.sum_eq_single_of_mem c hc
      (fun d hd hne => energy_far h₀ h₁ (hs' d hd hne)),
    chDensity_eq G hs hsS, lapS_zonal_near (smooth_capU h₀ h₁) he hu,
    tgrad_zonal_near (contDiff_capκ h₀ h₁) hk hx hu, hk.eq_of_nhds, hg, capEnergy, capU]
  ring

end
end NullPenrose.Characteristic.ChargedResolution
