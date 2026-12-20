module

public import NullPenrose.Characteristic.CollarCut

/-!
# Dominant current on a null metric collar

The dominant condition tests the contraction of the Einstein tensor with
the outgoing generator against all future causal vectors. When the
generator sees zero null flux, testing a quadratic family of null vectors
forces the two mixed components to vanish. This is then a differential
identity for the angular connection measured on the levels.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Collar

namespace Fields

variable (F : Fields)

/-- Time orientation is fixed by the normalized future pair on the horizon. -/
def Future (z : ℝ × V3) (a : E) : Prop :=
  Tan z.2 a ∧ 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ F.metric (atH z) a a ≤ 0

def current (ν s θ φ : ℝ) (a : E) : ℝ :=
  a.1 * F.RicLL s θ φ + a.2.1 * (F.EinsteinLN s θ φ + 3 * ν) + F.RicLA s θ φ a.2.2

def Dominant (ν s θ φ : ℝ) : Prop :=
  ∀ a, F.Future (s, nVec θ φ) a → 0 ≤ F.current ν s θ φ a

lemma future_other (z : ℝ × V3) : F.Future z other := by
  simp [Future, Tan, metric_atH, other]

lemma future_test (z : ℝ × V3) {e : V3} (he : e ⬝ᵥ z.2 = 0) :
    F.Future z (F.q z * (e ⬝ᵥ e) / 2, 1, e) := by
  refine ⟨he, div_nonneg (mul_nonneg (F.q_pos _).le (dot_self_nonneg' _)) (by norm_num),
    zero_le_one, ?_⟩
  rw [F.metric_atH]
  dsimp only
  exact le_of_eq (by ring)

lemma RicLA_zero (s θ φ : ℝ) : F.RicLA s θ φ 0 = 0 := by
  rw [F.RicLA_eq _ _ _ (by simp)]
  simp [show ((0:ℝ), (0:V3)) = (0:ℝ × V3) from rfl]

lemma RicLA_smul (s θ φ t : ℝ) {e : V3} (he : e ⬝ᵥ nVec θ φ = 0) :
    F.RicLA s θ φ (t • e) = t * F.RicLA s θ φ e := by
  rw [F.RicLA_eq _ _ _ (by simp [smul_dotProduct, he]), F.RicLA_eq _ _ _ he]
  rw [show ((0 : ℝ), t • e) = t • ((0 : ℝ), e) by simp, map_smul]
  simp only [dotProduct_smul, smul_eq_mul]
  ring

variable {F}

lemma Dominant.cross {ν s θ φ : ℝ} (h : F.Dominant ν s θ φ) :
    0 ≤ F.EinsteinLN s θ φ + 3 * ν := by
  simpa [current, other, F.RicLA_zero] using h _ (F.future_other _)

theorem Dominant.mixed {ν s θ φ : ℝ} (h : F.Dominant ν s θ φ)
    (hll : F.RicLL s θ φ = 0) {e : V3} (he : e ⬝ᵥ nVec θ φ = 0) :
    F.RicLA s θ φ e = 0 := by
  by_contra hn
  let t := (-1 - (F.EinsteinLN s θ φ + 3 * ν)) / F.RicLA s θ φ e
  have hte : t • e ⬝ᵥ nVec θ φ = 0 := by rw [smul_dotProduct, he, smul_zero]
  have hu := h _ (F.future_test _ hte)
  simp only [current, hll, mul_zero, zero_add, one_mul, F.RicLA_smul _ _ _ t he,
    t, div_mul_cancel₀ _ hn] at hu
  linarith

variable (F)

/-- The converse only needs the two coefficients of the future pair. -/
lemma dominant_of_components {ν s θ φ : ℝ} (h₁ : 0 ≤ F.RicLL s θ φ)
    (h₂ : 0 ≤ F.EinsteinLN s θ φ + 3 * ν)
    (h₃ : ∀ e, e ⬝ᵥ nVec θ φ = 0 → F.RicLA s θ φ e = 0) :
    F.Dominant ν s θ φ := by
  rintro a ⟨ha, hs, ht, _⟩
  rw [current, h₃ _ ha, add_zero]
  exact add_nonneg (mul_nonneg hs h₁) (mul_nonneg ht h₂)

def mixedVector (z : ℝ × V3) : V3 :=
  fderiv ℝ F.W z (1, 0) + (2 * F.rho z) • F.W z - tgrad (fun x => F.rho (z.1, x)) z.2

lemma mixedVector_tangent (z : ℝ × V3) (hx : z.2 ⬝ᵥ z.2 = 1) :
    F.mixedVector z ⬝ᵥ z.2 = 0 := by
  have hw := tangent_velocity F.hW1 F.tangent z hx (tan_ell z.2)
  simp only [foot, ell, dotProduct_zero, add_zero] at hw
  simp [mixedVector, sub_dotProduct, add_dotProduct, smul_dotProduct, hw,
    tgrad_tan _ _ hx, F.tangent z hx]

lemma mixedVector_eq (s θ φ : ℝ) {e : V3} (he : e ⬝ᵥ nVec θ φ = 0) :
    F.mixedVector (s, nVec θ φ) ⬝ᵥ e = F.RicLA s θ φ e := by
  dsimp only [mixedVector]
  rw [F.RicLA_eq _ _ _ he, sub_dotProduct, add_dotProduct, smul_dotProduct,
    tgrad_dot_tan he, fderiv_slice ((F.rho_C1.differentiable one_ne_zero) _)]
  rfl

lemma mixedVector_zero {ν s θ φ : ℝ} (h : F.Dominant ν s θ φ)
    (hll : F.RicLL s θ φ = 0) : F.mixedVector (s, nVec θ φ) = 0 := by
  have ht := F.mixedVector_tangent (s, nVec θ φ) (nVec_unit θ φ)
  exact eq_zero_of_dot_self_le ((F.mixedVector_eq s θ φ ht).trans (h.mixed hll ht)).le

lemma along_r (s : ℝ) (x : V3) :
    HasDerivAt (fun t => F.r (t, x)) (F.r (s, x) * F.rho (s, x)) s :=
  (hasDerivAt_ds (F.hL1.differentiable one_ne_zero) s x).exp

lemma along_q (s : ℝ) (x : V3) :
    HasDerivAt (fun t => F.q (t, x)) (2 * F.rho (s, x) * F.q (s, x)) s := by
  rw [← F.dq]
  exact hasDerivAt_ds (F.hq1.differentiable one_ne_zero) s x

lemma acceleration (s θ φ : ℝ) :
    let x := nVec θ φ
    HasDerivAt (fun t => F.r (t, x) * F.rho (t, x)) (- F.RicLL s θ φ * F.r (s, x) / 2) s := by
  dsimp only
  rw [F.RicLL_eq]
  convert (F.along_r s _).mul (hasDerivAt_ds (F.rho_C1.differentiable one_ne_zero) s _) using 1
  ring

lemma flux_deriv (s : ℝ) (x : V3) :
    let z := (s, x)
    HasDerivAt (fun t => F.q (t, x) • F.W (t, x))
      (F.q z • (tgrad (fun y => F.rho (s, y)) x + F.mixedVector z)) s := by
  have hw : HasDerivAt (fun t => F.W (t, x)) (fderiv ℝ F.W (s, x) (1, 0)) s :=
    ((F.hW1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  dsimp only [mixedVector]
  convert (F.along_q s x).smul hw using 1
  module

end Fields

end Collar

end

end NullPenrose.Characteristic
