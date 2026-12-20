module

public import NullPenrose.Characteristic.ChargedMatter

/-!
# The charged defect in a boosted sky

Two scalar squares for the electric and magnetic fluxes and an areal
square give the lower bound `Q²/a` in every frame. Their integral uses
the actual charges and the proved boost Jacobian.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

open Boost SkyMomentum

namespace ChargedSheet

variable (X : ChargedSheet)

lemma charge_square {a f u : ℝ} (ha : 0 < a) (hf : 0 < f) (hu : 0 < u)
    (g h G H z : ℝ) :
    f * z - (2 * g / a * G + 2 * h / a * H) +
        (g ^ 2 + h ^ 2) / (2 * a ^ 3) * (u ^ 2 + a ^ 2 * (1 / f ^ 2)) =
      f * (z - (G ^ 2 + H ^ 2) / u) +
      f / u * ((G - g * u / (a * f)) ^ 2 + (H - h * u / (a * f)) ^ 2) +
      (g ^ 2 + h ^ 2) / (2 * a ^ 3) * (u - a / f) ^ 2 := by
  field_simp
  ring

/-- The defect between the charged contribution and its spherical minimum,
written so that its sky integral can be read off from the measured charges. -/
def chargeGap (v : V3) (t θ φ : ℝ) : ℝ :=
  let f := fac v t (nVec θ φ)
  f * X.chargeTrace θ φ -
    (2 * X.Gbar / X.aC * X.Gc θ φ + 2 * X.Hbar / X.aC * X.Hc θ φ) +
    X.Qc ^ 2 / (2 * X.aC ^ 3) * (X.r 0 θ φ ^ 2 + X.aC ^ 2 * (1 / f ^ 2))

lemma chargeGap_cont (v : V3) (t : ℝ) : C2 (X.chargeGap v t) := by
  have hf := SmoothBalanceSheet.C2_comp (fac_C2 v t).continuous
  exact ((hf.fun_mul X.trace_cont).fun_sub
    ((continuous_const.fun_mul X.C2_Gc).fun_add (continuous_const.fun_mul X.C2_Hc))).fun_add
    (continuous_const.fun_mul ((X.C2_r0.fun_pow 2).fun_add
      (continuous_const.fun_mul (continuous_const.div (hf.pow 2)
        (fun _ => pow_ne_zero 2 (fac_pos _ _ _).ne')))))

lemma chargeGap_eq (v : V3) (t θ φ : ℝ) :
    let f := fac v t (nVec θ φ)
    let u := X.r 0 θ φ
    X.chargeGap v t θ φ =
      f * (X.chargeTrace θ φ - X.cq θ φ / u) +
      f / u * ((X.Gc θ φ - X.Gbar * u / (X.aC * f)) ^ 2 +
        (X.Hc θ φ - X.Hbar * u / (X.aC * f)) ^ 2) +
      X.Qc ^ 2 / (2 * X.aC ^ 3) * (u - X.aC / f) ^ 2 := by
  dsimp only [chargeGap, cq]
  rw [X.Qc_sq]
  exact charge_square X.aC_pos (fac_pos v t _) (X.r_pos 0 θ φ) _ _ _ _ _

lemma chargeGap_nonneg (hj : X.NoNullFlux) (v : V3) (t θ φ : ℝ) :
    0 ≤ X.chargeGap v t θ φ := by
  rw [X.chargeGap_eq]
  have hf := fac_pos v t (nVec θ φ)
  have hu := X.r_pos 0 θ φ
  have ha := X.aC_pos
  exact add_nonneg (add_nonneg (mul_nonneg hf.le (sub_nonneg.mpr (X.trace_ge hj θ φ)))
    (by positivity)) (by positivity)

lemma chargeGap_mean {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    ∫ ω : ℝ × ℝ, X.chargeGap v t ω.1 ω.2 ∂skyProb =
      pair v t X.chargeTrace - X.Qc ^ 2 / X.aC := by
  have iF := int_pair X.trace_cont v t
  have iG := (int_C2 X.C2_Gc).const_mul (2 * X.Gbar / X.aC)
  have iH := (int_C2 X.C2_Hc).const_mul (2 * X.Hbar / X.aC)
  have iA : Integrable (fun ω : ℝ × ℝ => X.r 0 ω.1 ω.2 ^ 2) skyProb :=
    integrable_skyProb (X.C2_r0.pow 2).continuousOn
  have iZ : Integrable (fun ω : ℝ × ℝ =>
      X.aC ^ 2 * (1 / fac v t (nVec ω.1 ω.2) ^ 2)) skyProb :=
    integrable_skyProb (continuous_const.mul (continuous_const.div
      (((fac_C2 v t).continuous.comp continuous_nVec).pow 2)
      (fun _ => pow_ne_zero 2 (fac_pos _ _ _).ne'))).continuousOn
  have iM := (iA.fun_add iZ).const_mul (X.Qc ^ 2 / (2 * X.aC ^ 3))
  have hs := integral_add (iF.sub (iG.fun_add iH)) iM
  simp only [Pi.sub_apply] at hs
  unfold chargeGap pair
  dsimp only
  rw [hs, integral_sub iF (iG.fun_add iH),
    integral_add iG iH, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add iA iZ, integral_const_mul, inverse_mean hv t, ← X.aC_sq]
  rw [X.Qc_sq]
  unfold Gbar Hbar
  field_simp [X.aC_pos.ne']
  ring

lemma charge_ge (hj : X.NoNullFlux) {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    X.Qc ^ 2 / X.aC ≤ pair v t X.chargeTrace := by
  rw [← sub_nonneg, ← X.chargeGap_mean hv t]
  exact integral_nonneg fun _ => X.chargeGap_nonneg hj _ _ _ _

/-- Pointwise conditions for Coulomb equality in the boosted frame.
The factors `fac²` convert flux density per old solid angle to density
per new solid angle. -/
def RestCharge (v : V3) (t : ℝ) : Prop :=
  ∀ θ φ, X.p0 (nVec θ φ) = 0 ∧
    fac v t (nVec θ φ) ^ 2 * X.Gc θ φ = X.Gbar ∧
    fac v t (nVec θ φ) ^ 2 * X.Hc θ φ = X.Hbar ∧
    ∀ s ∈ Icc 0 (X.T (nVec θ φ)), X.r s θ φ ^ 4 * X.ee s θ φ = X.cq θ φ

lemma chargeGap_rest (v : V3) (t : ℝ) (hr : X.RestGeometry v t) (θ φ : ℝ) :
    let f := fac v t (nVec θ φ)
    let u := X.r 0 θ φ
    X.chargeGap v t θ φ =
      f * (X.chargeTrace θ φ - X.cq θ φ / u) +
      f / u * ((X.Gc θ φ - X.Gbar / f ^ 2) ^ 2 + (X.Hc θ φ - X.Hbar / f ^ 2) ^ 2) := by
  have hf := fac_pos v t (nVec θ φ)
  have hu := X.r_pos 0 θ φ
  have h : X.aC = fac v t (nVec θ φ) * X.r 0 θ φ := (hr θ φ).1.symm
  dsimp only
  rw [X.chargeGap_eq, h, mul_div_cancel_left₀ _ hf.ne', sub_self, zero_pow (by decide),
    mul_zero, add_zero]
  field_simp

lemma chargeGap_zero_iff (hj : X.NoNullFlux) (v : V3) (t : ℝ)
    (hr : X.RestGeometry v t) (θ φ : ℝ) :
    X.chargeGap v t θ φ = 0 ↔ X.p0 (nVec θ φ) = 0 ∧
      fac v t (nVec θ φ) ^ 2 * X.Gc θ φ = X.Gbar ∧
      fac v t (nVec θ φ) ^ 2 * X.Hc θ φ = X.Hbar ∧
      ∀ s ∈ Icc 0 (X.T (nVec θ φ)), X.r s θ φ ^ 4 * X.ee s θ φ = X.cq θ φ := by
  let f := fac v t (nVec θ φ)
  have hf : 0 < f := fac_pos _ _ _
  have hu := X.r_pos 0 θ φ
  have hk : 0 ≤ X.chargeTrace θ φ - X.cq θ φ / X.r 0 θ φ :=
    sub_nonneg.mpr (X.trace_ge hj θ φ)
  rw [X.chargeGap_rest v t hr θ φ]
  have ig : 0 ≤ (X.Gc θ φ - X.Gbar / f ^ 2) ^ 2 := sq_nonneg _
  have ih : 0 ≤ (X.Hc θ φ - X.Hbar / f ^ 2) ^ 2 := sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg hf.le hk)
    (mul_nonneg (div_nonneg hf.le hu.le) (add_nonneg ig ih)),
    mul_eq_zero, or_iff_right hf.ne', sub_eq_zero, mul_eq_zero,
    or_iff_right (div_pos hf hu).ne', add_eq_zero_iff_of_nonneg ig ih,
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero,
    eq_div_iff (pow_ne_zero _ hf.ne'), eq_div_iff (pow_ne_zero _ hf.ne'),
    mul_comm (X.Gc θ φ), mul_comm (X.Hc θ φ)]
  have he : X.r 0 θ φ = X.initial (nVec θ φ) := rfl
  rw [he, X.trace_eq_iff hj]
  tauto

theorem charge_eq_iff (hj : X.NoNullFlux) {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    (hr : X.RestGeometry v t) :
    pair v t X.chargeTrace = X.Qc ^ 2 / X.aC ↔ X.RestCharge v t := by
  rw [← sub_eq_zero, ← X.chargeGap_mean hv t]
  constructor
  · intro he θ φ
    have hz := sky_zero (X.chargeGap_cont v t) (X.chargeGap_nonneg hj v t) he
    obtain ⟨ω, hω, hωx⟩ := exists_skyDomain_nVec (nVec_unit θ φ)
    have h := (X.chargeGap_zero_iff hj v t hr ω.1 ω.2).mp (hz ω hω)
    unfold cq Gc Hc SmoothBalanceSheet.ee SmoothBalanceSheet.r at h ⊢
    rwa [hωx] at h
  · intro h
    have he := fun θ φ => (X.chargeGap_zero_iff hj v t hr θ φ).mpr (h θ φ)
    simp [he]

end ChargedSheet

end

end NullPenrose.Characteristic
