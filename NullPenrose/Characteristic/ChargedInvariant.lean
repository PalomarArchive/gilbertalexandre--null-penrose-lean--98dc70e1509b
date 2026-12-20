module

public import NullPenrose.Characteristic.ChargedGap

/-!
# The charged finite inequality and rest-frame rigidity

Both the threshold and the stronger estimate at the initial radius hold for
the time and spatial components measured on the terminal graph. Equality
determines the full Reissner–Nordström traces in an actual rest frame.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

open Boost SkyMomentum NullPenrose.ChargedPenrose

namespace ChargedSheet

variable (X : ChargedSheet)

/-- At zero null flux there is no energy benefit from restarting the
comparison at a larger radius. This controls even the overcharged case. -/
theorem pair_phi (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν)
    (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    phiQ X.ν X.Qc X.aC ≤ pair v t X.aspect := by
  rw [X.pair_split]
  exact add_le_add (X.geometric_ge hj hm hν hv t) (X.charge_ge hj hv t)

lemma pair_phi_iff (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    pair v t X.aspect = phiQ X.ν X.Qc X.aC ↔ X.RestGeometry v t ∧ X.RestCharge v t := by
  rw [X.pair_split, phiQ]
  have hg := X.geometric_ge hj hm hν hv t
  have hc := X.charge_ge hj hv t
  constructor
  · intro he
    have hr := (X.geometric_eq_iff hj hm hν hv t).mp (by linarith)
    exact ⟨hr, (X.charge_eq_iff hj hv t hr).mp (by linarith)⟩
  · rintro ⟨hr, h⟩
    rw [(X.geometric_eq_iff hj hm hν hv t).mpr hr, (X.charge_eq_iff hj hv t hr).mpr h]

theorem invariant_phi (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν) :
    Real.sqrt (‖X.dipole‖ ^ 2 + (phiQ X.ν X.Qc X.aC / 2) ^ 2) ≤ X.Ech := by
  rw [X.Ech_eq]
  have ha := X.aC_pos
  refine invariant X.aspect_cont (by unfold phiQ; positivity) ?_
  intro v hv t
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact X.pair_phi hj hm hν v hv t

lemma pair_ge (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν)
    (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * mCharged X.ν X.Qc X.aC ≤ pair v t X.aspect :=
  ((mCharged_isLeast X.aC_pos hν).1.2 ⟨X.aC, le_rfl, rfl⟩).trans (X.pair_phi hj hm hν v hv t)

lemma pair_threshold_iff (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    pair v t X.aspect = 2 * mCharged X.ν X.Qc X.aC ↔
      ChargedPenrose.ae X.ν X.Qc ≤ X.aC ∧ X.RestGeometry v t ∧ X.RestCharge v t := by
  constructor
  · intro he
    have h := mCharged_isLeast (Q := X.Qc) X.aC_pos hν
    have heq := le_antisymm ((X.pair_phi hj hm hν v hv t).trans_eq he)
      (h.1.2 ⟨X.aC, le_rfl, rfl⟩)
    have hh := h.2 X.aC le_rfl heq
    exact ⟨(le_max_right X.aC (ChargedPenrose.ae X.ν X.Qc)).trans_eq hh.symm,
      (X.pair_phi_iff hj hm hν hv t).mp (he.trans heq.symm)⟩
  · rintro ⟨ha, hr⟩
    rw [(X.pair_phi_iff hj hm hν hv t).mpr hr, mCharged, bStar, max_eq_left ha,
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Theorem 17**, finite invariant inequality on the charged shear-free
class with no null flux. Electric and magnetic charges can both be nonzero,
and neither the instantaneous matter cost nor the graph need be radial. -/
theorem thm_charged (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν) :
    Real.sqrt (‖X.dipole‖ ^ 2 + mCharged X.ν X.Qc X.aC ^ 2) ≤ X.Ech := by
  rw [X.Ech_eq]
  exact invariant X.aspect_cont (mCharged_pos X.aC_pos hν) (X.pair_ge hj hm hν)

theorem thm_charged_eq_iff (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν) :
    X.Ech = Real.sqrt (‖X.dipole‖ ^ 2 + mCharged X.ν X.Qc X.aC ^ 2) ↔
      ChargedPenrose.ae X.ν X.Qc ≤ X.aC ∧
      ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ X.RestGeometry v t ∧ X.RestCharge v t := by
  rw [X.Ech_eq]
  refine (invariant_eq_iff X.aspect_cont (mCharged_pos X.aC_pos hν) (X.pair_ge hj hm hν)).trans ?_
  constructor
  · rintro ⟨v, t, hv, he⟩
    obtain ⟨ha, hr⟩ := (X.pair_threshold_iff hj hm hν hv t).mp he
    exact ⟨ha, v, t, hv, hr⟩
  · rintro ⟨ha, v, t, hv, hr⟩
    exact ⟨v, t, hv, (X.pair_threshold_iff hj hm hν hv t).mpr ⟨ha, hr⟩⟩

lemma cq_rest {v : V3} {t : ℝ} (hr : X.RestCharge v t) (θ φ : ℝ) :
    fac v t (nVec θ φ) ^ 4 * X.cq θ φ = X.Qc ^ 2 := by
  rw [X.Qc_sq, ← (hr θ φ).2.1, ← (hr θ φ).2.2.1, cq]
  ring

lemma restP_coulomb (hj : X.NoNullFlux) (hm : X.Momentum)
    {v : V3} (hv : v ⬝ᵥ v = 1) {t : ℝ} (hg : X.RestGeometry v t) (hr : X.RestCharge v t)
    (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (X.T (nVec θ φ))) :
    let R := X.restR v t s θ φ
    X.restP v t s θ φ =
      -(1 - phiQ X.ν X.Qc X.aC / R + X.ν * R ^ 2 + X.Qc ^ 2 / R ^ 2) / R := by
  have hp := X.restP_eq hj hm hv hg θ φ (hr θ φ).1 hs
  have hI := X.chargeIntegral θ φ hs (hr θ φ).2.2.2
  rw [hI, X.inverse_square hj θ φ hs] at hp
  have hM : fac v t (nVec θ φ) ^ 3 *
      (X.cq θ φ * (1 / X.r 0 θ φ - 1 / X.r s θ φ)) =
      X.Qc ^ 2 * (1 / X.aC - 1 / X.restR v t s θ φ) := by
    rw [← X.cq_rest hr θ φ, ← (hg θ φ).1, scaled, SmoothBalanceSheet.restR,
      show X.initial (nVec θ φ) = X.r 0 θ φ from rfl]
    field_simp [(fac_pos v t _).ne', X.r_ne _ _ _]
  rw [hM] at hp
  dsimp only [phiQ]
  have hR := X.restR_pos v t s θ φ
  have ha := X.aC_pos
  field_simp at hp ⊢
  linarith

/-- The Reissner–Nordström traces in a rest frame. All fields, including the
expansion on each graph, are evaluated on the original characteristic data. -/
def RNFrame (v : V3) (t : ℝ) : Prop :=
  ∀ θ φ, X.p0 (nVec θ φ) = 0 ∧ ∀ s ∈ Icc 0 (X.T (nVec θ φ)),
    let x := nVec θ φ
    let R := X.restR v t s θ φ
    R = fac v t x * s + X.aC ∧ X.restW v t s θ φ = 0 ∧
    R ^ 2 * X.P (s, x) = X.Gbar ∧ R ^ 2 * X.B (s, x) = X.Hbar ∧
    R ^ 4 * X.ee s θ φ = X.Qc ^ 2 ∧
    X.restP v t s θ φ =
      -(1 - phiQ X.ν X.Qc X.aC / R + X.ν * R ^ 2 + X.Qc ^ 2 / R ^ 2) / R

lemma rn_of_rest (hj : X.NoNullFlux) (hm : X.Momentum) {v : V3} (hv : v ⬝ᵥ v = 1)
    {t : ℝ} (hg : X.RestGeometry v t) (hr : X.RestCharge v t) : X.RNFrame v t := by
  intro θ φ
  refine ⟨(hr θ φ).1, fun s hs =>
    ⟨X.restR_eq hj hg θ φ hs, X.restW_zero hj hm hv hg θ φ hs, ?_, ?_, ?_,
      X.restP_coulomb hj hm hv hg hr θ φ hs⟩⟩
  · rw [SmoothBalanceSheet.restR, mul_pow, mul_assoc, X.fluxE θ φ hs, (hr θ φ).2.1]
  · rw [SmoothBalanceSheet.restR, mul_pow, mul_assoc, X.fluxB θ φ hs, (hr θ φ).2.2.1]
  · rw [SmoothBalanceSheet.restR, mul_pow, mul_assoc, (hr θ φ).2.2.2 s hs, X.cq_rest hr]

lemma rest_of_rn {v : V3} (hv : v ⬝ᵥ v = 1)
    {t : ℝ} (hr : X.RNFrame v t) : X.RestGeometry v t ∧ X.RestCharge v t := by
  have h0 (θ φ : ℝ) := (hr θ φ).2 0 ⟨le_rfl, (X.hTpos θ φ).le⟩
  have hc : ∀ θ φ, fac v t (nVec θ φ) ^ 2 * X.Gc θ φ = X.Gbar ∧
      fac v t (nVec θ φ) ^ 2 * X.Hc θ φ = X.Hbar := by
    intro θ φ
    have hE := (h0 θ φ).2.2.1
    have hB := (h0 θ φ).2.2.2.1
    rw [SmoothBalanceSheet.restR, mul_pow, mul_assoc] at hE hB
    exact ⟨hE, hB⟩
  constructor
  · intro θ φ
    have h := h0 θ φ
    simp only [mul_zero, zero_add, X.restW_initial hv t] at h
    exact ⟨h.1, h.2.1⟩
  · intro θ φ
    refine ⟨(hr θ φ).1, (hc θ φ).1, (hc θ φ).2, fun s hs => ?_⟩
    have h := ((hr θ φ).2 s hs).2.2.2.2.1
    rw [SmoothBalanceSheet.restR, mul_pow, mul_assoc, X.Qc_sq, ← (hc θ φ).1,
      ← (hc θ φ).2] at h
    apply mul_left_cancel₀ (pow_ne_zero 4 (fac_pos v t (nVec θ φ)).ne')
    rw [h, cq]
    ring

theorem thm_charged_rn (hj : X.NoNullFlux) (hm : X.Momentum) (hν : 0 ≤ X.ν) :
    X.Ech = Real.sqrt (‖X.dipole‖ ^ 2 + mCharged X.ν X.Qc X.aC ^ 2) ↔
      ChargedPenrose.ae X.ν X.Qc ≤ X.aC ∧
      ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ X.RNFrame v t := by
  rw [X.thm_charged_eq_iff hj hm hν]
  exact and_congr_right fun _ => exists_congr fun v => exists_congr fun t =>
    and_congr_right fun hv =>
      ⟨fun h => X.rn_of_rest hj hm hv h.1 h.2, X.rest_of_rn hv⟩

end ChargedSheet

end

end NullPenrose.Characteristic
