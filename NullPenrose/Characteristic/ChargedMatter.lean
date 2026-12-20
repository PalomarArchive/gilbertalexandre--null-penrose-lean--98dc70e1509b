module

public import NullPenrose.Characteristic.RestFrame

/-!
# The exact Coulomb cost on a finite graph

The observed electric and magnetic contribution uses the terminal graph
fields. Gauss transport and the affine normalization recover the implicit
Coulomb energy up to that graph, including the equality case.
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

lemma Qc_sq : X.Qc ^ 2 = X.Gbar ^ 2 + X.Hbar ^ 2 := Real.sq_sqrt (by positivity)

/-- Doubled charged density on the actual graph. -/
def aspect (θ φ : ℝ) : ℝ :=
  X.D.LHS θ φ + X.D.R1 θ φ ^ 3 *
    (X.P (X.T (nVec θ φ), nVec θ φ) ^ 2 + X.B (X.T (nVec θ φ), nVec θ φ) ^ 2)

/-- The charged spatial observation. -/
def dipole : FiniteInequality.E3 := SkyMomentum.dipole X.aspect

lemma graph_cont : C2 (fun θ φ => X.D.R1 θ φ ^ 3 *
    (X.P (X.T (nVec θ φ), nVec θ φ) ^ 2 + X.B (X.T (nVec θ φ), nVec θ φ) ^ 2)) := by
  simp_rw [X.graph_value]
  exact X.C2_cqR

lemma aspect_cont : C2 X.aspect := X.D.C2_LHS.fun_add X.graph_cont

lemma Ech_eq : X.Ech = SkyMomentum.energy X.aspect := by
  unfold SkyMomentum.energy aspect
  rw [integral_add (int_C2 X.D.C2_LHS) (int_C2 X.graph_cont)]
  rfl

/-- The part of the observation left after subtracting its geometric term. -/
def chargeTrace (θ φ : ℝ) : ℝ := X.excess θ φ + X.cq θ φ / X.D.R1 θ φ

lemma trace_cont : C2 X.chargeTrace := X.C2_excess.fun_add X.C2_cqR

lemma pair_split (v : V3) (t : ℝ) :
    pair v t X.aspect = X.geometricMean v t + pair v t X.chargeTrace := by
  have h := pair_add X.geometricAspect_cont X.trace_cont v t
  have he : (fun θ φ => X.geometricAspect θ φ + X.chargeTrace θ φ) = X.aspect := by
    funext θ φ
    rw [aspect, X.graph_value, chargeTrace, SmoothBalanceSheet.geometricAspect]
    change X.D.LHS θ φ - _ + _ = _
    ring
  rw [he] at h
  exact h

lemma inverse_square (hj : X.NoNullFlux) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (X.T (nVec θ φ))) :
    ∫ z in (0 : ℝ)..s, 1 / X.r z θ φ ^ 2 =
      1 / X.r 0 θ φ - 1 / X.r s θ φ := by
  have hd : ∀ z ∈ uIcc 0 s, HasDerivAt (fun z => -(X.r z θ φ)⁻¹)
      (1 / X.r z θ φ ^ 2) z := by
    intro z hz
    rw [uIcc_of_le hs.1] at hz
    have h := X.hasDerivAt_r z (nVec θ φ)
    rw [X.rdot_eq_one hj θ φ ⟨hz.1, hz.2.trans hs.2⟩] at h
    have he := (h.inv (X.r_ne z θ φ)).neg
    rw [← neg_div, neg_neg] at he
    exact he
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((X.C3_rinv.slice θ φ).intervalIntegrable _ _)]
  simp only [one_div]
  ring

lemma Iinv_eq (hj : X.NoNullFlux) (θ φ : ℝ) :
    X.Iinv θ φ = 1 / X.r 0 θ φ - 1 / X.D.R1 θ φ := by
  rw [Iinv, X.inverse_square hj θ φ ⟨(X.hTpos θ φ).le, le_rfl⟩, X.r_T, X.R1_eq]

lemma trace_gap (hj : X.NoNullFlux) (θ φ : ℝ) :
    X.chargeTrace θ φ - X.cq θ φ / X.initial (nVec θ φ) =
      X.r 0 θ φ ^ 2 * X.p0 (nVec θ φ) + (X.matter θ φ - X.cq θ φ * X.Iinv θ φ) := by
  rw [chargeTrace, SmoothBalanceSheet.excess, X.Iinv_eq hj,
    show X.initial (nVec θ φ) = X.r 0 θ φ from rfl]
  ring

lemma trace_ge (hj : X.NoNullFlux) (θ φ : ℝ) :
    X.cq θ φ / X.initial (nVec θ φ) ≤ X.chargeTrace θ φ := by
  rw [← sub_nonneg, X.trace_gap hj]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (X.hp0nn θ φ))
    (sub_nonneg.mpr (X.matter_ge_coulomb θ φ))

lemma chargeIntegral (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (X.T (nVec θ φ)))
    (he : ∀ z ∈ Icc 0 (X.T (nVec θ φ)), X.r z θ φ ^ 4 * X.ee z θ φ = X.cq θ φ) :
    ∫ z in (0 : ℝ)..s, X.r z θ φ ^ 2 * X.ee z θ φ =
      X.cq θ φ * ∫ z in (0 : ℝ)..s, 1 / X.r z θ φ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le hs.1 (fun z hz => ?_)
  rw [← he z ⟨hz.1.le, hz.2.le.trans hs.2⟩]
  field_simp [X.r_ne z θ φ]

/-- Saturation of the raywise estimate forces the pressure to vanish and
the measured transverse energy to be exactly the Maxwell cost on the
whole closed generator. -/
lemma trace_eq_iff (hj : X.NoNullFlux) (θ φ : ℝ) :
    X.chargeTrace θ φ = X.cq θ φ / X.initial (nVec θ φ) ↔
      X.p0 (nVec θ φ) = 0 ∧
      ∀ s ∈ Icc 0 (X.T (nVec θ φ)), X.r s θ φ ^ 4 * X.ee s θ φ = X.cq θ φ := by
  rw [← sub_eq_zero, X.trace_gap hj]
  constructor
  · intro he
    have hp := mul_nonneg (sq_nonneg (X.r 0 θ φ)) (X.hp0nn θ φ)
    have hm := X.matter_ge_coulomb θ φ
    have hp' : X.r 0 θ φ ^ 2 * X.p0 (nVec θ φ) = 0 := by linarith
    have hm' : X.matter θ φ - X.cq θ φ * X.Iinv θ φ = 0 := by linarith
    refine ⟨(mul_eq_zero.mp hp').resolve_left (pow_ne_zero 2 (X.r_ne _ _ _)), fun s hs => ?_⟩
    have hc₁ : Continuous (fun z => X.r z θ φ ^ 2 * X.ee z θ φ) :=
      ((X.C3_r.slice θ φ).fun_pow 2).fun_mul (X.C3_ee.slice θ φ)
    have hc₂ : Continuous (fun z => X.cq θ φ * (1 / X.r z θ φ ^ 2)) :=
      continuous_const.mul (X.C3_rinv.slice θ φ)
    rw [SmoothBalanceSheet.matter, Iinv, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)] at hm'
    have hn : ∀ z ∈ Icc 0 (X.T (nVec θ φ)),
        0 ≤ X.r z θ φ ^ 2 * X.ee z θ φ - X.cq θ φ * (1 / X.r z θ φ ^ 2) := by
      intro z hz
      rw [sub_nonneg, mul_one_div, div_le_iff₀ (pow_pos (X.r_pos z θ φ) 2)]
      refine (X.cq_le θ φ hz).trans_eq ?_
      unfold SmoothBalanceSheet.ee
      ring
    have hz := interval_zero (X.hTpos θ φ) (hc₁.fun_sub hc₂) hn hm' s hs
    rw [sub_eq_zero, mul_one_div, eq_div_iff (pow_ne_zero _ (X.r_ne _ _ _))] at hz
    rw [← hz]
    ring
  · rintro ⟨hp, he⟩
    have h := X.chargeIntegral θ φ ⟨(X.hTpos θ φ).le, le_rfl⟩ he
    rw [hp, SmoothBalanceSheet.matter, Iinv, h]
    ring

end ChargedSheet

end

end NullPenrose.Characteristic
