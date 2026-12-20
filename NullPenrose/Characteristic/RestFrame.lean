module

public import NullPenrose.Characteristic.InvariantRound

/-!
# The null constraints in a rest frame

A boost changes the affine foliation as well as the sky metric. We compute
the actual connection and expansion on those new graphs. The trace of the
cross-focusing equation recovers the Schwarzschild or Coulomb law.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

open Boost

namespace Boost

/-- A constant affine time in the boosted frame is a graph in the old one. -/
def cut (v : V3) (t c : ℝ) (x : V3) : ℝ := c / fac v t x

lemma cut_C2 (v : V3) (t c : ℝ) : ContDiff ℝ 2 (cut v t c) :=
  contDiff_const.div (fac_C2 v t) (fun x => (fac_pos v t x).ne')

lemma cut_recover (v : V3) (t s : ℝ) (x : V3) :
    cut v t (fac v t x * s) x = s := by
  rw [cut, mul_div_cancel_left₀ _ (fac_pos _ _ _).ne']

lemma grad_cut {v : V3} (hv : v ⬝ᵥ v = 1) (t c : ℝ) {x : V3} (hx : x ⬝ᵥ x = 1) :
    tgrad (cut v t c) x = (-cut v t c x) • drift v t x := by
  have he : (fun y => fac v t y * cut v t c y) = fun _ => c := by
    funext y
    rw [cut, mul_div_cancel₀ _ (fac_pos _ _ _).ne']
  have h := tgrad_mul ((fac_C2 v t).of_le (by norm_num)) ((cut_C2 v t c).of_le (by norm_num))
  rw [he, tgrad_const] at h
  have h' := congrFun h x
  dsimp only [Pi.zero_apply] at h'
  rw [grad_fac_drift hv t hx, smul_smul, mul_comm, ← smul_smul, ← smul_add] at h'
  have hz := (smul_eq_zero.mp h'.symm).resolve_left (fac_pos _ _ _).ne'
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hz

/-- The graph Laplacian at the point with old affine time `s`. -/
lemma lap_cut {v : V3} (hv : v ⬝ᵥ v = 1) (t c θ φ : ℝ) :
    let x := nVec θ φ
    lapS (cut v t c) θ φ =
      cut v t c x * (drift v t x ⬝ᵥ drift v t x - (1 / fac v t x ^ 2 - 1)) := by
  have hc := cut_C2 v t c
  have hV : ContDiff ℝ 1 (drift v t) := (drift_C2 v t).of_le (by norm_num)
  have hC : ContDiff ℝ 1 (fun x => cut v t c x • drift v t x) :=
    (hc.of_le (by norm_num)).smul hV
  have he : ∀ a b, tgrad (cut v t c) (nVec a b) =
      (0 : V3) - cut v t c (nVec a b) • drift v t (nVec a b) := fun a b => by
    rw [grad_cut hv t c (nVec_unit _ _), neg_smul, zero_sub]
  dsimp only
  rw [lapS_div hc, divS_congr_S2 (contDiff_tgrad hc) (contDiff_const.sub hC) he,
    divS_sub contDiff_const hC, divS_scale (hc.of_le (by norm_num)) hV (drift_tangent v t),
    grad_cut hv t c (nVec_unit _ _), div_drift hv t, smul_dotProduct, smul_eq_mul]
  simp only [divS, fderiv_const_apply, zero_apply, zero_dotProduct]
  ring

end Boost

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

/-- Rescaled radius on the new affine level through the given event. -/
def restR (v : V3) (t s θ φ : ℝ) : ℝ := fac v t (nVec θ φ) * S.r s θ φ

/-- Pulled-back connection on a constant new-affine-time cut. First take the
graph correction `w − dT/r`, then change null normalization by the reciprocal
of the boost scale. -/
def restW (v : V3) (t s θ φ : ℝ) : V3 :=
  let x := nVec θ φ
  let c := fac v t x * s
  S.W (s, x) - (1 / S.r s θ φ) • tgrad (cut v t c) x - drift v t x

/-- The graph expansion with the transverse null normal rescaled by `fac`. -/
def restP (v : V3) (t s θ φ : ℝ) : ℝ :=
  let x := nVec θ φ
  let c := fac v t x * s
  let k := tgrad (cut v t c) x
  fac v t x * (S.p s θ φ +
    (lapS (cut v t c) θ φ + 2 * (S.W (s, x) ⬝ᵥ k) - (k ⬝ᵥ k) / S.r s θ φ) /
      S.r s θ φ ^ 2)

lemma restR_pos (v : V3) (t s θ φ : ℝ) : 0 < S.restR v t s θ φ :=
  mul_pos (fac_pos v t _) (S.r_pos s θ φ)

lemma restW_initial {v : V3} (hv : v ⬝ᵥ v = 1) (t θ φ : ℝ) :
    S.restW v t 0 θ φ = S.shifted v t (nVec θ φ) := by
  dsimp only [restW, shifted]
  rw [grad_cut hv t _ (nVec_unit _ _), cut_recover]
  simp

lemma restR_eq (hj : S.NoNullFlux) {v : V3} {t : ℝ} (hr : S.RestGeometry v t) (θ φ : ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    S.restR v t s θ φ = fac v t (nVec θ φ) * s + S.aC := by
  rw [restR, S.r_eq_add hj θ φ hs, mul_add, ← S.initial_eq hj, ← (hr θ φ).1, scaled]

lemma grad_ua_rest (hj : S.NoNullFlux) {v : V3} (hv : v ⬝ᵥ v = 1) {t : ℝ}
    (hr : S.RestGeometry v t) (θ φ : ℝ) :
    tgrad S.ua (nVec θ φ) = -S.ua (nVec θ φ) • drift v t (nVec θ φ) := by
  have he : ∀ a b, S.ua (nVec a b) = cut v t S.aC (nVec a b) := by
    intro a b
    rw [cut, ← (hr a b).1, scaled, mul_div_cancel_left₀ _ (fac_pos v t _).ne', S.initial_eq hj]
  rw [tgrad_congr_S2 (S.hua.of_le (by norm_num))
    ((cut_C2 v t S.aC).of_le (by norm_num)) he, grad_cut hv t _ (nVec_unit _ _), ← he]

lemma transported_rest (hj : S.NoNullFlux) (hm : S.Momentum) {v : V3} (hv : v ⬝ᵥ v = 1)
    {t : ℝ} (hr : S.RestGeometry v t) (θ φ : ℝ) : S.transported (nVec θ φ) = 0 := by
  have h : S.W (0, nVec θ φ) = drift v t (nVec θ φ) := sub_eq_zero.mp (hr θ φ).2
  rw [S.transported_initial hj hm, h, S.grad_ua_rest hj hv hr, smul_smul,
    mul_neg, neg_smul, ← sq, add_neg_cancel]

lemma div_transported_rest (hj : S.NoNullFlux) (hm : S.Momentum)
    {v : V3} (hv : v ⬝ᵥ v = 1) {t : ℝ} (hr : S.RestGeometry v t) (θ φ : ℝ) :
    divS S.transported θ φ = 0 := by
  rw [divS_congr_S2 (g := fun _ => 0) S.hTransported contDiff_const
    (S.transported_rest hj hm hv hr)]
  simp [divS]

lemma W_rest (hj : S.NoNullFlux) (hm : S.Momentum) {v : V3} (hv : v ⬝ᵥ v = 1)
    {t : ℝ} (hr : S.RestGeometry v t) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    S.W (s, nVec θ φ) = (S.ua (nVec θ φ) / S.r s θ φ) • drift v t (nVec θ φ) := by
  rw [← S.flatW_eq_level hj hm (θ, φ) hs, S.flatW_eq_appended (θ, φ) hs.1]
  dsimp only
  rw [S.transported_rest hj hm hv hr, S.grad_ua_rest hj hv hr, ← S.r_eq_add hj θ φ hs,
    smul_zero, zero_sub, smul_smul, mul_neg, neg_smul, neg_neg, one_div, inv_mul_eq_div]

lemma restW_zero (hj : S.NoNullFlux) (hm : S.Momentum) {v : V3} (hv : v ⬝ᵥ v = 1)
    {t : ℝ} (hr : S.RestGeometry v t) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec θ φ))) : S.restW v t s θ φ = 0 := by
  dsimp only [restW]
  rw [S.W_rest hj hm hv hr θ φ hs, grad_cut hv t _ (nVec_unit _ _), cut_recover]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  field_simp [S.r_ne s θ φ]
  rw [S.r_eq_add hj θ φ hs]
  ring

lemma primitive_rest (hj : S.NoNullFlux) (hm : S.Momentum) {v : V3} (hv : v ⬝ᵥ v = 1)
    {t : ℝ} (hr : S.RestGeometry v t) (θ φ r : ℝ) :
    let x := nVec θ φ
    S.primitive θ φ r = r + S.ν * r ^ 3 +
      S.ua x ^ 2 * (drift v t x ⬝ᵥ drift v t x) / r := by
  dsimp only [primitive, roundPrimitive]
  rw [S.div_transported_rest hj hm hv hr, S.transported_rest hj hm hv hr, S.grad_ua_rest hj hv hr]
  simp only [smul_dotProduct, dotProduct_smul, dotProduct_zero, smul_eq_mul,
    zero_add, mul_zero, zero_div, add_zero, sub_zero]
  ring

lemma pressure_change {f u r : ℝ} (hf : 0 < f) (hu : 0 < u) (hr : 0 < r) (ν s d p M : ℝ)
    (hs : r = s + u)
    (hc : r ^ 2 * p + (r + ν * r ^ 3 + u ^ 2 * d / r) =
      u + ν * u ^ 3 + u ^ 2 * d / u + M) :
    (f * r) ^ 2 * (f * (p +
      (s * (d - (1 / f ^ 2 - 1)) + 2 * (u / r * (-s * d)) - (-s * (-s * d)) / r) /
        r ^ 2)) =
      f * u - f * r + ν * ((f * u) ^ 3 - (f * r) ^ 3) + f ^ 3 * M := by
  have h : u ^ 2 * d / u = u * d := (div_eq_iff hu.ne').mpr (by ring)
  rw [← sub_eq_iff_eq_add'.mpr hc, h]
  field_simp
  rw [hs]
  ring

/-- The expansion on the new affine level through each event. This identity
also allows nonzero radial matter between the cuts. -/
theorem restP_eq (hj : S.NoNullFlux) (hm : S.Momentum) {v : V3} (hv : v ⬝ᵥ v = 1)
    {t : ℝ} (hr : S.RestGeometry v t) (θ φ : ℝ) (hp : S.p0 (nVec θ φ) = 0)
    {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    let R := S.restR v t s θ φ
    R ^ 2 * S.restP v t s θ φ =
      S.aC - R + S.ν * (S.aC ^ 3 - R ^ 3) +
      fac v t (nVec θ φ) ^ 3 * ∫ z in (0 : ℝ)..s, S.r z θ φ ^ 2 * S.ee z θ φ := by
  have hc := S.cross_level hj hm θ φ hs
  rw [S.primitive_rest hj hm hv hr, S.primitive_rest hj hm hv hr, hp, mul_zero, zero_add] at hc
  dsimp only [restP, restR]
  rw [grad_cut hv t _ (nVec_unit _ _), lap_cut hv t, cut_recover, S.W_rest hj hm hv hr θ φ hs,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← (hr θ φ).1, scaled, S.initial_eq hj]
  exact pressure_change (fac_pos v t _) (S.ua_pos θ φ) (S.r_pos s θ φ) _ _ _ _ _
    (S.r_eq_add hj θ φ hs) hc

lemma restP_vacuum (hj : S.NoNullFlux) (hm : S.Momentum) {v : V3} (hv : v ⬝ᵥ v = 1)
    {t : ℝ} (hr : S.RestGeometry v t) (h : S.VacuumTrace) (θ φ : ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    let R := S.restR v t s θ φ
    S.restP v t s θ φ = -(1 - 2 * FiniteInequality.mν S.ν S.aC / R + S.ν * R ^ 2) / R := by
  have he := S.restP_eq hj hm hv hr θ φ (h θ φ).1 hs
  have hz := intervalIntegral.integral_congr_Ioo_of_le hs.1
    (f := fun z => S.r z θ φ ^ 2 * S.ee z θ φ)
    (g := fun _ => (0 : ℝ)) (μ := volume) (fun z hz => by
      dsimp only
      rw [(h θ φ).2 z ⟨hz.1.le, hz.2.le.trans hs.2⟩, mul_zero])
  simp only [hz, intervalIntegral.integral_zero, mul_zero, add_zero] at he
  dsimp only [FiniteInequality.mν]
  have hR := S.restR_pos v t s θ φ
  field_simp
  linarith

/-- The complete Schwarzschild constrained data in the new affine foliation.
The directions are identified by `act v t`, whose differential rescales the
round metric by `fac⁻²`. The transverse and connection fields below are the
actual graph transformations rather than quantities prescribed by the model. -/
def SchwarzschildFrame (v : V3) (t : ℝ) : Prop :=
  ∀ θ φ, S.p0 (nVec θ φ) = 0 ∧ ∀ s ∈ Icc 0 (S.T (nVec θ φ)),
    let R := S.restR v t s θ φ
    R = fac v t (nVec θ φ) * s + S.aC ∧
    S.restW v t s θ φ = 0 ∧ S.ee s θ φ = 0 ∧
    S.restP v t s θ φ = -(1 - 2 * FiniteInequality.mν S.ν S.aC / R + S.ν * R ^ 2) / R

lemma schwarzschild_iff (hj : S.NoNullFlux) (hm : S.Momentum)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    S.SchwarzschildFrame v t ↔ S.RestGeometry v t ∧ S.VacuumTrace := by
  constructor
  · intro h
    refine ⟨fun θ φ => ?_, fun θ φ => ⟨(h θ φ).1, fun s hs => ((h θ φ).2 s hs).2.2.1⟩⟩
    have h0 := (h θ φ).2 0 ⟨le_rfl, (S.hTpos θ φ).le⟩
    simp only [mul_zero, zero_add, S.restW_initial hv t] at h0
    exact ⟨h0.1, h0.2.1⟩
  · rintro ⟨hr, h⟩ θ φ
    exact ⟨(h θ φ).1, fun s hs => ⟨S.restR_eq hj hr θ φ hs, S.restW_zero hj hm hv hr θ φ hs,
      (h θ φ).2 s hs, S.restP_vacuum hj hm hv hr h θ φ hs⟩⟩

/-- Rigidity of the invariant bound including the full transverse expansion
in the rest frame, on the entire closed segment of every generator. -/
theorem thm_finite_schwarzschild (h : S.Admissible) (hν : 0 ≤ S.ν) :
    S.toDatum.En2 / 2 = Real.sqrt (‖S.dipole‖ ^ 2 + FiniteInequality.mν S.ν S.aC ^ 2) ↔
      ∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ S.SchwarzschildFrame v t := by
  rw [S.thm_finite_eq_iff h hν]
  exact exists_congr fun v => exists_congr fun t => and_congr_right fun hv =>
    (S.schwarzschild_iff h.noNull h.momentum hv t).symm

end SmoothBalanceSheet

/-- Nontriviality: the moving break with nonzero current is strictly above
the invariant bound, even after optimizing over all boosted frames. -/
theorem movingSheet_strict_invariant :
    Real.sqrt (‖movingSheet.dipole‖ ^ 2 +
      FiniteInequality.mν movingSheet.ν movingSheet.aC ^ 2) < movingSheet.toDatum.En2 / 2 := by
  refine lt_of_le_of_ne (movingSheet.thm_finite movingSheet_admissible zero_le_one) ?_
  intro he
  obtain ⟨v, t, hv, hr, _⟩ :=
    (movingSheet.thm_finite_eq_iff movingSheet_admissible zero_le_one).mp he.symm
  have ha := movingSheet.transported_rest movingSheet_noNull movingSheet_momentum hv hr (π / 2) 0
  have hg := tgrad_congr_S2 (movingSheet.hua.of_le (by norm_num))
    (contDiff_wu.of_le (by norm_num)) movingSheet_ua (π / 2) 0
  rw [movingSheet.transported_initial movingSheet_noNull movingSheet_momentum,
    hg, movingSheet_ua] at ha
  let x := nVec (π / 2) 0
  have hu : 0 < wu x := by
    have : 7 / 8 ≤ wu x := wu_ge _ _
    linarith
  change wu x ^ 2 • wW (0, x) + wu x • tgrad wu x = 0 at ha
  rw [wW, sub_zero, smul_smul, smul_smul, ← add_smul] at ha
  have hz := (smul_eq_zero.mp ha).resolve_left (by positivity)
  apply wW_ne
  change wW (0, x) = 0
  rw [wW, hz, smul_zero, smul_zero]

end

end NullPenrose.Characteristic
