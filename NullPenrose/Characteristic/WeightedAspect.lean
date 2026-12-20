module

public import NullPenrose.Characteristic.RoundAspect
public import NullPenrose.Characteristic.BoostBeckner

/-!
# The finite observation in every boosted frame

The integral of the original measured density against any future unit time
direction is reduced to the sharp round estimate in that sky, a current
square, the cosmological volume and the energy of actual matter.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

open Boost

lemma divS_sub {A B : V3 → V3} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (θ φ : ℝ) : divS (fun x => A x - B x) θ φ = divS A θ φ - divS B θ φ := by
  have h := divS_add (hA.sub hB) hB θ φ
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma boost_square {r : ℝ} (hr : 0 < r) (C G : V3) :
    r / 3 * ((C + (1 / r) • G) ⬝ᵥ (C + (1 / r) • G)) =
      (G ⬝ᵥ G) / (4 * r) + G ⬝ᵥ C +
      r / 3 * ((C - (1 / (2 * r)) • G) ⬝ᵥ (C - (1 / (2 * r)) • G)) := by
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm C G]
  field_simp
  ring

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

/-- Positive ambient extension of the initial radius. -/
def initial (x : V3) : ℝ := exp (S.ℓ (0, x))

lemma initial_C2 : ContDiff ℝ 2 S.initial := contDiff_exp.comp (contDiff_slice S.hℓ 0)

lemma initial_pos (x : V3) : 0 < S.initial x := exp_pos _

lemma initial_eq (hj : S.NoNullFlux) (θ φ : ℝ) :
    S.initial (nVec θ φ) = S.ua (nVec θ φ) := S.ri_eq_ua hj θ φ

lemma grad_initial (hj : S.NoNullFlux) (θ φ : ℝ) :
    tgrad S.initial (nVec θ φ) = tgrad S.ua (nVec θ φ) :=
  tgrad_congr_S2 (S.initial_C2.of_le (by norm_num)) (S.hua.of_le (by norm_num))
    (S.initial_eq hj) θ φ

/-- The connection with the change of frame included. -/
def shifted (v : V3) (t : ℝ) (x : V3) : V3 := S.W (0, x) - drift v t x

lemma shifted_C1 (v : V3) (t : ℝ) : ContDiff ℝ 1 (S.shifted v t) :=
  (contDiff_slice S.hW 0).sub ((drift_C2 v t).of_le (by norm_num))

lemma shifted_tan (v : V3) (t : ℝ) (x : V3) (hx : x ⬝ᵥ x = 1) :
    S.shifted v t x ⬝ᵥ x = 0 := by
  rw [shifted, sub_dotProduct, S.hW_tan 0 x hx, drift_tangent v t x hx, sub_self]

lemma shifted_div {v : V3} (hv : v ⬝ᵥ v = 1) (t θ φ : ℝ) :
    divS (S.shifted v t) θ φ =
      jdiv S.W 0 θ φ - (1 / fac v t (nVec θ φ) ^ 2 - 1) := by
  unfold shifted
  rw [divS_sub (contDiff_slice S.hW 0) ((drift_C2 v t).of_le (by norm_num)),
    div_drift hv t, jdiv_slice S.hW]

lemma shifted_covariance {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    {x : V3} (hx : x ⬝ᵥ x = 1) :
    S.W (0, x) + (1 / S.initial x) • tgrad S.initial x =
      S.shifted v t x + (1 / scaled v t S.initial x) • tgrad (scaled v t S.initial) x := by
  unfold scaled
  rw [shifted, tgrad_mul ((fac_C2 v t).of_le (by norm_num))
    (S.initial_C2.of_le (by norm_num))]
  dsimp only
  rw [grad_fac_drift hv t hx]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(fac_pos v t x).ne', (S.initial_pos x).ne']
  ring

/-- The error of the boosted current relative to its minimizing value. -/
def deviation (v : V3) (t : ℝ) (x : V3) : V3 :=
  S.shifted v t x - (1 / (2 * scaled v t S.initial x)) • tgrad (scaled v t S.initial) x

def connectionDefect (v : V3) (t : ℝ) (x : V3) : ℝ :=
  scaled v t S.initial x / 3 * (S.deviation v t x ⬝ᵥ S.deviation v t x)

lemma deviation_C1 (v : V3) (t : ℝ) : ContDiff ℝ 1 (S.deviation v t) :=
  (S.shifted_C1 v t).sub ((contDiff_const.div
    (contDiff_const.mul ((scaled_C2 v t S.initial_C2).of_le (by norm_num)))
    (fun x => mul_ne_zero (by norm_num) (scaled_pos v t S.initial_pos x).ne')).smul
      (contDiff_tgrad (scaled_C2 v t S.initial_C2)))

lemma defect_C1 (v : V3) (t : ℝ) : ContDiff ℝ 1 (S.connectionDefect v t) :=
  (((scaled_C2 v t S.initial_C2).of_le (by norm_num)).div_const _).mul
    (contDiff_dot (S.deviation_C1 v t) (S.deviation_C1 v t))

lemma defect_nonneg (v : V3) (t : ℝ) (x : V3) : 0 ≤ S.connectionDefect v t x :=
  mul_nonneg (div_nonneg (scaled_pos v t S.initial_pos _).le (by norm_num)) (dot_self_nonneg' _)

/-- Angular flux in the pointwise boosted balance. -/
def boostFlux (v : V3) (t : ℝ) (x : V3) : V3 := scaled v t S.initial x • S.shifted v t x

lemma boostFlux_C1 (v : V3) (t : ℝ) : ContDiff ℝ 1 (S.boostFlux v t) :=
  ((scaled_C2 v t S.initial_C2).of_le (by norm_num)).smul (S.shifted_C1 v t)

lemma boostFlux_tan (v : V3) (t : ℝ) (x : V3) (hx : x ⬝ᵥ x = 1) :
    S.boostFlux v t x ⬝ᵥ x = 0 := by
  rw [boostFlux, smul_dotProduct, S.shifted_tan v t x hx, smul_zero]

lemma weighted_scalar {f u : ℝ} (hf : 0 < f) (hu : 0 < u) (D ν X : ℝ) (C G : V3) :
    let p := f * u
    let B := C + (1 / p) • G
    let H := C - (1 / (2 * p)) • G
    f * (u + ν * u ^ 3 + u * D + u / 3 * (B ⬝ᵥ B) + X) =
      u / f + G ⬝ᵥ G / (4 * p) + ν * (f * u ^ 3) +
      p / 3 * (H ⬝ᵥ H) + f * X + (p * (D - (1 / f ^ 2 - 1)) + G ⬝ᵥ C) := by
  dsimp only
  rw [mul_add, mul_add, ← mul_assoc f (u / 3), ← mul_div_assoc, boost_square (mul_pos hf hu)]
  field_simp
  ring

/-- Pointwise decomposition into the comparison energy, cosmological volume,
connection defect, actual excess, and a divergence of a smooth tangent field. -/
theorem weighted_aspect (hj : S.NoNullFlux) (hm : S.Momentum)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t θ φ : ℝ) :
    let x := nVec θ φ
    fac v t x * S.toDatum.LHS θ φ =
      weightedCost v t S.initial x + S.ν * (fac v t x * S.initial x ^ 3) +
      S.connectionDefect v t x + fac v t x * S.excess θ φ +
      divS (S.boostFlux v t) θ φ := by
  dsimp only
  rw [S.aspect_eq hj hm, ← S.initial_eq hj, ← S.grad_initial hj,
    S.shifted_covariance hv t (nVec_unit θ φ)]
  unfold boostFlux
  rw [divS_scale ((scaled_C2 v t S.initial_C2).of_le (by norm_num))
      (S.shifted_C1 v t) (S.shifted_tan v t), S.shifted_div hv t]
  exact weighted_scalar (fac_pos v t _) (S.initial_pos _) _ _ _ (S.shifted v t _)
    (tgrad (scaled v t S.initial) _)

/-- The part of the measured density left after removing the zeroth-cut
pressure and the matter energy accumulated along each generator. -/
def geometricAspect (θ φ : ℝ) : ℝ := S.toDatum.LHS θ φ - S.excess θ φ

lemma geometricAspect_cont : C2 S.geometricAspect := S.toDatum.C2_LHS.sub S.C2_excess

/-- The weighted mean of the measured geometric contribution. -/
def geometricMean (v : V3) (t : ℝ) : ℝ :=
  ∫ ω : ℝ × ℝ, fac v t (nVec ω.1 ω.2) * S.geometricAspect ω.1 ω.2 ∂skyProb

lemma cost_int (v : V3) (t : ℝ) :
    Integrable (fun ω : ℝ × ℝ => weightedCost v t S.initial (nVec ω.1 ω.2)) skyProb :=
  int_C2 (C2_comp (weightedCost_C1 v t S.initial_C2 S.initial_pos).continuous)

lemma cube_int (v : V3) (t : ℝ) :
    Integrable (fun ω : ℝ × ℝ =>
      fac v t (nVec ω.1 ω.2) * S.initial (nVec ω.1 ω.2) ^ 3) skyProb :=
  int_C2 (F := fun θ φ => fac v t (nVec θ φ) * S.initial (nVec θ φ) ^ 3)
    ((C2_comp (fac_C2 v t).continuous).fun_mul ((C2_comp S.initial_C2.continuous).fun_pow 3))

lemma defect_int (v : V3) (t : ℝ) :
    Integrable (fun ω : ℝ × ℝ => S.connectionDefect v t (nVec ω.1 ω.2)) skyProb :=
  int_C2 (C2_comp (S.defect_C1 v t).continuous)

/-- The geometric energy in every boosted frame, computed from this one
characteristic sheet and its measured terminal graph. -/
theorem weighted_balance (hj : S.NoNullFlux) (hm : S.Momentum)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    S.geometricMean v t =
      (∫ ω : ℝ × ℝ, weightedCost v t S.initial (nVec ω.1 ω.2) ∂skyProb) +
      S.ν * (∫ ω : ℝ × ℝ, fac v t (nVec ω.1 ω.2) * S.initial (nVec ω.1 ω.2) ^ 3 ∂skyProb) +
      ∫ ω : ℝ × ℝ, S.connectionDefect v t (nVec ω.1 ω.2) ∂skyProb := by
  have h0 := integral_divS_skyProb (S.boostFlux_C1 v t) (S.boostFlux_tan v t)
  have iC := S.cost_int v t
  have iV := (S.cube_int v t).const_mul S.ν
  have iD := S.defect_int v t
  have iF := int_C2 (continuous_divS (S.boostFlux_C1 v t))
  rw [← integral_const_mul, ← integral_add iC iV,
    ← integral_add (iC.fun_add iV) iD, ← add_zero (∫ _, _ ∂skyProb), ← h0,
    ← integral_add ((iC.fun_add iV).fun_add iD) iF]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only [geometricAspect]
  rw [mul_sub, S.weighted_aspect hj hm hv t]
  ring

theorem geometric_ge (hj : S.NoNullFlux) (hm : S.Momentum) (hν : 0 ≤ S.ν)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    S.aC + S.ν * S.aC ^ 3 ≤ S.geometricMean v t := by
  rw [S.weighted_balance hj hm hv t]
  exact le_add_of_le_of_nonneg (add_le_add
    (weighted_bound hv t S.initial_C2 S.initial_pos)
    (mul_le_mul_of_nonneg_left (weighted_cube hv t S.initial_C2 S.initial_pos) hν))
    (integral_nonneg fun _ => S.defect_nonneg _ _ _)

/-- The initial geometric fields in a frame in which they are round and
connection-free. -/
def RestGeometry (v : V3) (t : ℝ) : Prop :=
  ∀ θ φ, scaled v t S.initial (nVec θ φ) = S.aC ∧ S.shifted v t (nVec θ φ) = 0

lemma grad_zero_of_scaled {v : V3} {t : ℝ}
    (hs : ∀ θ φ, scaled v t S.initial (nVec θ φ) = S.aC) (θ φ : ℝ) :
    tgrad (scaled v t S.initial) (nVec θ φ) = 0 := by
  rw [tgrad_congr_S2 (g := fun _ => S.aC)
    ((scaled_C2 v t S.initial_C2).of_le (by norm_num)) contDiff_const hs, tgrad_const]
  rfl

lemma geometric_rigid (hj : S.NoNullFlux) (hm : S.Momentum) (hν : 0 ≤ S.ν)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    (he : S.geometricMean v t = S.aC + S.ν * S.aC ^ 3) : S.RestGeometry v t := by
  rw [S.weighted_balance hj hm hv t] at he
  have hc : S.aC ≤ ∫ ω : ℝ × ℝ, weightedCost v t S.initial (nVec ω.1 ω.2) ∂skyProb :=
    weighted_bound hv t S.initial_C2 S.initial_pos
  have hv' : S.aC ^ 3 ≤ ∫ ω : ℝ × ℝ,
      fac v t (nVec ω.1 ω.2) * S.initial (nVec ω.1 ω.2) ^ 3 ∂skyProb :=
    weighted_cube hv t S.initial_C2 S.initial_pos
  have hV := mul_le_mul_of_nonneg_left hv' hν
  have hd : 0 ≤ ∫ ω : ℝ × ℝ, S.connectionDefect v t (nVec ω.1 ω.2) ∂skyProb :=
    integral_nonneg fun _ => S.defect_nonneg _ _ _
  have hc' : (∫ ω : ℝ × ℝ, weightedCost v t S.initial (nVec ω.1 ω.2) ∂skyProb) = S.aC :=
    by linarith
  have hd' : (∫ ω : ℝ × ℝ, S.connectionDefect v t (nVec ω.1 ω.2) ∂skyProb) = 0 :=
    by linarith
  have hs : ∀ θ φ, scaled v t S.initial (nVec θ φ) = S.aC :=
    fun θ φ => weighted_rigid hv t S.initial_C2 S.initial_pos hc' (nVec_unit θ φ)
  have hz := sky_zero (C2_comp (S.defect_C1 v t).continuous)
    (fun _ _ => S.defect_nonneg _ _ _) hd'
  intro θ φ
  obtain ⟨ω, hω, hωx⟩ := exists_skyDomain_nVec (nVec_unit θ φ)
  have hw := hz ω hω
  rw [hωx, connectionDefect, deviation, S.grad_zero_of_scaled hs, smul_zero, sub_zero] at hw
  exact ⟨hs θ φ, eq_zero_of_dot_self_le ((mul_eq_zero.mp hw).resolve_left
    (div_pos (scaled_pos v t S.initial_pos _) (by norm_num)).ne').le⟩

lemma geometric_eq_of_rest (hj : S.NoNullFlux) (hm : S.Momentum)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) (hr : S.RestGeometry v t) :
    S.geometricMean v t = S.aC + S.ν * S.aC ^ 3 := by
  have hs := fun θ φ => (hr θ φ).1
  have hz := S.grad_zero_of_scaled hs
  have hd (θ φ : ℝ) : S.connectionDefect v t (nVec θ φ) = 0 := by
    rw [connectionDefect, deviation, hz, (hr θ φ).2]
    simp
  have hc (θ φ : ℝ) : weightedCost v t S.initial (nVec θ φ) =
      S.aC * (1 / fac v t (nVec θ φ) ^ 2) := by
    rw [weightedCost, hz, zero_dotProduct, zero_div, add_zero, ← hs θ φ, scaled]
    field_simp [(fac_pos v t _).ne']
  have hV (θ φ : ℝ) : fac v t (nVec θ φ) * S.initial (nVec θ φ) ^ 3 =
      S.aC ^ 3 * (1 / fac v t (nVec θ φ) ^ 2) := by
    rw [← hs θ φ, scaled]
    field_simp [(fac_pos v t _).ne']
  rw [S.weighted_balance hj hm hv t]
  simp only [hc, hV, hd, integral_const_mul, inverse_mean hv t, integral_zero, mul_one, add_zero]

theorem geometric_eq_iff (hj : S.NoNullFlux) (hm : S.Momentum) (hν : 0 ≤ S.ν)
    {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    S.geometricMean v t = S.aC + S.ν * S.aC ^ 3 ↔ S.RestGeometry v t :=
  ⟨S.geometric_rigid hj hm hν hv t, S.geometric_eq_of_rest hj hm hv t⟩

end SmoothBalanceSheet

end

end NullPenrose.Characteristic
