module

public import NullPenrose.Characteristic.BoostJacobian

/-!
# The sharp round bound in a boosted sky

Minimizing the current on a complete round generator gives the sharp
spherical inequality for the square root of the radius. We obtain it from
the checked round fitting theorem, including its rigidity. A boost multiplies
the radius by the time factor and changes directions by its conformal action.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

open NullPenrose.Potential.Unconditional

namespace Boost

/-- The areal radius of a positive radius function in the given sky. -/
def areaRadius (u : V3 → ℝ) : ℝ :=
  Real.sqrt (∫ ω : ℝ × ℝ, u (nVec ω.1 ω.2) ^ 2 ∂skyProb)

/-- The complete generator whose conserved vector is `3 u ∇u / 2`. -/
def minimizingData {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x) :
    RoundDatum where
  uA := u
  huA := hu.of_le (by norm_num)
  huApos x _ := hpos x
  Cv ω := (-u (nVec ω.1 ω.2) / 2) • tgrad u (nVec ω.1 ω.2)
  hCv := ((hu.continuous.comp continuous_nVec).neg.div_const _).smul
    ((contDiff_tgrad hu).continuous.comp continuous_nVec)
  p0 _ := 0
  hp0 _ := le_rfl
  hp0c := continuousOn_const
  A := ∫ ω : ℝ × ℝ, u (nVec ω.1 ω.2) ∂skyProb
  κ := dc 1 / 2
  hκ0 := half_pos (dc_pos one_pos)
  hκ := half_lt_self (dc_pos one_pos)
  hA := le_rfl

/-- The price of the minimizing current. -/
def cost (u : V3 → ℝ) (x : V3) : ℝ :=
  u x + (tgrad u x ⬝ᵥ tgrad u x) / (4 * u x)

lemma cost_C1 {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x) :
    ContDiff ℝ 1 (cost u) :=
  (hu.of_le (by norm_num)).add ((contDiff_dot (contDiff_tgrad hu) (contDiff_tgrad hu)).div
    (contDiff_const.mul (hu.of_le (by norm_num))) (fun x => mul_ne_zero (by norm_num) (hpos x).ne'))

lemma minimizing_price {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x) :
    (minimizingData hu hpos).flatE2 =
      ∫ ω : ℝ × ℝ, cost u (nVec ω.1 ω.2) ∂skyProb := by
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  let x := nVec ω.1 ω.2
  have he (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      (minimizingData hu hpos).flatW ω s =
        ((s + u x) ^ 2)⁻¹ • ((3 * u x / 2) • tgrad u x) -
          (1 / (s + u x)) • tgrad u x := by
    have hn := (add_pos (show 0 < s from hs) (hpos x)).ne'
    simp only [RoundDatum.flatW, minimizingData, ← tgrad_eq_gradS]
    change ((s + u x) ^ 2)⁻¹ • ((-u x / 2) • tgrad u x + (u x - s) • tgrad u x) = _
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  have hc := appended_price ((3 * u x / 2) • tgrad u x) (tgrad u x) (hpos x)
  have hp := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (fun s hs => congrArg (fun w : V3 => w ⬝ᵥ w) (he s hs))
  rw [hp, hc]
  change u x + u x ^ 2 * 0 + _ = cost u x
  simp only [cost, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp [(hpos x).ne']
  ring

/-- Beckner's sharp inequality in radius variables. -/
theorem beckner {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x) :
    areaRadius u ≤ ∫ ω : ℝ × ℝ, cost u (nVec ω.1 ω.2) ∂skyProb := by
  rw [← minimizing_price hu hpos]
  exact round_penrose_unconditional (minimizingData hu hpos) hu

theorem beckner_rigid {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x)
    (he : (∫ ω : ℝ × ℝ, cost u (nVec ω.1 ω.2) ∂skyProb) = areaRadius u) :
    ∀ x, x ⬝ᵥ x = 1 → u x = areaRadius u := by
  rw [← minimizing_price hu hpos] at he
  have h := (round_penrose_unconditional_rigidity (minimizingData hu hpos) hu he).1
  intro x hx
  obtain ⟨ω, _, rfl⟩ := exists_skyDomain_nVec hx
  exact h ω

/-- The product before changing the angular argument. -/
def scaled (v : V3) (t : ℝ) (u : V3 → ℝ) (x : V3) : ℝ := fac v t x * u x

/-- Radius in the boosted angular coordinates. -/
def radius (v : V3) (t : ℝ) (u : V3 → ℝ) : V3 → ℝ := scaled v t u ∘ act v (-t)

/-- Price of the minimizing generator expressed in the original angular chart. -/
def weightedCost (v : V3) (t : ℝ) (u : V3 → ℝ) (x : V3) : ℝ :=
  u x / fac v t x + (tgrad (scaled v t u) x ⬝ᵥ tgrad (scaled v t u) x) /
    (4 * scaled v t u x)

lemma scaled_C2 (v : V3) (t : ℝ) {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (scaled v t u) := (fac_C2 v t).mul hu

lemma scaled_pos (v : V3) (t : ℝ) {u : V3 → ℝ} (hpos : ∀ x, 0 < u x) (x : V3) :
    0 < scaled v t u x := mul_pos (fac_pos _ _ _) (hpos x)

lemma radius_C2 (v : V3) (t : ℝ) {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (radius v t u) := (scaled_C2 v t hu).comp (act_C2 v (-t))

lemma radius_pos (v : V3) (t : ℝ) {u : V3 → ℝ} (hpos : ∀ x, 0 < u x) (x : V3) :
    0 < radius v t u x := scaled_pos v t hpos _

lemma weightedCost_C1 (v : V3) (t : ℝ) {u : V3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hpos : ∀ x, 0 < u x) : ContDiff ℝ 1 (weightedCost v t u) := by
  have hp := scaled_C2 v t hu
  exact ((hu.of_le (by norm_num)).div ((fac_C2 v t).of_le (by norm_num))
    (fun x => (fac_pos v t x).ne')).add
    ((contDiff_dot (contDiff_tgrad hp) (contDiff_tgrad hp)).div
      (contDiff_const.mul (hp.of_le (by norm_num)))
      (fun x => mul_ne_zero (by norm_num) (scaled_pos v t hpos x).ne'))

section Unit

variable {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
variable {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) (hpos : ∀ x, 0 < u x)

include hv

lemma radius_act (u : V3 → ℝ) (x : V3) (hx : x ⬝ᵥ x = 1) :
    radius v t u (act v t x) = scaled v t u x := by
  rw [radius, Function.comp_apply, act_inverse hv t hx]

include hu

lemma area_invariant : areaRadius (radius v t u) = areaRadius u := by
  rw [areaRadius, areaRadius,
    ← integral_comp_act hv t (((radius_C2 v t hu).pow 2).of_le (by norm_num))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [radius_act hv t _ _ (nVec_unit _ _), scaled, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (fac_pos _ _ _).ne')]

lemma cube_transform :
    ∫ ω : ℝ × ℝ, radius v t u (nVec ω.1 ω.2) ^ 3 ∂skyProb =
      ∫ ω : ℝ × ℝ, fac v t (nVec ω.1 ω.2) * u (nVec ω.1 ω.2) ^ 3 ∂skyProb := by
  rw [← integral_comp_act hv t (((radius_C2 v t hu).pow 3).of_le (by norm_num))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [radius_act hv t _ _ (nVec_unit _ _), scaled]
  field_simp [(fac_pos _ _ _).ne']

include hpos

lemma cost_transform :
    ∫ ω : ℝ × ℝ, cost (radius v t u) (nVec ω.1 ω.2) ∂skyProb =
      ∫ ω : ℝ × ℝ, weightedCost v t u (nVec ω.1 ω.2) ∂skyProb := by
  rw [← integral_comp_act hv t (cost_C1 (radius_C2 v t hu) (radius_pos v t hpos))]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  have h := grad_sq hv t (nVec_unit ω.1 ω.2)
    ((scaled_C2 v t hu).of_le (by norm_num))
    ((radius_C2 v t hu).of_le (by norm_num)) (radius_act hv t u)
  rw [cost, radius_act hv t _ _ (nVec_unit _ _), h, weightedCost]
  unfold scaled
  field_simp [(fac_pos _ _ _).ne', (hpos _).ne']

theorem weighted_bound :
    areaRadius u ≤ ∫ ω : ℝ × ℝ, weightedCost v t u (nVec ω.1 ω.2) ∂skyProb := by
  rw [← cost_transform hv t hu hpos, ← area_invariant hv t hu]
  exact beckner (radius_C2 v t hu) (radius_pos v t hpos)

theorem weighted_rigid
    (he : (∫ ω : ℝ × ℝ, weightedCost v t u (nVec ω.1 ω.2) ∂skyProb) = areaRadius u)
    {x : V3} (hx : x ⬝ᵥ x = 1) : fac v t x * u x = areaRadius u := by
  rw [← cost_transform hv t hu hpos, ← area_invariant hv t hu] at he
  have h := beckner_rigid (radius_C2 v t hu) (radius_pos v t hpos) he _ (act_unit hv t hx)
  rw [radius_act hv t _ _ hx, area_invariant hv t hu] at h
  exact h

theorem weighted_cube :
    areaRadius u ^ 3 ≤ ∫ ω : ℝ × ℝ, fac v t (nVec ω.1 ω.2) * u (nVec ω.1 ω.2) ^ 3 ∂skyProb := by
  rw [← cube_transform hv t hu, ← area_invariant hv t hu]
  have h := (radius_C2 v t hu).continuous.comp continuous_nVec
  apply FiniteInequality.cube_mean_ge (P := skyProb)
    (u := fun ω => radius v t u (nVec ω.1 ω.2))
    (Real.sqrt_nonneg _) (fun _ => (radius_pos _ _ hpos _).le)
    (integrable_skyProb (h.pow 2).continuousOn) (integrable_skyProb (h.pow 3).continuousOn)
  exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).le

end Unit

end Boost

end

end NullPenrose.Characteristic
