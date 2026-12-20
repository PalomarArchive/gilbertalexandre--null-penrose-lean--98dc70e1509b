module

public import NullPenrose.Uniformization.SkyDiffeomorphism

/-!
# Lemma 13 on the spherical function scales

No symmetry restriction is imposed. A covariant tensor uses
the largest scalar norm of its ambient components after tangential
projection. For a field `Y`, `‖pack hY‖` is the maximum over the components
of its value and of the first derivative of its radial extension on the
unit sphere. These norms require no choice of local coordinates at a pole.

The displacement is perpendicular in round `L²` to every conformal Killing
field. Uniqueness compares arbitrary ambient extensions and asserts
equality of their restrictions to the sphere.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

open Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK GeometricPullback

section Generic

variable {α : Exponent} [S : FunctionScale α]

/-- The intrinsic pullback equation on the entire sphere. -/
def Equation (h : Sph → End3) (a : Scalar) (Y : V3 → V3) : Prop :=
  ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
    h x u ⬝ᵥ v = Real.exp (2 * a x) *
      (fderiv ℝ (move Y) (pt x) u ⬝ᵥ fderiv ℝ (move Y) (pt x) v)

lemma bundle_field (e : E) : bundle (field_regular e) (field_gauge e) = e.2 := by
  apply W_ext
  intro x
  rw [bundle_value, field, extension_pt]

lemma pack_field_norm (e : E) : ‖pack (field_regular e)‖ = ‖e.2‖ := by
  change ‖bundle (field_regular e) (field_gauge e)‖ = _
  rw [bundle_field]

lemma bundle_move_der {Z : V3 → V3} (a : Scalar) (hz : Field Z) (hg : Gauge (Z ∘ pt))
    {x : Sph} {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    fderiv ℝ (changeSky (a, bundle hz hg)) (pt x) u = fderiv ℝ (move Z) (pt x) u := by
  let e : E := (a, bundle hz hg)
  have hv : field e (pt x) = Z (pt x) := by
    rw [field, extension_pt]
    exact bundle_value hz hg x
  have hd : fderiv ℝ (field e) (pt x) u = fderiv ℝ Z (pt x) u := by
    rw [field_der]
    exact bundle_mat hz hg hu
  change fderiv ℝ (move (field e)) (pt x) u = _
  rw [fderiv_move (((field_regular e).c1 x).differentiableAt one_ne_zero),
    fderiv_move ((hz.c1 x).differentiableAt one_ne_zero), hv, hd]

lemma bundle_equation {h : Sph → End3} (ht : IsTensor h)
    {Z : V3 → V3} {a : Scalar} (hz : Field Z) (hg : Gauge (Z ∘ pt))
    (he : Equation h a Z) : Uniformizes (entries h ht) (a, bundle hz hg) := by
  intro x u v hu hv
  rw [mat_entries, bundle_move_der a hz hg hu, bundle_move_der a hz hg hv]
  exact he x u v hu hv

/-- **Lemma 13 on the full non-zonal class at a fixed scale.** Every sufficiently
small perturbation of the round symmetric tensor admits a unique small
normalized exponential uniformization. The comparison radius and the
constant in the linear bound are independent of the input. -/
theorem lemma13_scale :
    ∃ ε > 0, ∃ C > 0, ∃ δ > 0, ∀ h : Sph → End3, ∀ ht : IsTensor h,
      (∀ x, h x (pt x) = 0) → (∀ x u v, h x u ⬝ᵥ v = h x v ⬝ᵥ u) →
      ‖entries h ht - round‖ < ε →
      ∃ a : Scalar, ∃ Y : V3 → V3, ∃ hY : Field Y,
        Gauge (Y ∘ pt) ∧ PositiveDiffeo (move Y) ∧ Equation h a Y ∧
        ‖a‖ + ‖pack hY‖ < δ ∧ ‖a‖ + ‖pack hY‖ ≤ C * ‖entries h ht - round‖ ∧
        ∀ b : Scalar, ∀ Z : V3 → V3, ∀ hZ : Field Z, Gauge (Z ∘ pt) →
          ‖b‖ + ‖pack hZ‖ < δ → Equation h b Z →
          b = a ∧ ∀ x, Z (pt x) = Y (pt x) := by
  obtain ⟨ε, hε, C, hC, U, hU, h⟩ := inverse_near_round
  have hn : ∀ᶠ e in 𝓝 (0 : E), e ∈ U ∧ PositiveDiffeo (changeSky e) :=
    (eventually_mem_set.mpr hU).and eventually_diffeo
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hn
  have hC' : 0 < 2 * C + 1 := by positivity
  refine ⟨min ε (δ / (2 * C + 1)), lt_min hε (div_pos hδ hC'), 2 * C + 1, hC',
    δ, hδ, fun A ht hn hs hd => ?_⟩
  have hc : Covariant (entries A ht) :=
    ⟨fun x => by rw [mat_entries, hn], fun x u v => by rw [mat_entries, hs]⟩
  obtain ⟨e, _, hp, he, hu⟩ := h _ hc (lt_min_iff.mp hd).1
  have hb : ‖e.1‖ + ‖pack (field_regular e)‖ ≤ (2 * C + 1) * ‖entries A ht - round‖ := by
    rw [pack_field_norm, add_mul, one_mul, mul_assoc]
    linarith [norm_fst_le e, norm_snd_le e, norm_nonneg (entries A ht - round)]
  have hsmall := hb.trans_lt ((lt_div_iff₀' hC').mp (lt_min_iff.mp hd).2)
  have hd₁ : dist e 0 < δ := by
    rw [dist_zero_right]
    rw [pack_field_norm] at hsmall
    exact (Prod.norm_def e).le.trans_lt ((max_le
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))).trans_lt hsmall)
  refine ⟨e.1, field e, field_regular e, field_gauge e, (hnear hd₁).2, ?_, hsmall, hb,
    fun b Z hZ hg hz hEq => ?_⟩
  · intro x u v hu' hv'
    have heq := hp x u v hu' hv'
    rw [mat_entries] at heq
    exact heq
  · let d : E := (b, bundle hZ hg)
    have hd₂ : dist d 0 < δ := by
      rw [dist_zero_right, Prod.norm_def]
      change max ‖b‖ ‖pack hZ‖ < δ
      exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))).trans_lt hz
    have heq := hu d (hnear hd₂).1 (bundle_equation ht hZ hg hEq)
    refine ⟨congrArg Prod.fst heq, fun x => ?_⟩
    have hdv : field d (pt x) = Z (pt x) := by
      rw [field, extension_pt]
      exact bundle_value hZ hg x
    rw [← hdv, heq]

end Generic

section Half

local instance : FunctionScale halfExponent := HolderSpace.scale halfExponent

/-- The original half-Hölder case of non-zonal uniformization. -/
theorem lemma13_half :
    ∃ ε > 0, ∃ C > 0, ∃ δ > 0, ∀ h : Sph → End3, ∀ ht : IsTensor h,
      (∀ x, h x (pt x) = 0) → (∀ x u v, h x u ⬝ᵥ v = h x v ⬝ᵥ u) →
      ‖entries h ht - round‖ < ε →
      ∃ a : Scalar, ∃ Y : V3 → V3, ∃ hY : Field Y,
        Gauge (Y ∘ pt) ∧ PositiveDiffeo (move Y) ∧ Equation h a Y ∧
        ‖a‖ + ‖pack hY‖ < δ ∧ ‖a‖ + ‖pack hY‖ ≤ C * ‖entries h ht - round‖ ∧
        ∀ b : Scalar, ∀ Z : V3 → V3, ∀ hZ : Field Z, Gauge (Z ∘ pt) →
          ‖b‖ + ‖pack hZ‖ < δ → Equation h b Z →
          b = a ∧ ∀ x, Z (pt x) = Y (pt x) :=
  lemma13_scale

end Half

end

end NullPenrose.Uniformization.Sky
