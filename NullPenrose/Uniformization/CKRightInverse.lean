module

public import NullPenrose.Uniformization.CKAverage

/-!
# Surjectivity of the conformal Killing operator on Hölder data

The solution is a tangent field on the actual unit sphere. Its ambient
extension is `C¹` in a neighborhood of each sky point, with all first
derivatives Hölder on the sky. The ambient extension is used only
for computing the intrinsic derivative on tangent vectors.
-/

@[expose] public section

namespace NullPenrose.Uniformization.CK

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open MeasureTheory Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder

/-- Every pole has normalized measure zero. -/
lemma ae_ne_sky (x : Sph) : ∀ᵐ y ∂skyMeasure, y ≠ x := by
  obtain ⟨hi, h⟩ := integral_cap_one x (R := 0) le_rfl
  have hn : ∀ y : Sph, 0 ≤ Set.indicator (Set.Iic 0) (fun _ => (1:ℝ))
      ‖(y:Fit.E3) - x‖ := fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm (h.trans (by norm_num)) (integral_nonneg hn))
  filter_upwards [hz] with y hy
  intro he
  subst y
  simp at hy

variable {x y : Sph}

def invGap (x y : Sph) := (1 - pt x ⬝ᵥ pt y)⁻¹

lemma invGap_mul (hxy : y ≠ x) : invGap x y * (1 - pt x ⬝ᵥ pt y) = 1 := by
  refine inv_mul_cancel₀ ?_
  have hy : 0 < ‖(x:Fit.E3) - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun h => hxy (Subtype.ext h.symm)))
  have h := norm_sub_sq_sph x y
  change ‖(x:Fit.E3) - y‖ ^ 2 = 2 - 2 * (pt x ⬝ᵥ pt y) at h
  nlinarith

lemma k_eq (hxy : y ≠ x) : pt x + k x y = invGap x y • (pt x - pt y) := by
  have hk : k x y = invGap x y • ((pt x ⬝ᵥ pt y) • pt x - pt y) := by
    rw [k, gK, map_smul, map_sub, map_smul]
    rfl
  rw [hk]
  calc
    _ = (invGap x y * (1 - pt x ⬝ᵥ pt y)) • pt x +
        invGap x y • ((pt x ⬝ᵥ pt y) • pt x - pt y) := by rw [invGap_mul hxy, one_smul]
    _ = _ := by module

lemma dk_eq {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    u + dk x y u = invGap x y • u +
      (invGap x y ^ 2 * (u ⬝ᵥ pt y)) • (pt x - pt y) := by
  have h₁ : 2 * (‖(x:Fit.E3) - y‖ ^ 2)⁻¹ = invGap x y := by
    rw [norm_sub_sq_sph, show 2 - 2 * dotE x y = 2 * (1 - dotE x y) by ring, mul_inv]
    change 2 * ((2:ℝ)⁻¹ * invGap x y) = _
    ring
  have h₂ : 4 * ((‖(x:Fit.E3) - y‖ ^ 2) ^ 2)⁻¹ = invGap x y ^ 2 := by
    rw [← h₁, mul_pow, inv_pow]
    norm_num
  have hi : inner ℝ ((x:Fit.E3) - y) (lift u) = -(u ⬝ᵥ pt y) := by
    rw [inner_sub_left, ← dotE_eq_inner, ← dotE_eq_inner]
    change pt x ⬝ᵥ u - pt y ⬝ᵥ u = _
    rw [hu, dotProduct_comm (pt y), zero_sub]
  rw [dk, DK, h₁, h₂, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    rk1_apply, hi, map_sub, map_smul, map_smul, map_smul, map_sub, ofLpL_lift]
  change u + ((invGap x y - 1) • u - invGap x y ^ 2 • (-(u ⬝ᵥ pt y) • (pt x - pt y))) = _
  module

lemma Avg.dot {f : Sph → V3} {a : V3} (h : ∀ i, Avg (fun y => f y i) (a i)) (v : V3) :
    Avg (fun y => f y ⬝ᵥ v) (a ⬝ᵥ v) := Avg.sum (fun i => (h i).mul (v i))

/-- A vector field with Hölder first derivatives on the sky. -/
structure Field (Y : V3 → V3) : Prop where
  c1 : ∀ x, ContDiffAt ℝ 1 Y (pt x)
  val : ∀ i, Regular (fun x => Y (pt x) i)
  der : ∀ u i, Regular (fun x => fderiv ℝ Y (pt x) u i)
  tan : ∀ x, pt x ⬝ᵥ Y (pt x) = 0

lemma coord_der {Y : V3 → V3} {p : V3} (hd : DifferentiableAt ℝ Y p) (u : V3) (i : Fin 3) :
    fderiv ℝ (fun q => Y q i) p u = fderiv ℝ Y p u i := by
  have h := (coord i).hasFDerivAt.comp p hd.hasFDerivAt
  exact DFunLike.congr_fun h.fderiv u

/-- Right inverse on all trace-free Hölder tensor data. -/
theorem right_inverse {T : Sph → End3} (hT : IsTensor T) (ht : ∀ x, TF (pt x) (T x)) :
    ∃ Y : V3 → V3, Field Y ∧ ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
      confKilling Y (pt x) u v = 2 * (T x u ⬝ᵥ v) := by
  obtain ⟨Y, hY⟩ := realizes_transport hT
  have hc (x : Sph) : ContDiffAt ℝ 1 Y (pt x) :=
    contDiffAt_pi.mpr fun i => (hY i).c1 x
  have hd (x : Sph) (u : V3) (i : Fin 3) :=
    coord_der ((hc x).differentiableAt one_ne_zero) u i
  have hv (x : Sph) (u : V3) (hu : pt x ⬝ᵥ u = 0) (v : V3) :
      Avg (fun y => regular (pt x) (pt y) (T x) (T y) u (k x y) (dk x y u) ⬝ᵥ v)
        (fderiv ℝ Y (pt x) u ⬝ᵥ v) := by
    apply Avg.dot
    intro i
    rw [← hd]
    exact (hY i).davg x u hu
  refine ⟨Y, ⟨hc, fun i => (hY i).val, ?_, ?_⟩, ?_⟩
  · intro u i
    simp_rw [← hd]
    exact (hY i).der u
  · intro x
    rw [dotProduct_comm]
    have h : Avg (fun y => transport (pt x) (pt y) (W T x y) ⬝ᵥ pt x)
        (Y (pt x) ⬝ᵥ pt x) := Avg.dot (fun i => (hY i).avg x) _
    exact h.eq_const 0 (Eventually.of_forall fun y => transport_tangent (pt_dot_self x) _ _)
  · intro x u v hu hv'
    refine offdiag_to_confKilling (pt_dot_self x) (ht x) ?_ hu hv'
    intro p q hp hq hpq
    apply ((hv x p hp q).add (hv x q hq p)).eq_const
    filter_upwards [ae_ne_sky x] with y hy
    exact regular_cross (pt_dot_self x) (pt_dot_self y) (ht x) (ht y)
      hp hq hpq (invGap_mul hy) (k_eq hy) (dk_eq hp) (dk_eq hq)

end

end NullPenrose.Uniformization.CK
