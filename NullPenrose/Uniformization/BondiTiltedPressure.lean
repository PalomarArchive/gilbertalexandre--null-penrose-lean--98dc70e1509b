module

public import NullPenrose.Uniformization.BondiTiltedFlux

/-!
# Boost law for the pointwise mass aspect

Evaluate the graph expansion on the same luminosity end in an
arbitrary Lorentz sky. The derivative part of the metric cancels
the leading normal connection. The remaining pressure transforms
with the third power of the boost factor.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

def tangentialTrace (x : V3) (F : End3) := trace3 (F.comp (project x))

lemma tangentialTrace_frame (θ φ : ℝ) (F : End3) :
    tangentialTrace (nVec θ φ) F = (F (eθ θ φ) ⬝ᵥ eθ θ φ) +
      (F (eφ θ φ) ⬝ᵥ eφ θ φ) := by
  have hn : project (nVec θ φ) (nVec θ φ) = 0 := project_self (skyPt (θ,φ))
  rw [tangentialTrace, trace3_frame (frameS θ φ) (by rw [ContinuousLinearMap.comp_apply,
    hn, map_zero]), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    project_eq (nVec_dot_eθ _ _), project_eq (nVec_dot_eφ _ _)]

def divergence (F : V3 → V3) (x : V3) := tangentialTrace x (fderiv ℝ F x)

lemma divergence_frame (F : V3 → V3) (θ φ : ℝ) :
    divergence F (nVec θ φ) = divS F θ φ := tangentialTrace_frame _ _ _

def tensorDiv (H : V3 → End3) (x u : V3) :=
  tangentialTrace x ((fderiv ℝ H x).flip u)

lemma tensorDiv_frame (H : V3 → End3) (θ φ : ℝ) (u : V3) :
    tensorDiv H (nVec θ φ) u = contracted H θ φ u := tangentialTrace_frame _ _ _

/-- Only the orders needed to compute the new mass aspect. The
bounds for the optical fields yielding the estimate on κ can be
checked independently of angular differentiation. -/
structure Expansion where
  A : ℝ × V3 → End3
  H : V3 → End3
  w : ℝ × V3 → V3
  W : V3 → V3
  κ : ℝ × V3 → ℝ
  p : ℝ × V3 → ℝ
  m : Sph → ℝ
  tensor : ∀ x : Sph, FirstOrder (amplitude A) H (pt x)
  tangent : ∀ x : Sph, H (pt x) (pt x) = 0
  tf : ∀ x : Sph, trace3 (H (pt x)) = 0
  connection : ∀ x : Sph, Tendsto (fun r : ℝ => r • w (r,pt x)) atTop (𝓝 (W (pt x)))
  mixed : ∀ x : Sph, ∀ u : V3, u ⬝ᵥ pt x = 0 →
    2 * (W (pt x) ⬝ᵥ u) = tensorDiv H (pt x) u
  lapse : ∀ x : Sph, Tendsto (fun r : ℝ => r^2 * κ (r,pt x)) atTop (𝓝 0)
  pressure : ∀ x : Sph, Tendsto (fun r : ℝ => r^2 * p (r,pt x) + r) atTop (𝓝 (2 * m x))
  integrable : Integrable m skyMeasure

namespace Expansion
variable (S : Expansion) (O : Observer) (x : Sph)

lemma div_b : divergence O.b (pt x) = 1 / O.f (pt x)^2 - 1 := by
  obtain ⟨θ, φ, h⟩ := exists_nVec_eq (pt_dot_self x)
  rw [← h, divergence_frame]
  exact div_gradient O θ φ

lemma laplace : Tendsto (fun t => level O t (pt x) *
    (divergence (radialFlux O S.A t) (pt x) + divergence O.b (pt x))) atTop
    (𝓝 (2 * (S.W (pt x) ⬝ᵥ O.b (pt x)))) := by
  rw [S.mixed x _ (O.btan (pt_dot_self x))]
  obtain ⟨θ, φ, h⟩ := exists_nVec_eq (pt_dot_self x)
  have hh := S.tensor x
  have hn := S.tangent x
  rw [← h] at hh hn ⊢
  simp only [divergence_frame, tensorDiv_frame]
  exact div_radialFlux O hh S.tf hn

def graphP (t : ℝ) :=
  let y := pt x
  let v := level O t y
  let F := radialFlux O S.A t y
  S.p (v,y) + divergence (radialFlux O S.A t) y / v +
    2 * (S.w (v,y) ⬝ᵥ F) / v + S.κ (v,y) * ((-O.b y) ⬝ᵥ F)

lemma graphP_limit : Tendsto (fun t => level O t (pt x)^2 * S.graphP O x t +
    level O t (pt x) * (1 + divergence O.b (pt x))) atTop (𝓝 (2 * S.m x)) := by
  have h := level_tendsto O (pt x)
  have hF := radialFlux_tendsto O (S.tensor x)
  have hw := (tendsto_dot ((S.connection x).comp h) hF).const_mul 2
  have hκ := ((S.lapse x).comp h).mul (tendsto_dot
    (tendsto_const_nhds (x := -O.b (pt x))) hF)
  have h₁ := ((((S.pressure x).comp h).add (S.laplace O x)).add hw).add hκ
  rw [dotProduct_neg, mul_neg, add_neg_cancel_right, zero_mul, add_zero] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, graphP, smul_dotProduct, smul_eq_mul]
  field_simp [(level_positive O ht (pt x)).ne']
  ring

/-- The normal rescaling multiplies the graph expansion by Φ. -/
def boostedP (t : ℝ) :=
  factor O ((sky O).symm x) * S.graphP O ((sky O).symm x) t

theorem boosted_limit : Tendsto (fun t : ℝ => (t^2 * S.boostedP O x t + t) / 2)
    atTop (𝓝 (transformed O S.m x)) := by
  obtain ⟨y,rfl⟩ := (sky O).surjective x
  have h := (S.graphP_limit O y).const_mul (factor O y ^ 3 / 2)
  rw [show factor O y ^ 3 / 2 * (2 * S.m y) = transformed O S.m (sky O y) by
    rw [transformed_apply]; ring] at h
  refine h.congr fun t => ?_
  rw [boostedP, Homeomorph.symm_apply_apply, div_b, level, factor]
  field_simp [(O.fpos _).ne']
  ring

def boostedMass := limUnder atTop (fun t : ℝ => (t^2 * S.boostedP O x t + t) / 2)

theorem boosted_eq : S.boostedMass O = transformed O S.m :=
  funext fun y => (S.boosted_limit O y).limUnder_eq

theorem momentum_covariant :
    Integrable (S.boostedMass O) skyMeasure ∧
      momentum (S.boostedMass O) = action O (momentum S.m) := by
  rw [boosted_eq]
  exact covariance O S.integrable (transformed_apply O _)

theorem mass_equality_iff (ht : ‖(momentum S.m).2‖ < (momentum S.m).1)
    {a : ℝ} (ha : 0 < a) :
    (momentum S.m).1 = Real.sqrt (‖(momentum S.m).2‖^2 + (a/2)^2) ↔
      ∃ O : Observer, momentum (S.boostedMass O) = (a/2, 0) := by
  rw [equality_iff_rest S.integrable ht ha]
  apply exists_congr
  intro P
  rw [boosted_eq, and_iff_right (covariance P S.integrable (transformed_apply P _)).1]

end Expansion

end Rest

end NullPenrose.Uniformization.Bondi
