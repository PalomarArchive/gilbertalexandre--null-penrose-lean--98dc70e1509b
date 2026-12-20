module

public import NullPenrose.Uniformization.BondiTiltedInverse

/-!
# First correction to the boosted graph Laplacian

The angular field Φb is the gradient of the boost factor. Its
derivative tangent to the sphere is pure trace. After taking the
divergence of the first correction, only the derivative of the
trace-free tensor survives.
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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma tangent_congr {F G : V3 → Y} (he : ∀ x : Sph, F (pt x) = G (pt x))
    {x : Sph} (hF : DifferentiableAt ℝ F (pt x)) (hG : DifferentiableAt ℝ G (pt x))
    {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    fderiv ℝ F (pt x) u = fderiv ℝ G (pt x) u := by
  have h : F ∘ radial = G ∘ radial := funext fun p => he (pole p)
  have hr := ((radial_smooth (shell_ne (shell_pt x))).differentiableAt one_ne_zero).hasFDerivAt
  rw [← radial_pt x] at hF hG
  have h₁ := hF.hasFDerivAt.comp (pt x) hr
  have h₂ := hG.hasFDerivAt.comp (pt x) hr
  rw [h] at h₁
  have heq := DFunLike.congr_fun (h₁.unique h₂) u
  rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, radial_pt,
    fderiv_radial_pt, project_eq ((dotProduct_comm _ _).trans hu)] at heq

variable (O : Observer)

def driving (x : V3) := sinh O.t • Boost.field O.v x

lemma driving_eq (x : V3) : driving O x = O.f x • O.b x :=
  (Boost.fac_drift O.v O.t x).symm

lemma driving_diff (x : V3) : DifferentiableAt ℝ (driving O) x :=
  ((Boost.field_C2 O.v).differentiable (by norm_num) x).const_smul (sinh O.t)

lemma driving_derivative (x u : V3) :
    fderiv ℝ (driving O) x u =
      sinh O.t • -((O.v ⬝ᵥ x) • u + (O.v ⬝ᵥ u) • x) := by
  change fderiv ℝ (sinh O.t • Boost.field O.v) x u = _
  rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, Boost.d_field]

def force (H : V3 → End3) (x : V3) := H x (driving O x)

variable {B A : ℝ × V3 → End3} {H : V3 → End3} {x : V3}

lemma force_derivative (h : DifferentiableAt ℝ H x) (u : V3) :
    fderiv ℝ (force O H) x u =
      H x (fderiv ℝ (driving O) x u) + fderiv ℝ H x u (driving O x) := by
  unfold force
  rw [fderiv_clm_apply h (driving_diff O x)]
  rfl

lemma tendsto_eval {I : Type*} {l : Filter I} {f : I → End3} {F : End3}
    (h : Tendsto f l (𝓝 F)) (u : V3) : Tendsto (fun i => f i u) l (𝓝 (F u)) :=
  ((ContinuousLinearMap.apply ℝ V3 u : End3 →L[ℝ] V3).continuous.continuousAt.tendsto).comp h

lemma tendsto_dot {I : Type*} {l : Filter I} {f g : I → V3} {u v : V3}
    (h : Tendsto f l (𝓝 u)) (k : Tendsto g l (𝓝 v)) :
    Tendsto (fun i => f i ⬝ᵥ g i) l (𝓝 (u ⬝ᵥ v)) := by
  have hc : Continuous (fun p : V3 × V3 => p.1 ⬝ᵥ p.2) := by
    unfold dotProduct
    fun_prop
  exact hc.continuousAt.tendsto.comp (h.prodMk_nhds k)

lemma FirstOrder.force_derivative_limit (h : FirstOrder B H x) (hx : x ⬝ᵥ x = 1)
    {u : V3} (hu : u ⬝ᵥ x = 0) : Tendsto
    (fun t => fderiv ℝ (force O (graph O B t)) x u) atTop
    (𝓝 (fderiv ℝ (force O H) x u)) := by
  rw [force_derivative O h.limit_regular]
  refine ((tendsto_eval (h.graph_limit O) _).add
    (tendsto_eval (h.graph_angular O hx hu) _)).congr' ?_
  filter_upwards [h.graph_regular O] with t ht
  exact (force_derivative O ht u).symm

def contracted (H : V3 → End3) (θ φ : ℝ) (u : V3) :=
  (fderiv ℝ H (nVec θ φ) (eθ θ φ) u ⬝ᵥ eθ θ φ) +
  (fderiv ℝ H (nVec θ φ) (eφ θ φ) u ⬝ᵥ eφ θ φ)

variable {θ φ : ℝ}

lemma div_force (h : DifferentiableAt ℝ H (nVec θ φ)) (ht : trace3 (H (nVec θ φ)) = 0)
    (hn : H (nVec θ φ) (nVec θ φ) = 0) : divS (force O H) θ φ =
      O.f (nVec θ φ) * contracted H θ φ (O.b (nVec θ φ)) := by
  rw [trace3_frame (frameS θ φ) hn] at ht
  simp only [divS, force_derivative O h, driving_derivative, driving_eq, map_smul, map_neg,
    map_add, hn, smul_zero, add_zero, add_dotProduct, smul_dotProduct, neg_dotProduct,
    smul_eq_mul, contracted]
  linear_combination -(sinh O.t * (O.v ⬝ᵥ nVec θ φ)) * ht

lemma div_force_correction (h : DifferentiableAt ℝ H (nVec θ φ))
    (ht : ∀ x : Sph, trace3 (H (pt x)) = 0) :
    divS (force O (correction ∘ H)) θ φ = divS (force O H) θ φ := by
  have he : ∀ x : Sph, force O (correction ∘ H) (pt x) = force O H (pt x) := by
    intro x
    rw [force, Function.comp_apply, correction_tracefree (ht x)]
    rfl
  have hd : DifferentiableAt ℝ (force O (correction ∘ H)) (nVec θ φ) :=
    (correction.differentiableAt.comp _ h).clm_apply (driving_diff O _)
  have hf : DifferentiableAt ℝ (force O H) (nVec θ φ) := h.clm_apply (driving_diff O _)
  have hx : nVec θ φ = pt (skyPt (θ,φ)) := rfl
  have hh (u : V3) (hu : u ⬝ᵥ nVec θ φ = 0) :
      fderiv ℝ (force O (correction ∘ H)) (nVec θ φ) u =
      fderiv ℝ (force O H) (nVec θ φ) u := by
    rw [hx] at hu hd hf ⊢
    exact tangent_congr he hd hf hu
  rw [divS, divS, hh _ (frameS θ φ).hux, hh _ (frameS θ φ).hvx]

lemma FirstOrder.div_force_limit (h : FirstOrder B H (nVec θ φ)) :
    Tendsto (fun t => divS (force O (graph O B t)) θ φ) atTop
      (𝓝 (divS (force O H) θ φ)) :=
  (tendsto_dot (h.force_derivative_limit O (nVec_dot_self θ φ) (frameS θ φ).hux)
    tendsto_const_nhds).add
    (tendsto_dot (h.force_derivative_limit O (nVec_dot_self θ φ) (frameS θ φ).hvx)
      tendsto_const_nhds)

theorem radialFlux_eq (A : ℝ × V3 → End3) {t : ℝ} (ht : 0 < t) :
    radialFlux O A t = -O.b + t⁻¹ • force O (graph O (correction ∘ amplitude A) t) := by
  ext1 x
  rw [radialFlux, reciprocal_apply, map_neg, sub_neg_eq_add, Pi.add_apply,
    Pi.neg_apply, Pi.smul_apply, force, graph, graph, Function.comp_apply, amplitude,
    map_smul, smul_apply, driving_eq, map_smul, smul_smul, smul_smul]
  simp only [mul_assoc]
  rw [show t⁻¹ * (level O t x * O.f x) = 1 by
    rw [level, div_mul_cancel₀ _ (O.fpos x).ne', inv_mul_cancel₀ ht.ne'], one_smul]

lemma div_linear {B C : V3 → V3} (hb : DifferentiableAt ℝ B (nVec θ φ))
    (hc : DifferentiableAt ℝ C (nVec θ φ)) (a : ℝ) :
    divS (-B + a • C) θ φ = -divS B θ φ + a * divS C θ φ := by
  simp only [divS, fderiv_add hb.neg (hc.const_smul a), fderiv_neg,
    fderiv_const_smul hc a, add_apply, neg_apply, smul_apply,
    add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

theorem div_radialFlux (h : FirstOrder (amplitude A) H (nVec θ φ))
    (ht : ∀ x : Sph, trace3 (H (pt x)) = 0)
    (hn : H (nVec θ φ) (nVec θ φ) = 0) :
    Tendsto (fun t => level O t (nVec θ φ) *
      (divS (radialFlux O A t) θ φ + divS O.b θ φ)) atTop
      (𝓝 (contracted H θ φ (O.b (nVec θ φ)))) := by
  have ht₀ : trace3 (H (nVec θ φ)) = 0 := ht (skyPt (θ,φ))
  have hd := h.map correction
  have hh := (hd.div_force_limit O).div_const (O.f (nVec θ φ))
  rw [div_force_correction O h.limit_regular ht, div_force O h.limit_regular ht₀ hn,
    mul_div_cancel_left₀ _ (O.fpos _).ne'] at hh
  refine hh.congr' ?_
  filter_upwards [hd.graph_regular O, eventually_gt_atTop 0] with t hr hp
  have hb : DifferentiableAt ℝ O.b (nVec θ φ) :=
    (Boost.drift_C2 _ _).differentiable (by norm_num) _
  have hc : DifferentiableAt ℝ (force O (graph O (correction ∘ amplitude A) t)) (nVec θ φ) :=
    hr.clm_apply (driving_diff O _)
  rw [radialFlux_eq O A hp, div_linear hb hc, level]
  field_simp
  ring

theorem radialFlux_tendsto (h : FirstOrder (amplitude A) H x) :
    Tendsto (fun t => radialFlux O A t x) atTop (𝓝 (-O.b x)) := by
  have h₁ := tendsto_eval ((h.map correction).graph_limit O) (driving O x)
  have h₂ := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul h₁
  rw [zero_smul] at h₂
  have h₃ := h₂.const_add (-O.b x)
  rw [add_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [radialFlux_eq O A ht]
  rfl

end Rest

end NullPenrose.Uniformization.Bondi
