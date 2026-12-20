module

public import NullPenrose.Uniformization.BondiRest
public import NullPenrose.Uniformization.SkyRadialJacobian

/-!
# Differentiation on the boosted luminosity levels

A new level at radius `t` is the graph `r = t / Φ`. Its angular
derivative combines the original angular derivative and `r ∂ᵣ`.
The differentiated limits on these graphs therefore follow from
the original expansion and one radial derivative.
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

variable (O : Observer)

def level (t : ℝ) (x : V3) := t / O.f x

lemma level_positive {t : ℝ} (ht : 0 < t) (x : V3) : 0 < level O t x :=
  div_pos ht (O.fpos _)

lemma level_tendsto (x : V3) : Tendsto (fun t => level O t x) atTop atTop :=
  tendsto_id.atTop_div_const (O.fpos _)

lemma level_smooth (t : ℝ) : ContDiff ℝ 2 (level O t) :=
  contDiff_const.div (Boost.fac_C2 _ _) (fun x => (O.fpos x).ne')

lemma drift_pair {x u : V3} (hu : u ⬝ᵥ x = 0) :
    O.f x * (O.b x ⬝ᵥ u) = sinh O.t * (O.v ⬝ᵥ u) := by
  rw [← smul_eq_mul, ← smul_dotProduct, Observer.f, Observer.b,
    Boost.fac_drift, smul_dotProduct, smul_eq_mul, Boost.field, tproj, sub_dotProduct,
    smul_dotProduct, dotProduct_comm x u, hu, smul_zero, sub_zero]

lemma level_derivative {x u : V3} (hx : x ⬝ᵥ x = 1) (hu : u ⬝ᵥ x = 0) (t : ℝ) :
    fderiv ℝ (level O t) x u = - (O.b x ⬝ᵥ u) * level O t x := by
  have h : DifferentiableAt ℝ O.f x := (Boost.fac_C2 _ _).differentiable (by norm_num) _
  have hL := (level_smooth O t).differentiable (by norm_num) x
  have hd := hL.hasFDerivAt.mul h.hasFDerivAt
  have he : level O t * O.f = fun _ => t := funext fun y =>
    div_mul_cancel₀ _ (O.fpos y).ne'
  rw [he] at hd
  have hi := DFunLike.congr_fun (hd.unique (hasFDerivAt_const _ _)) u
  have hb : fderiv ℝ O.f x u = O.f x * (O.b x ⬝ᵥ u) :=
    (Boost.d_fac O.unit O.t hx u).trans (drift_pair O hu).symm
  simp only [smul_apply, add_apply,
    zero_apply, hb, smul_eq_mul] at hi
  apply mul_left_cancel₀ (O.fpos x).ne'
  linarith

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {A : ℝ × V3 → Y} {H : V3 → Y} {x : V3}

/-- Pointwise first derivatives of the renormalized expansion. -/
structure FirstOrder (A : ℝ × V3 → Y) (H : V3 → Y) (x : V3) : Prop where
  regular : ∀ᶠ r in atTop, DifferentiableAt ℝ A (r,x)
  limit_regular : DifferentiableAt ℝ H x
  value : Tendsto (fun r => A (r,x)) atTop (𝓝 (H x))
  angular : ∀ u : V3, u ⬝ᵥ x = 0 →
    Tendsto (fun r => fderiv ℝ A (r,x) (0,u)) atTop (𝓝 (fderiv ℝ H x u))
  radial : Tendsto (fun r : ℝ => r • fderiv ℝ A (r,x) (1,0)) atTop (𝓝 0)

def graph (A : ℝ × V3 → Y) (t : ℝ) (x : V3) := A (level O t x, x)

lemma FirstOrder.graph_regular (h : FirstOrder A H x) :
    ∀ᶠ t in atTop, DifferentiableAt ℝ (graph O A t) x := by
  filter_upwards [(level_tendsto O x).eventually h.regular] with t ht
  exact ht.comp (f := fun y => (level O t y, y)) x (((level_smooth O t).differentiable (by norm_num) x).prodMk
    differentiableAt_id)

lemma FirstOrder.graph_limit (h : FirstOrder A H x) :
    Tendsto (fun t => graph O A t x) atTop (𝓝 (H x)) := h.value.comp (level_tendsto O x)

lemma graph_derivative {t : ℝ} (hA : DifferentiableAt ℝ A (level O t x, x))
    (hx : x ⬝ᵥ x = 1) {u : V3} (hu : u ⬝ᵥ x = 0) :
    fderiv ℝ (graph O A t) x u =
      -(O.b x ⬝ᵥ u) • (level O t x • fderiv ℝ A (level O t x, x) (1,0)) +
      fderiv ℝ A (level O t x, x) (0,u) := by
  have hD := ((level_smooth O t).differentiable (by norm_num) x).hasFDerivAt
  have hd := hA.hasFDerivAt.comp (f := fun y => (level O t y, y)) x (hD.prodMk (hasFDerivAt_id x))
  change fderiv ℝ (A ∘ fun y => (level O t y,y)) x u = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, level_derivative O hx hu, smul_smul, ← map_smul, ← map_add]
  simp

theorem FirstOrder.graph_angular (h : FirstOrder A H x) (hx : x ⬝ᵥ x = 1)
    {u : V3} (hu : u ⬝ᵥ x = 0) :
    Tendsto (fun t => fderiv ℝ (graph O A t) x u) atTop (𝓝 (fderiv ℝ H x u)) := by
  have h₀ := (h.radial.const_smul (-(O.b x ⬝ᵥ u))).add (h.angular u hu)
  rw [smul_zero, zero_add] at h₀
  refine (h₀.comp (level_tendsto O x)).congr' ?_
  filter_upwards [(level_tendsto O x).eventually h.regular] with t ht
  exact (graph_derivative O ht hx hu).symm

theorem FirstOrder.map {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (h : FirstOrder A H x) (L : Y →L[ℝ] Z) :
    FirstOrder (L ∘ A) (L ∘ H) x := by
  refine ⟨h.regular.mono fun _ hr => L.differentiableAt.comp _ hr,
    L.differentiableAt.comp _ h.limit_regular, L.continuous.continuousAt.tendsto.comp h.value,
    fun u hu => ?_, ?_⟩
  · rw [(L.hasFDerivAt.comp x h.limit_regular.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    refine (L.continuous.continuousAt.tendsto.comp (h.angular u hu)).congr' ?_
    filter_upwards [h.regular] with r hr
    rw [(L.hasFDerivAt.comp _ hr.hasFDerivAt).fderiv]
    rfl
  · have ht := L.continuous.continuousAt.tendsto.comp h.radial
    rw [map_zero] at ht
    refine ht.congr' ?_
    filter_upwards [h.regular] with r hr
    rw [(L.hasFDerivAt.comp _ hr.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, Function.comp_apply, map_smul]

def amplitude (A : ℝ × V3 → Y) (z : ℝ × V3) := z.1 • A z

lemma amplitude_derivative {r : ℝ} (h : DifferentiableAt ℝ A (r,x)) (s : ℝ) (u : V3) :
    fderiv ℝ (amplitude A) (r,x) (s,u) = r • fderiv ℝ A (r,x) (s,u) + s • A (r,x) := by
  have hd := hasFDerivAt_fst.smul h.hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv (s, u)

/-- The original differentiated orders for the perturbation of a
tensor with constant leading term imply the normalized expansion. -/
theorem amplitude_firstOrder
    (hA : ∀ᶠ r in atTop, DifferentiableAt ℝ A (r,x))
    (hH : DifferentiableAt ℝ H x)
    (h₀ : Tendsto (fun r : ℝ => r • A (r,x)) atTop (𝓝 (H x)))
    (hu : ∀ u : V3, u ⬝ᵥ x = 0 →
      Tendsto (fun r : ℝ => r • fderiv ℝ A (r,x) (0,u)) atTop (𝓝 (fderiv ℝ H x u)))
    (hr : Tendsto (fun r : ℝ => r^2 • fderiv ℝ A (r,x) (1,0)) atTop (𝓝 (-H x))) :
    FirstOrder (amplitude A) H x := by
  refine ⟨hA.mono fun _ h => differentiableAt_fst.smul h, hH, h₀, fun u hut => ?_, ?_⟩
  · refine (hu u hut).congr' ?_
    filter_upwards [hA] with r ht
    rw [amplitude_derivative ht, zero_smul, add_zero]
  · have h := hr.add h₀
    rw [neg_add_cancel] at h
    refine h.congr' ?_
    filter_upwards [hA] with r ht
    rw [amplitude_derivative ht, one_smul, smul_add, smul_smul, sq]

end Rest

end NullPenrose.Uniformization.Bondi
