module

public import NullPenrose.Uniformization.BondiFiniteOrder
public import NullPenrose.Uniformization.BondiLocalFocus

/-!
# Differentiated change of radial parameter

The derivative in the new angular coordinates inserts one old radial
derivative multiplied by the old radius, in addition to an ordinary
angular derivative. Keeping both terms proves preservation of every
fixed finite order needed for the lapse integrals.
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

namespace Affine

open Asymptotics
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n k : ℕ} {F : Base3 → Y}

def radial (F : Base3 → Y) (z : Base3) := z.1 • fderiv ℝ F z (1,0)

def ScaledOrder (n : ℕ) : (k : ℕ) → {Y : Type*} → [NormedAddCommGroup Y] →
    [NormedSpace ℝ Y] → (Base3 → Y) → Prop
  | 0, _, _, _, f => Continuous f ∧ Uniform n f
  | k+1, _, _, _, f => Differentiable ℝ f ∧ Uniform n f ∧
      ScaledOrder n k (fderiv ℝ f) ∧ ScaledOrder n k (radial f)

namespace ScaledOrder

lemma value (h : ScaledOrder n k F) : Uniform n F := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.2.1

lemma diff (h : ScaledOrder n (k+1) F) : Differentiable ℝ F := h.1

lemma ambient (h : ScaledOrder n (k+1) F) : ScaledOrder n k (fderiv ℝ F) := h.2.2.1

lemma dilation (h : ScaledOrder n (k+1) F) : ScaledOrder n k (radial F) := h.2.2.2

variable (O : Observer)

lemma tends (x : V3) : Tendsto (change O) (skyEnd x) (skyEnd x) := by
  have h := (O.f_C2.continuous.tendsto _).comp (sky_limit x)
  have hr := (radius_limit x).atTop_mul_pos (inv_pos.mpr (O.fpos x)) (h.inv₀ (O.fpos x).ne')
  unfold change
  simp only [level,div_eq_mul_inv]
  exact hr.prodMk (sky_limit x)

lemma uniform (h : ScaledOrder n k F) : Uniform n (F ∘ change O) := by
  rw [uniform_iff]
  intro x
  have hq := (((O.f_C2.continuous.tendsto _).comp (sky_limit x)).pow n).isBigO_one ℝ
  have hh := (uniform_iff.mp h.value x).comp_tendsto (tends O x)
  have hp := hq.mul hh
  simp only [one_mul] at hp
  refine hp.congr (fun z => ?_) (fun _ => rfl)
  simp only [Function.comp_apply,change,level,div_pow]
  field_simp [(O.fpos _).ne']

def diag (x : V3) : Base3 →L[ℝ] Base3 :=
  ((O.f x)⁻¹ • ContinuousLinearMap.fst ℝ ℝ V3).prod (ContinuousLinearMap.snd ℝ ℝ V3)

def slope (x : V3) : Base3 →L[ℝ] ℝ :=
  (O.f x)⁻¹ • (fderiv ℝ O.f x).comp (ContinuousLinearMap.snd ℝ ℝ V3)

lemma factor_smooth (k : ℕ) : ContDiff ℝ k O.f := by simpa using boost_smooth (k := k) O

lemma diag_smooth (k : ℕ) : ContDiff ℝ k (diag O) := by
  refine contDiff_clm_apply_iff.mpr fun u => ?_
  exact (((factor_smooth O k).inv (fun y => (O.fpos y).ne')).smul contDiff_const).prodMk
    contDiff_const

lemma slope_smooth (k : ℕ) : ContDiff ℝ k (slope O) :=
  ((factor_smooth O k).inv (fun y => (O.fpos y).ne')).smul
    (((factor_smooth O (k+1)).fderiv_right (by simp)).clm_comp contDiff_const)

lemma derivative_change (z u : Base3) :
    fderiv ℝ (change O) z u = diag O z.2 u -
      (slope O z.2 u) • (change O z).1 • ((1:ℝ),(0:V3)) := by
  have hf := ((O.f_C2.differentiable (by norm_num) z.2).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ)))
  have hi := (hasFDerivAt_inv (O.fpos z.2).ne').comp z hf
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).mul hi).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ))
  have hd' := hd.fderiv
  unfold change
  simp only [level,div_eq_mul_inv,Function.comp_def,Pi.mul_def] at hd' ⊢
  rw [hd']
  apply Prod.ext <;> simp [diag,slope,smul_eq_mul]
  field_simp [(O.fpos _).ne']
  ring

lemma chain_rule (h : Differentiable ℝ F) :
    fderiv ℝ (F ∘ change O) = fun z =>
      (fderiv ℝ F (change O z)).comp (diag O z.2) -
        (slope O z.2).smulRight (radial F (change O z)) := by
  funext z
  rw [fderiv_comp _ (h _) ((change_smooth O).differentiable (by norm_num) _)]
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply,derivative_change,map_sub,map_smul,
    sub_apply,ContinuousLinearMap.smulRight_apply,radial]

theorem transformed (h : ScaledOrder n k F) : Order n k (F ∘ change O) := by
  induction k generalizing Y with
  | zero => exact ⟨h.1.comp (change_smooth O).continuous,h.uniform O⟩
  | succ k ih =>
    refine ⟨h.diff.comp ((change_smooth O).differentiable (by norm_num)),h.uniform O,?_⟩
    rw [chain_rule O h.diff]
    have ha := (ih h.ambient).bilinear (Order.fixed (diag_smooth O k))
      (ContinuousLinearMap.compL ℝ Base3 Base3 Y)
    have hb := (Order.fixed (slope_smooth O k)).bilinear (ih h.dilation)
      (ContinuousLinearMap.smulRightL ℝ Base3 Y)
    rw [Nat.zero_add] at hb
    exact ha.sub hb

theorem divided (h : ScaledOrder n k F) :
    Order n k (fun z => (O.f z.2)⁻¹ • F (change O z)) := by
  have hf := Order.fixed ((factor_smooth O k).inv (fun y => (O.fpos y).ne'))
  exact (hf.smul (h.transformed O)).weaken (by omega)

end ScaledOrder

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
