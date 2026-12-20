module

public import NullPenrose.Uniformization.BondiScaledSky

/-!
# First asymptotic coefficients with differentiated errors

An expansion of order `n` has leading coefficient `A` when
`rⁿ F - A` and its scaled derivatives are bounded by a multiple of
`1/r`. Multiplication, angular differentiation and radial
differentiation preserve this class.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

structure Leading (n k : ℕ) (F : Base3 → ℝ) (A : V3 → ℝ) : Prop where
  smooth : ContDiff ℝ k F
  regular : ContDiff ℝ k A
  error : ScaledOrder 1 k (fun z => z.1^n * F z - A z.2)

namespace Leading

variable {m n k : ℕ} {F G : Base3 → ℝ} {A B : V3 → ℝ}

lemma scaled (h : Leading n k F A) : ScaledOrder 0 k (fun z => z.1^n * F z) := by
  have hh := (h.error.weaken (Nat.zero_le _)).add (ScaledOrder.fixed h.regular)
  simpa only [sub_add_cancel] using hh

lemma order (h : Leading 1 k F A) : ScaledOrder 1 k F := by
  have hh := h.scaled
  simp only [pow_one] at hh
  exact ScaledOrder.divide_radius hh h.smooth

lemma limit (h : Leading n k F A) (x : V3) :
    Tendsto (fun r : ℝ => r^n * F (r,x)) atTop (𝓝 (A x)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [norm_zero] using! (h.error.value.along x).tends.norm)

lemma lower (h : Leading n (k+1) F A) : Leading n k F A :=
  ⟨h.smooth.of_le (by exact_mod_cast Nat.le_succ k),
    h.regular.of_le (by exact_mod_cast Nat.le_succ k), h.error.lower⟩

lemma fixed (h : ContDiff ℝ k A) : Leading 0 k (fun z => A z.2) A := by
  refine ⟨h.comp contDiff_snd,h,?_⟩
  simp only [pow_zero,one_mul,sub_self]
  exact ScaledOrder.zero

lemma const (a : ℝ) : Leading 0 k (fun _ => a) (fun _ => a) :=
  fixed (A := fun _ => a) contDiff_const

lemma small (h : ScaledOrder 1 k F) : Leading 0 k F (fun _ => 0) := by
  refine ⟨h.order.smooth,contDiff_const,?_⟩
  simpa only [pow_zero,one_mul,sub_zero]

lemma drop (h : Leading 1 k F A) : Leading 0 k F (fun _ => 0) := small h.order

lemma add (h : Leading n k F A) (g : Leading n k G B) :
    Leading n k (fun z => F z + G z) (fun x => A x + B x) := by
  refine ⟨h.smooth.add g.smooth,h.regular.add g.regular,?_⟩
  convert h.error.add g.error using 1
  funext z
  ring

lemma sub (h : Leading n k F A) (g : Leading n k G B) :
    Leading n k (fun z => F z - G z) (fun x => A x - B x) := by
  refine ⟨h.smooth.sub g.smooth,h.regular.sub g.regular,?_⟩
  convert h.error.sub g.error using 1
  funext z
  ring

lemma mul (h : Leading n k F A) (g : Leading m k G B) :
    Leading (n+m) k (fun z => F z * G z) (fun x => A x * B x) := by
  refine ⟨h.smooth.mul g.smooth,h.regular.mul g.regular,?_⟩
  convert (h.error.mul g.scaled).add ((ScaledOrder.fixed h.regular).mul g.error) using 1
  funext z
  rw [pow_add]
  ring

lemma div (h : Leading n k F A) (a : ℝ) :
    Leading n k (fun z => F z / a) (fun x => A x / a) := by
  simp only [div_eq_mul_inv]
  exact h.mul (const _)

lemma sum {ι : Type*} {f : ι → Base3 → ℝ} {a : ι → V3 → ℝ}
    (s : Finset ι) (h : ∀ i, Leading n k (f i) (a i)) :
    Leading n k (fun z => ∑ i ∈ s, f i z) (fun x => ∑ i ∈ s, a i x) := by
  refine ⟨ContDiff.sum fun i _ => (h i).smooth,ContDiff.sum fun i _ => (h i).regular,?_⟩
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact ScaledOrder.sum s fun i => (h i).error

lemma angular (h : Leading n (k+1) F A) {V : V3 → V3} (hv : ContDiff ℝ k V) :
    Leading n k (fun z => fderiv ℝ F z (0,V z.2)) (fun x => fderiv ℝ A x (V x)) := by
  have hf := h.smooth.differentiable (by simp)
  have ha := h.regular.differentiable (by simp)
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply
    (contDiff_const.prodMk (hv.comp contDiff_snd)),
    (h.regular.fderiv_right (by simp)).clm_apply hv,?_⟩
  have hh := h.error.ambient.clm (ScaledOrder.fixed
    (contDiff_const (c := (0:ℝ)) |>.prodMk hv))
  convert hh using 1
  funext z
  have hd := (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow n).mul
    (hf z).hasFDerivAt).sub ((ha z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ)))
  erw [hd.fderiv]
  simp

lemma slice {x v : V3} {r : ℝ} (hf : Differentiable ℝ F) :
    fderiv ℝ (fun y => F (r,y)) x v = fderiv ℝ F (r,x) (0,v) := by
  have hd := ((hf (r,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const r x (𝕜 := ℝ)).prodMk (hasFDerivAt_id x))).fderiv
  exact congrArg (fun L : V3 →L[ℝ] ℝ => L v) hd

lemma tangent (h : Leading n (k+1) F A) (i : Idx) :
    Leading n k (fun z => Sobolev.tangentD i (fun y => F (z.1,y)) z.2)
      (Sobolev.tangentD i A) := by
  have hu : ContDiff ℝ k (fun x => project x (basis i)) := by
    simp only [project_apply,dotProduct_comm _ (basis i)]
    exact contDiff_const.sub ((dotLV (basis i)).contDiff.smul contDiff_id)
  simp only [Sobolev.tangentD,slice (h.smooth.differentiable (by simp))]
  exact h.angular hu

lemma derivative (h : Leading 1 (k+1) F A) :
    Leading 2 k (fun z => fderiv ℝ F z (1,0)) (fun x => -A x) := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,h.lower.regular.neg,?_⟩
  have hh := h.error.dilation.sub h.error.lower
  simp only [pow_one] at hh
  convert hh using 1
  funext z
  have hf := h.smooth.differentiable (by simp)
  have ha := h.regular.differentiable (by simp)
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).mul
    (hf z).hasFDerivAt).sub ((ha z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ)))
  erw [radial,hd.fderiv]
  simp
  ring

end Leading

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
