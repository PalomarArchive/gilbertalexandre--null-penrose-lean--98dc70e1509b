module

public import NullPenrose.Uniformization.GlobalStereographic

/-!
# Potentials of spherical closed forms

Pull the field to the two planar charts, take primitives on the
convex plane, and compare them on the connected overlap. Thus the
finite-chart primitive has a well-defined limit at the omitted point.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Bornology
open CK.Chart (point point_unit)

/-- Euclidean pairing as a bilinear continuous linear map. -/
def lower : V3 →L[ℝ] V3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := dotLV
    map_add' u v := by apply ContinuousLinearMap.ext; exact fun w => add_dotProduct u v w
    map_smul' c u := by apply ContinuousLinearMap.ext; exact fun w => smul_dotProduct c u w }

lemma lower_apply (u v : V3) : lower u v = u ⬝ᵥ v := rfl

/-- Pullback of a one-form by an ambient parametrization. -/
def chartForm (X : V3 → V3) (q : ℂ → V3) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (lower (X (q z))).comp (fderiv ℝ q z)

lemma chartForm_apply (X : V3 → V3) (q : ℂ → V3) (z u : ℂ) :
    chartForm X q z u = X (q z) ⬝ᵥ fderiv ℝ q z u := rfl

lemma chartForm_smooth {X : V3 → V3} {q : ℂ → V3} {k : ℕ}
    (hX : ContDiff ℝ k X) (hq : ContDiff ℝ ∞ q) : ContDiff ℝ k (chartForm X q) :=
  (lower.contDiff.comp (hX.comp (hq.of_le (by simp)))).clm_comp
    (hq.fderiv_right (by simp))


lemma pull_derivative {X : V3 → V3} {q : ℂ → V3}
    (hX : ContDiff ℝ 1 X) (hq : ContDiff ℝ ∞ q) (z u v : ℂ) :
    fderiv ℝ (chartForm X q) z u v =
      fderiv ℝ X (q z) (fderiv ℝ q z u) ⬝ᵥ fderiv ℝ q z v +
        X (q z) ⬝ᵥ fderiv ℝ (fderiv ℝ q) z u v := by
  have hd := (hX.differentiable one_ne_zero (q z)).hasFDerivAt.comp z
    (hq.differentiable (by simp) z).hasFDerivAt
  have he := (lower.hasFDerivAt.comp z hd).clm_comp
    ((hq.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z).hasFDerivAt
  unfold chartForm
  erw [he.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply,lower_apply,comp_apply]
  ring

lemma unit_derivative {q : ℂ → V3} (hq : ContDiff ℝ ∞ q)
    (hu : ∀ z, q z ⬝ᵥ q z = 1) (z u : ℂ) : fderiv ℝ q z u ⬝ᵥ q z = 0 := by
  have hd := (hq.differentiable (by simp) z).hasFDerivAt
  have he := (lower.hasFDerivAt.comp z hd).clm_apply hd
  have hx : (fun y => (lower ∘ q) y (q y)) = fun _ => (1:ℝ) := funext hu
  rw [hx] at he
  have hh := congrArg (fun L : ℂ →L[ℝ] ℝ => L u) (he.unique (hasFDerivAt_const _ _))
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    comp_apply,lower_apply,
    dotProduct_comm (q z),zero_apply] at hh
  linarith

theorem integrate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {W : ℂ → ℂ →L[ℝ] F} {k : ℕ} (hk : 1 ≤ k) (hw : ContDiff ℝ k W)
    (he : ∀ z u v : ℂ, fderiv ℝ W z u v = fderiv ℝ W z v u) :
    ∃ f : ℂ → F, ContDiff ℝ (k+1 : ℕ) f ∧ ∀ z, HasFDerivAt f (W z) z := by
  have hd : Differentiable ℝ W := hw.differentiable (by exact_mod_cast (Nat.ne_of_gt hk))
  obtain ⟨f,hf⟩ := (convex_univ (𝕜 := ℝ)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ hd.differentiableOn (fun z _ => he z)
  have h₀ := fun z => hf z (mem_univ z)
  exact ⟨f,by rw [Nat.cast_succ]; exact contDiff_succ_iff_hasFDerivAt.mpr ⟨W,hw,h₀⟩,h₀⟩

lemma closed_chart {X : V3 → V3} {q : ℂ → V3}
    (hX : ContDiff ℝ 1 X) (hc : ClosedForm X)
    (hq : ContDiff ℝ ∞ q) (hu : ∀ z, q z ⬝ᵥ q z = 1) (z u v : ℂ) :
    fderiv ℝ (chartForm X q) z u v = fderiv ℝ (chartForm X q) z v u := by
  rw [pull_derivative hX hq,pull_derivative hX hq,
    hc _ (hu z) _ _ (unit_derivative hq hu z u) (unit_derivative hq hu z v),
    hq.contDiffAt.isSymmSndFDerivAt (by simp) u v]

lemma overlap (X : V3 → V3) {z : ℂ} (hz : z ≠ 0) :
    (chartForm X other z⁻¹).comp (fderiv ℝ Inv.inv z) = chartForm X point z := by
  have he : other ∘ Inv.inv =ᶠ[𝓝 z] point :=
    (eventually_ne_nhds hz).mono fun _ hw => other_inv hw
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hi : DifferentiableAt ℝ Inv.inv z := differentiableAt_id.inv hz
  rw [fderiv_comp _ (other_smooth.differentiable (by simp) _) hi] at hd
  rw [chartForm,chartForm,other_inv hz,ContinuousLinearMap.comp_assoc,hd]

theorem primitive {X : V3 → V3} {k : ℕ}
    (hk : 1 ≤ k) (hX : ContDiff ℝ k X) (hc : ClosedForm X) :
    ∃ f : ℂ → ℝ, ContDiff ℝ (k+1 : ℕ) f ∧
      (∀ z, HasFDerivAt f (chartForm X point z) z) ∧
      ∃ c, Tendsto f (cobounded ℂ) (𝓝 c) := by
  have h₁ : ContDiff ℝ 1 X := hX.of_le (by exact_mod_cast hk)
  obtain ⟨f,hf,he⟩ := integrate hk (chartForm_smooth hX point_smooth)
    (closed_chart h₁ hc point_smooth point_unit)
  obtain ⟨g,hg,he'⟩ := integrate hk (chartForm_smooth hX other_smooth)
    (closed_chart h₁ hc other_smooth other_unit)
  have hd (z : ℂ) (hz : z ≠ 0) :
      HasFDerivAt (g ∘ Inv.inv) (chartForm X point z) z := by
    rw [← overlap X hz]
    exact (he' _).comp z (differentiableAt_id.inv hz).hasFDerivAt
  have ho : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hp : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  obtain ⟨a,ha⟩ := ho.exists_eq_add_of_fderiv_eq hp
    (show DifferentiableOn ℝ f {0}ᶜ from fun z _ => (he z).differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ (g ∘ Inv.inv) {0}ᶜ from fun z hz =>
      (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (he z).fderiv.trans (hd z hz).fderiv.symm)
  refine ⟨f,hf,he,g 0+a,?_⟩
  refine (((hg.continuous.tendsto _).comp tendsto_inv₀_cobounded).add_const a).congr' ?_
  exact not_zero.mono fun z hz => (ha hz).symm

end

end NullPenrose.Uniformization.Global
