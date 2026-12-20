module

public import NullPenrose.Uniformization.GlobalPrimitive
public import NullPenrose.Uniformization.GlobalDifferential

/-!
# A potential for a closed one-form on the two-sphere

Integrate in the two stereographic charts, fix the additive constant on
their connected overlap and extend the potential radially with a smooth
cutoff. The derivative on every tangent plane is the prescribed form.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace
open CK.Chart (point point_unit)

namespace SpherePrimitive

lemma agree {X : V3 → V3} {f g : ℂ → ℝ}
    (hf : ∀ z, HasFDerivAt f (chartForm X point z) z)
    (hg : ∀ z, HasFDerivAt g (chartForm X other z) z) :
    ∃ a : ℝ, ∀ z : ℂ, fill (g 0 + a) f (other z) = g z + a := by
  have hd (z : ℂ) (hz : z ≠ 0) :
      HasFDerivAt (g ∘ Inv.inv) (chartForm X point z) z := by
    rw [← overlap X hz]
    exact (hg _).comp z (differentiableAt_id.inv hz).hasFDerivAt
  have ho : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hp : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
  obtain ⟨a,ha⟩ := ho.exists_eq_add_of_fderiv_eq hp
    (show DifferentiableOn ℝ f {0}ᶜ from fun z _ => (hf z).differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ (g ∘ Inv.inv) {0}ᶜ from fun z hz =>
      (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf z).fderiv.trans (hd z hz).fderiv.symm)
  refine ⟨a,fun z => ?_⟩
  by_cases hz : z = 0
  · rw [hz, other_zero, fill_north]
  have hi : other z = point z⁻¹ := by simpa using other_inv (inv_ne_zero hz)
  rw [hi, fill_point]
  simpa using ha (show z⁻¹ ∈ ({0}ᶜ : Set ℂ) from inv_ne_zero hz)

lemma radial {k : ℕ} {f g : ℂ → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (he : ∀ z, fill (g 0) f (other z) = g z) (x : V3) (hx : x ⬝ᵥ x ≠ 0) :
    ContDiffAt ℝ k (fun y => fill (g 0) f (pt (radialSph y))) x := by
  have hd : ContDiffAt ℝ k nrm x := contDiffAt_nrm hx
  have hn : ∀ᶠ y in 𝓝 x, y ⬝ᵥ y ≠ 0 :=
    (contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_ne hx
  by_cases ha : nrm x = pt north
  · have hs : ContDiffAt ℝ k northLabel (nrm x) := by
      rw [ha]
      exact northLabel_smooth.of_le (by simp)
    have hc : ∀ᶠ y in 𝓝 x, away (flip (nrm y)) :=
      (flip_smooth.continuous.continuousAt.comp hd.continuousAt).eventually
        (away_open.mem_nhds (by rw [comp_apply,ha]; exact north_away))
    refine (hg.contDiffAt.comp x (hs.comp x hd)).congr_of_eventuallyEq ?_
    filter_upwards [hn,hc] with y hy hy'
    rw [pt_radialSph hy]
    change fill _ _ (nrm y) = g (northLabel (nrm y))
    rw [← he (northLabel (nrm y)), other_northLabel (nrm_dot_self hy) hy']
  have ha' := (away_iff (nrm_dot_self hx)).mpr ha
  have hs := (label_smooth ha').of_le (show (k:WithTop ℕ∞) ≤ ∞ by simp)
  refine (hf.contDiffAt.comp x (hs.comp x hd)).congr_of_eventuallyEq ?_
  filter_upwards [hn,hd.continuousAt.eventually (away_open.mem_nhds ha')] with y hy hy'
  rw [pt_radialSph hy, fill_away (nrm_dot_self hy) hy']
  rfl

lemma smooth {k : ℕ} {f g : ℂ → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (he : ∀ z, fill (g 0) f (other z) = g z) : ContDiff ℝ k (fill (g 0) f) := by
  unfold fill
  apply ambient_smooth
  intro x hx
  have hs := radial hf hg he x hx
  simp only [fill,ambient_pt] at hs
  exact hs

lemma chart_diff {X : V3 → V3} {q : ℂ → V3} {ψ : V3 → ℝ}
    (hq : ContDiff ℝ ∞ q) (hp : Differentiable ℝ ψ)
    (he : ∀ z, HasFDerivAt (ψ ∘ q) (chartForm X q z) z) (z u : ℂ) :
    fderiv ℝ ψ (q z) (fderiv ℝ q z u) = X (q z) ⬝ᵥ fderiv ℝ q z u := by
  have hd := (he z).fderiv
  rw [fderiv_comp _ (hp _) (hq.differentiable (by simp) _)] at hd
  exact DFunLike.congr_fun hd u

end SpherePrimitive

open SpherePrimitive

theorem potential_sphere {X : V3 → V3} {k : ℕ}
    (hk : 1 ≤ k) (hX : ContDiff ℝ k X) (hc : ClosedForm X) :
    ∃ ψ : V3 → ℝ, ContDiff ℝ (k+1 : ℕ) ψ ∧
      ∀ x : V3, x ⬝ᵥ x = 1 → ∀ v : V3, x ⬝ᵥ v = 0 → fderiv ℝ ψ x v = X x ⬝ᵥ v := by
  have h₁ : ContDiff ℝ 1 X := hX.of_le (by exact_mod_cast hk)
  obtain ⟨f,hf,he⟩ := integrate hk (chartForm_smooth hX point_smooth)
    (closed_chart h₁ hc point_smooth point_unit)
  obtain ⟨g,hg,he'⟩ := integrate hk (chartForm_smooth hX other_smooth)
    (closed_chart h₁ hc other_smooth other_unit)
  obtain ⟨a,ha⟩ := agree he he'
  let ψ := fill (g 0 + a) f
  have hψ : ContDiff ℝ (k+1 : ℕ) ψ := smooth hf (hg.add (contDiff_const (c := a))) ha
  have hd := hψ.differentiable (by simp)
  refine ⟨ψ,hψ,fun x hx v hv => ?_⟩
  by_cases hn : x = pt north
  · subst x
    obtain ⟨u,rfl⟩ := dother_onto ((dotProduct_comm _ _).trans hv)
    rw [← other_zero]
    apply chart_diff other_smooth hd
    rw [show ψ ∘ other = (fun z => g z + a) from funext ha]
    exact fun z => (he' z).add_const a
  obtain ⟨z,rfl⟩ : ∃ z, point z = x := ⟨label x,point_label hx ((away_iff hx).mpr hn)⟩
  obtain ⟨u,rfl⟩ := dpoint_onto z ((dotProduct_comm _ _).trans hv)
  apply chart_diff point_smooth hd
  rw [show ψ ∘ point = f from funext (fill_point _ _)]
  exact he

end

end NullPenrose.Uniformization.Global
