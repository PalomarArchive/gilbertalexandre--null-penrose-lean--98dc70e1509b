module

public import NullPenrose.Uniformization.BondiAboveContinuation

/-!
# Independence of differentiated orders from changes on bounded radii

Uniform angular bounds and all their conormal derivatives survive an
arbitrary smooth change supported at bounded radius.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Rest.Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F G : Base3 → E} {b : ℝ} {n k : ℕ}

omit [NormedSpace ℝ E] in
lemma Uniform.far (h : Uniform n F) (he : ∀ z : Base3, b < z.1 → F z = G z) :
    Uniform n G := by
  intro x
  obtain ⟨U,hU,c,hc,R,hR,hb⟩ := h x
  refine ⟨U,hU,c,hc,max R (b+1),hR.trans (le_max_left _ _),fun y hy t ht => ?_⟩
  have ht' : b < t := lt_of_lt_of_le (by linarith : b < b+1) ((le_max_right _ _).trans ht)
  rw [← he (t,y) ht']
  exact hb y hy t ((le_max_left _ _).trans ht)

lemma ScaledOrder.far (h : ScaledOrder n k F) (hG : ContDiff ℝ k G)
    (he : ∀ z : Base3, b < z.1 → F z = G z) : ScaledOrder n k G := by
  induction k generalizing E with
  | zero => exact ⟨hG.continuous,h.value.far he⟩
  | succ k ih =>
    have hd (z : Base3) (hz : b < z.1) : fderiv ℝ F z = fderiv ℝ G z := by
      have H : F =ᶠ[𝓝 z] G := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds hz)] with y hy
        exact he y hy
      exact H.fderiv_eq
    have hf : ContDiff ℝ k (fderiv ℝ G) := hG.fderiv_right (by simp)
    exact ⟨hG.differentiable (by simp),h.value.far he,ih h.ambient hf hd,
      ih h.dilation (contDiff_fst.smul (hf.clm_apply contDiff_const))
        (fun z hz => by rw [Affine.radial,Affine.radial,hd z hz])⟩

lemma Leading.far {F G : Base3 → ℝ} {A : V3 → ℝ}
    (h : Leading n k F A) (hG : ContDiff ℝ k G)
    (he : ∀ z : Base3, b < z.1 → F z = G z) : Leading n k G A :=
  ⟨hG,h.regular,h.error.far (((contDiff_fst.pow n).mul hG).sub (h.regular.comp contDiff_snd))
    (fun z hz => by rw [he z hz])⟩

end Rest.Affine

end NullPenrose.Uniformization.Bondi
end
