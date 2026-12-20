module

public import NullPenrose.Restart.CornerReduced
public import NullPenrose.Restart.CornerSlab

/-!
# From reduced equations on the two legs to a compact flat forcing
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

namespace Reduction

open Transverse

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The two first jets are fixed. The entire reduced residual and its
derivatives vanish on the legs, so a smooth prescribed source supported
in a common compact set can be made arbitrarily small in every fixed norm. -/
structure Approximation (P : Reduced E F) (f g : Tube E → F)
    (B : ℝ → Tube E → F) (U V : ℝ) (K : Set E) : Prop where
  smooth : ContDiff ℝ ∞ g
  retained : ∀ k ≤ 1, jetU k g = jetU k f ∧ jetV k g = jetV k f
  horizontal : ∀ k, jetU k (P.op g) = 0
  vertical : ∀ k, jetV k (P.op g) = 0
  regular : ∀ ε, ContDiff ℝ ∞ (B ε)
  vanish : ∀ ε > 0, ε ≤ U → EqOn (P.op g - B ε) 0 (slab ε V K)
  support : ∃ L, IsCompact L ∧ ∀ ε > 0, Function.support (B ε) ⊆
    L ∩ (Icc 0 (2*ε) ×ˢ (Icc 0 (2*V) ×ˢ (Set.univ : Set E)))
  small : ∀ k N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ p,
    ‖iteratedFDeriv ℝ k (B ε) p‖ ≤ C * ε^N

theorem Reduced.approximation [FiniteDimensional ℝ E] [CompleteSpace F]
    (P : Reduced E F) {f : Tube E → F} (hf : ContDiff ℝ ∞ f) (h : P.Axes f)
    (hu : ∀ v x, P.op f (0,v,x) = 0) (hv : ∀ u x, P.op f (u,0,x) = 0)
    {K : Set E} (hK : IsCompact K) (U : ℝ) {V : ℝ} (hV : 0 < V) :
    ∃ g B, Approximation P f g B U V K := by
  obtain ⟨g,hg,he,h₁,h₂⟩ := P.jets hf h hu hv
  have hr := P.op_smooth hg
  have hm := flat_from_legs hr isOpen_univ (fun k v x _ => congrFun (h₁ k) (v,x))
    (fun k u x _ => congrFun (h₂ k) (u,x))
  have hc : IsCompact (slab U V K) := isCompact_Icc.prod (isCompact_Icc.prod hK)
  obtain ⟨W,hw,ht,hp,hd⟩ := localize_flat hc isOpen_univ (subset_univ _) hr.contDiffOn hm
  refine ⟨g, correction W V, hg, he, h₁, h₂, correction_smooth hw hd V, ?_,
    ⟨tsupport W,ht,?_⟩,small_correction hw hd ht V⟩
  · intro ε hε hU p hc'
    have hh : p ∈ slab U V K := ⟨⟨hc'.1.1,hc'.1.2.trans hU⟩,hc'.2⟩
    change P.op g p - correction W V ε p = 0
    rw [← hp hh]
    exact forcing_zero hV hε hc'.1 hc'.2.1
  · intro ε hε p hne
    have hh : W p ≠ 0 := by
      intro hz
      apply hne
      simp [correction_eq,hz]
    have hl : p.1 ∈ Icc 0 (2*ε) ∧ p.2.1 ∈ Icc 0 (2*V) := by
      by_contra! h
      exact hne (sub_eq_self.mp (forcing_unchanged (R := W) hV hε
        (or_iff_not_imp_left.mpr fun h' => h (not_not.mp h'))))
    exact ⟨subset_closure (show p ∈ Function.support W from hh),hl.1,hl.2,mem_univ _⟩

end Reduction

end

end NullPenrose.Characteristic.Goursat
