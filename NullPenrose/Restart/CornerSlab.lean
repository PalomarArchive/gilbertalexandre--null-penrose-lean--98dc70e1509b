module

public import NullPenrose.Restart.CornerForcing

/-!
# Flat forcing and uniform smallness on finite crossing legs
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff


namespace Transverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section

variable [FiniteDimensional ℝ E] {R : E → F} {K U S : Set E}

/-- Compact localization preserves flatness even when the residual is
defined smoothly only in the neighborhood of interest. -/
theorem localize_flat (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U)
    (hR : ContDiffOn ℝ ∞ R U) (hS : Flat R (S ∩ U)) :
    ∃ W : E → F, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      EqOn W R K ∧ Flat W S := by
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hK hU h
  obtain ⟨b,hb,_,hbL,hbK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKL
  let W := fun x => b x • R x
  have hz (x : E) (hx : x ∉ U) : W =ᶠ[𝓝 x] (fun _ => 0) := by
    have ht : x ∈ Lᶜ := fun hx' => hx (hLU hx')
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds ht] with y hy
    have he : y ∉ support b := by rw [hbL]; exact fun h => hy (interior_subset h)
    simp [W,notMem_support.mp he]
  refine ⟨W,?_,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hb.contDiffAt.smul (hR.contDiffAt (hU.mem_nhds hx))
    exact contDiffAt_const.congr_of_eventuallyEq (hz _ hx)
  · exact (show HasCompactSupport b from hL.closure_of_subset
      (by rw [hbL]; exact interior_subset)).smul_right
  · intro x hx
    simp [W,(hbK x).mp hx]
  · intro k x hx
    by_cases ht : x ∈ U
    · have hm := norm_iteratedFDerivWithin_smul_le hb.contDiffOn hR hU.uniqueDiffOn ht
        (n := k) (by simp)
      simp only [iteratedFDerivWithin_of_isOpen _ hU ht] at hm
      apply norm_eq_zero.mp
      exact le_antisymm (hm.trans (Finset.sum_nonpos fun i _ => by
        rw [hS _ x ⟨hx,ht⟩,norm_zero,mul_zero])) (norm_nonneg _)
    rw [((hz _ ht).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero]
    rfl

end


def slab (U V : ℝ) (K : Set E) : Set (Tube E) :=
  Icc 0 U ×ˢ (Icc 0 V ×ˢ K)

/-- The source in (E5) is smooth, vanishes on a full slab, is unchanged
outside the positive quadrant, and its perturbation tends to zero to
arbitrarily high order in every uniform derivative norm. -/
theorem prescribed_forcing [FiniteDimensional ℝ E] {R : Tube E → F}
    {K : Set E} (hK : IsCompact K) {U V : ℝ} (hV : 0 < V)
    {Ω : Set (Tube E)} (ho : IsOpen Ω) (hb : slab U V K ⊆ Ω)
    (hR : ContDiffOn ℝ ∞ R Ω) (h : Flat R (frontier (quadrant E) ∩ Ω)) :
    ∃ B : ℝ → Tube E → F, (∀ ε, ContDiff ℝ ∞ (B ε)) ∧
      (∀ ε > 0, ε ≤ U → EqOn (R - B ε) 0 (slab ε V K)) ∧
      (∀ ε > 0, ∀ z, z.1 ∉ Icc 0 (2*ε) ∨ z.2.1 ∉ Icc 0 (2*V) → B ε z = 0) ∧
      ∀ k N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ p,
        ‖iteratedFDeriv ℝ k (B ε) p‖ ≤ C * ε^N := by
  have hc : IsCompact (slab U V K) := isCompact_Icc.prod (isCompact_Icc.prod hK)
  obtain ⟨W,hw,hc',he,hf⟩ := localize_flat hc ho hb hR h
  refine ⟨correction W V,correction_smooth hw hf V,?_,?_,small_correction hw hf hc' V⟩
  · intro ε hε hm z hz
    have hz' : z ∈ slab U V K := ⟨⟨hz.1.1,hz.1.2.trans hm⟩,hz.2⟩
    change R z - correction W V ε z = 0
    rw [← he hz']
    exact forcing_zero hV hε hz.1 hz.2.1
  · intro ε hε z hz
    have hh := forcing_unchanged (R := W) hV hε hz
    exact sub_eq_self.mp hh


/-- Pure normal Taylor data suffice. Their tangential derivatives are
automatically zero, including at the intersection of the two legs. -/
theorem flat_from_legs {R : Tube E → F} (hR : ContDiff ℝ ∞ R)
    {Ω : Set (Tube E)} (ho : IsOpen Ω)
    (hu : ∀ k v x, (0,v,x) ∈ Ω → jetU k R (v,x) = 0)
    (hv : ∀ k u x, (u,0,x) ∈ Ω → jetV k R (u,x) = 0) :
    Flat R (frontier (quadrant E) ∩ Ω) := by
  let u := ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
  let v := (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))
  have h₁ : NormalZero R u (eU E) Ω := by
    rintro k ⟨a,b,x⟩ hz ha
    change a = 0 at ha
    subst a
    rw [← jetU_eq hR k (b,x)]
    exact hu _ _ _ hz
  have h₂ : NormalZero R v (eV E) Ω := by
    rintro k ⟨a,b,x⟩ hz hb
    change b = 0 at hb
    subst b
    rw [← jetV_eq hR k (a,x)]
    exact hv _ _ _ hz
  rintro k p ⟨hp,hz⟩
  rcases frontier_quadrant p hp with h|h
  · exact h₁.flat hR rfl ho k p ⟨hz,h⟩
  · exact h₂.flat hR rfl ho k p ⟨hz,h⟩

/-- A single thickness works simultaneously for all derivatives up to
an arbitrary prescribed order. -/
theorem small_in_Ck {B : ℝ → E → F}
    (h : ∀ k N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ p,
        ‖iteratedFDeriv ℝ k (B ε) p‖ ≤ C * ε^N) (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k ≤ K, ∀ p, ‖iteratedFDeriv ℝ k (B ε) p‖ < δ := by
  suffices h' : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range (K+1), ∀ p,
      ‖iteratedFDeriv ℝ k (B ε) p‖ < δ by
    simpa only [Finset.mem_range,Nat.lt_succ_iff] using h'
  rw [eventually_all_finset]
  intro k _
  obtain ⟨C,_,hC⟩ := h k 1
  have ht : Tendsto (fun ε : ℝ => C * ε^1) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun ε : ℝ => C * ε^1) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with ε hε hε'
  exact fun p => (hC ε hε p).trans_lt hε'

end Transverse

end

end NullPenrose.Characteristic.Goursat
