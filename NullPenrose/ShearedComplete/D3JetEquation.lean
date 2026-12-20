module

public import NullPenrose.ShearedComplete.D3UniformJets

/-!
# Uniform higher derivatives from a first-order equation on a compact graph

The bound at order zero is supplied by the range.  An order-`n` bound for
the graph gives the order-`n+1` bound for the solution by composition with
the right-hand side.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.UniformJets

open Filter Topology MeasureTheory Set
open scoped ContDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Uniform boundedness of all parameter derivatives from a first order
differential relation on a compact graph. -/
theorem of_graph_derivative {f : ℝ → X → Y} {K : Set X} {L : Set Y}
    {G : X × Y → X →L[ℝ] Y}
    (hK : IsCompact K) (hL : IsCompact L)
    (hm : ∀ t, 0 < t → MapsTo (f t) K L)
    (hf : ∀ t, 0 < t → ∀ x ∈ K, ContDiffAt ℝ ∞ (f t) x)
    (hg : ∀ q ∈ K ×ˢ L, ContDiffAt ℝ ∞ G q)
    (hd : ∀ t, 0 < t → ∀ x ∈ K, fderiv ℝ (f t) =ᶠ[𝓝 x] fun y => G (y,f t y)) :
    UniformJets f K := by
  suffices H : ∀ n : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ n, ∀ t, 0 < t → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (f t) x‖ ≤ C by
    intro n
    obtain ⟨C,_,hC⟩ := H n
    exact ⟨C,hC n le_rfl⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn continuous_id.continuousOn
    refine ⟨max C 1,le_max_right _ _,fun i hi t ht x hx => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero]
    exact (hC _ (hm t ht hx)).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨C,hc,hC⟩ := ih
    obtain ⟨D,_,hD⟩ := (static hK (g := id) (fun _ _ => contDiffAt_id)).bound n
    obtain ⟨B,_,hB⟩ := (static (hK.prod hL) hg).bound n
    refine ⟨max C (n.factorial * B * max D C ^ n),hc.trans (le_max_left _ _),
      fun i hi t ht x hx => ?_⟩
    rcases hi.eq_or_lt with rfl|hi
    · refine le_max_of_le_right ?_
      let F (y : X) := (y,f t y)
      have he : iteratedFDeriv ℝ n (fderiv ℝ (f t)) x =
          iteratedFDeriv ℝ n (G ∘ F) x := by
        obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp (hd t ht x hx)
        rw [← iteratedFDerivWithin_of_isOpen n ho hxU,
          ← iteratedFDerivWithin_of_isOpen (f := G ∘ F) n ho hxU]
        exact iteratedFDerivWithin_congr (fun _ hy => hU hy) hxU n
      rw [← norm_iteratedFDeriv_fderiv,he]
      refine norm_comp_le ((contDiffAt_id.prodMk (hf t ht x hx)).of_le (by simp))
        ((hg _ ⟨hx,hm t ht hx⟩).of_le (by simp))
        (fun j hj => hB j hj t ht _ ⟨hx,hm t ht hx⟩) ?_
      intro j hj hjn
      refine le_trans ?_ (le_self_pow₀ (hc.trans (le_max_right _ _)) (Nat.ne_of_gt hj))
      change ‖iteratedFDeriv ℝ j (fun y => (id y,f t y)) x‖ ≤ _
      rw [iteratedFDeriv_prodMk contDiffAt_id (hf t ht x hx) (by simp),
        ContinuousMultilinearMap.opNorm_prod]
      exact max_le_max (hD j hjn t ht x hx) (hC j hjn t ht x hx)
    exact (hC i (Nat.lt_succ_iff.mp hi) t ht x hx).trans (le_max_left _ _)

end NullPenrose.ShearedFit.RN.UniformJets
