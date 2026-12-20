module

public import NullPenrose.ShearedComplete.D3UniformJets

/-!
# Upgrading eventual bounds on angular derivatives to the full shifted ray

The cutoff time for the asymptotic estimate may depend on the derivative
order.  Smoothness on compact slabs supplies the bound before that time.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.UniformJets

open Filter Topology MeasureTheory Set
open scoped ContDiff

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set X} {R : ℝ} {f : ℝ × X → Y}

theorem of_compact_range {u : ℝ → ℝ} {S : Set ℝ} (hK : IsCompact K)
    (hS : IsCompact S) (hu : ∀ t, 0 < t → u t ∈ S)
    (hs : ∀ t ∈ S, ∀ x ∈ K, ContDiffAt ℝ ∞ f (t,x)) :
    UniformJets (fun t x => f (u t,x)) K := by
  have hc : UniformJets (fun t (_ : X) => u t) K := by
    apply of_derivative
    · obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
      exact ⟨C,fun t ht _ _ => hC _ (hu t ht)⟩
    simpa only [show (fun t => fderiv ℝ (fun _ : X => u t)) =
      (fun _ : ℝ => fun _ : X => (0 : X →L[ℝ] ℝ)) from
        funext fun _ => funext fun _ => fderiv_const_apply ..] using
      (static hK (g := fun _ : X => (0 : X →L[ℝ] ℝ)) (fun _ _ => contDiffAt_const))
  have hi := static (g := id) hK (fun _ _ => contDiffAt_id)
  have hp := hc.prodMk hi (fun _ _ _ _ => contDiffAt_const) (fun _ _ _ _ => contDiffAt_id)
  exact hp.comp (fun _ _ _ _ => contDiffAt_const.prodMk contDiffAt_id) (hS.prod hK)
    (fun t ht _ hx => ⟨hu t ht,hx⟩) (fun _ h => hs _ h.1 _ h.2)

theorem of_eventually (hK : IsCompact K)
    (hs : ∀ t ≥ R, ∀ x ∈ K, ContDiffAt ℝ ∞ f (t,x))
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᶠ t in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ n (fun y => f (t,y)) x‖ ≤ C) :
    UniformJets (fun t x => f (t+R,x)) K := by
  intro n
  obtain ⟨C,hC⟩ := hb n
  obtain ⟨T,hT⟩ := eventually_atTop.1 hC
  let u (t : ℝ) := min (t+R) (max R T)
  have hu (t : ℝ) (ht : 0 < t) : u t ∈ Icc R (max R T) :=
    ⟨le_min (by linarith) (le_max_left _ _),min_le_right _ _⟩
  obtain ⟨D,hD⟩ := of_compact_range hK isCompact_Icc hu (f := f) (fun t ht => hs t ht.1) n
  refine ⟨max C D,fun t ht x hx => ?_⟩
  rcases le_total T (t+R) with h|h
  · exact (hT _ h x hx).trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  simpa only [u,min_eq_left (h.trans (le_max_right _ _))] using hD t ht x hx

end NullPenrose.ShearedFit.RN.UniformJets
