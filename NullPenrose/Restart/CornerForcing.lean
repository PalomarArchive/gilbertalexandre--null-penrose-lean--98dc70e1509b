module

public import NullPenrose.Restart.CornerEstimate

/-!
# The prescribed forcing in the one-sided development
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff


namespace Transverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restrict the residual to the positive quadrant before compressing it. -/
def localized (R : Tube E → F) (V : ℝ) (p : Tube E) :=
  layer V p.2 • (quadrant E).indicator R p

/-- The term subtracted from the reduced residual in equation (E5). -/
def correction (R : Tube E → F) (V ε : ℝ) (p : Tube E) :=
  layer ε p • localized R V p

def forcing (R : Tube E → F) (V ε : ℝ) := R - correction R V ε

section

variable {R : Tube E → F} {V ε : ℝ}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem correction_eq (p : Tube E) :
    correction R V ε p = if 0 ≤ p.1 ∧ 0 ≤ p.2.1 then
      (cutoff (p.1/ε) * cutoff (p.2.1/V)) • R p else 0 := by
  by_cases h : 0 ≤ p.1 ∧ 0 ≤ p.2.1
  · simp [correction,localized,layer,Set.indicator,h,quadrant,smul_smul]
  · simp [correction,localized,Set.indicator,h,quadrant]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem forcing_zero (hV : 0 < V) (hε : 0 < ε) {p : Tube E} (hu : p.1 ∈ Icc 0 ε)
    (hv : p.2.1 ∈ Icc 0 V) : forcing R V ε p = 0 := by
  have hx := layer_inner (z := p) hε (by rw [abs_of_nonneg hu.1]; exact hu.2)
  have hy := layer_inner (z := p.2) hV (by rw [abs_of_nonneg hv.1]; exact hv.2)
  have hm : p ∈ quadrant E := ⟨hu.1,hv.1⟩
  simp [forcing,correction,localized,hx,hy,hm]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem forcing_unchanged (hV : 0 < V) (hε : 0 < ε) {p : Tube E}
    (hp : p.1 ∉ Icc 0 (2*ε) ∨ p.2.1 ∉ Icc 0 (2*V)) :
    forcing R V ε p = R p := by
  by_cases h : p ∈ quadrant E
  · rcases hp with h₁|h₂
    · have hz : 2*ε ≤ |p.1| :=
        (le_of_not_ge (fun he => h₁ ⟨h.1,he⟩)).trans (le_abs_self _)
      simp [forcing,correction,layer_outer (z := p) hε hz]
    · have hz : 2*V ≤ |p.2.1| :=
        (le_of_not_ge (fun he => h₂ ⟨h.2,he⟩)).trans (le_abs_self _)
      simp [forcing,correction,localized,layer_outer (z := p.2) hV hz]
  simp [forcing,correction,localized,h]


omit [NormedSpace ℝ E] in
theorem boundary_zero {p : Tube E} (h : p ∈ quadrant E) (hp : p.1 = 0) :
    p ∈ frontier (quadrant E) := by
  refine ⟨subset_closure h,?_⟩
  intro hi
  have hd : Continuous (fun t : ℝ => (-t,p.2)) := by fun_prop
  have ht : (- (0:ℝ),p.2) = p := by rw [neg_zero,← hp]
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, (-t,p.2) ∈ quadrant E :=
    (hd.continuousAt.continuousWithinAt (s := Ioi 0)).eventually
      (by rw [show (fun t : ℝ => (-t,p.2)) 0 = p from ht]
          exact mem_interior_iff_mem_nhds.mp hi)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hq⟩ := (hh.and hm).exists
  exact (not_le_of_gt (neg_neg_of_pos ht)) hq.1

variable (hR : ContDiff ℝ ∞ R) (h : Flat R (frontier (quadrant E)))
include hR h

theorem localized_smooth (V : ℝ) : ContDiff ℝ ∞ (localized R V) :=
  ((layer_smooth E V).comp contDiff_snd).smul (h.smooth_indicator hR (quadrant_closed E))

theorem localized_flat (V : ℝ) : Flat (localized R V) {z | z.1 = 0} := by
  refine Flat.smul (G := (quadrant E).indicator R) ?_
    (h.smooth_indicator hR (quadrant_closed E)) ((layer_smooth E V).comp contDiff_snd)
  intro k p hp
  rw [h.iterated_indicator hR (quadrant_closed E)]
  by_cases hh : p ∈ quadrant E
  · rw [Set.indicator_of_mem hh]
    exact h k p (boundary_zero hh hp)
  · rw [Set.indicator_of_notMem hh]

theorem forcing_smooth (V ε : ℝ) : ContDiff ℝ ∞ (forcing R V ε) :=
  hR.sub ((layer_smooth (ℝ × E) ε).smul (localized_smooth hR h V))

theorem correction_smooth (V ε : ℝ) : ContDiff ℝ ∞ (correction R V ε) :=
  (layer_smooth (ℝ × E) ε).smul (localized_smooth hR h V)

/-- Every fixed derivative of the forcing perturbation is uniformly
smaller than any prescribed power of the collar thickness. -/
theorem small_correction (hc : HasCompactSupport R) (V : ℝ) (k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ p,
      ‖iteratedFDeriv ℝ k (correction R V ε) p‖ ≤ C * ε^N := by
  have hl : HasCompactSupport (localized R V) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro p hp
    apply subset_tsupport _
    intro he
    exact hp (by simp [localized,Set.indicator,he])
  exact product_bound (localized_smooth hR h V) hl (localized_flat hR h V) k N

end

end Transverse

end

end NullPenrose.Characteristic.Goursat
