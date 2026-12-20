module

public import NullPenrose.Restart.CornerCrossing

/-!
# From normal vanishing to smooth extension by zero
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff


namespace Transverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Flat (G : E → F) (s : Set E) : Prop :=
  ∀ k x, x ∈ s → iteratedFDeriv ℝ k G x = 0

def NormalZero (G : E → F) (L : E →L[ℝ] ℝ) (e : E) (U : Set E) : Prop :=
  ∀ k x, x ∈ U → L x = 0 → (D e)^[k] G x = 0

section

variable {G : E → F} {L : E →L[ℝ] ℝ} {e : E} {U : Set E}
  (hG : ContDiff ℝ ∞ G) (he : L e = 1) (hU : IsOpen U)
  (h : NormalZero G L e U)
include hG he hU h

theorem NormalZero.derivative (v : E) : NormalZero (D v G) L e U := by
  intro k x hx h₀
  rw [← D_iterate hG]
  let w := v - (L v) • e
  have hw : L w = 0 := by simp [w,he]
  have hc : Continuous (fun t : ℝ => x+t • w) := by fun_prop
  have hz : (fun t : ℝ => (D e)^[k] G (x+t • w)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hc.continuousAt.eventually (hU.mem_nhds (x := x+(0:ℝ) • w)
      (by simpa using hx))] with t ht
    exact h k _ ht (by simp [h₀,hw])
  have ht := iterated_line (D_iterate_smooth hG e k) x w 1 0
  rw [hz.iteratedDeriv_eq,iteratedDeriv_one,deriv_const,zero_smul,add_zero,
    Function.iterate_one] at ht
  have hn : D e ((D e)^[k] G) x = 0 := by
    have hn := h (k+1) x hx h₀
    rw [Function.iterate_succ_apply'] at hn
    exact hn
  unfold D at ht hn ⊢
  rw [show v = w + L v • e by simp [w],map_add,map_smul,← ht,hn]
  simp


theorem NormalZero.flat : Flat G {x | x ∈ U ∧ L x = 0} := by
  intro k x hx
  induction k generalizing G with
  | zero =>
    ext m
    rw [iteratedFDeriv_zero_apply]
    exact h 0 x hx.1 hx.2
  | succ k ih =>
    ext m
    let v := m (Fin.last k)
    have hz := ih (D_smooth hG v) (h.derivative hG he hU v)
    have hd := (hG.fderiv_right (m := ∞) (by simp)).contDiffAt (x := x)
    have hl := (ContinuousLinearMap.apply ℝ F v).iteratedFDeriv_comp_left hd
      (i := k) (by simp)
    change iteratedFDeriv ℝ k (D v G) x = _ at hl
    rw [hz] at hl
    rw [iteratedFDeriv_succ_apply_right]
    exact congrArg (fun A => A (Fin.init m)) hl.symm

end


theorem derivative_indicator {G : E → F} {s : Set E} (hG : Differentiable ℝ G)
    (hs : IsClosed s) (h : ∀ x ∈ frontier s, G x = 0 ∧ fderiv ℝ G x = 0)
    (x : E) : HasFDerivAt (s.indicator G) (s.indicator (fderiv ℝ G) x) x := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    by_cases hi : x ∈ interior s
    · apply (hG x).hasFDerivAt.congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
      exact Set.indicator_of_mem hy _
    have hh := h x ⟨subset_closure hx,hi⟩
    have hg := (hG x).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO,hh.1,hh.2] at hg
    rw [hasFDerivAt_iff_isLittleO,Set.indicator_of_mem hx,hh.1,hh.2]
    simp only [zero_apply,sub_zero] at hg ⊢
    refine (Asymptotics.isBigO_of_le _ ?_).trans_isLittleO hg
    intro y
    by_cases hy : y ∈ s <;> simp [hy]
  rw [Set.indicator_of_notMem hx]
  exact hasFDerivAt_zero_of_eventually_const 0
    (by filter_upwards [hs.isOpen_compl.mem_nhds hx] with y hy
        exact Set.indicator_of_notMem hy _)


section

variable {G : E → F} {s : Set E} (hG : ContDiff ℝ ∞ G) (hs : IsClosed s)
  (h : Flat G (frontier s))
include hG hs h

theorem Flat.derivative_indicator (k : ℕ) (x : E) :
    HasFDerivAt (s.indicator (iteratedFDeriv ℝ k G))
      (s.indicator (fderiv ℝ (iteratedFDeriv ℝ k G)) x) x := by
  refine Transverse.derivative_indicator
    (hG.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast ENat.natCast_lt_top k)) hs (fun y hy => ⟨h k y hy,?_⟩) x
  apply norm_eq_zero.mp
  rw [norm_fderiv_iteratedFDeriv,h _ _ hy,norm_zero]

theorem Flat.iterated_indicator (k : ℕ) :
    iteratedFDeriv ℝ k (s.indicator G) = s.indicator (iteratedFDeriv ℝ k G) := by
  induction k with
  | zero =>
    ext x m
    rw [iteratedFDeriv_zero_apply]
    by_cases hx : x ∈ s <;> simp [hx,iteratedFDeriv_zero_apply]
  | succ k ih =>
    funext x
    ext m
    rw [iteratedFDeriv_succ_apply_left,ih,(h.derivative_indicator hG hs k x).fderiv]
    by_cases hx : x ∈ s <;> simp [hx,iteratedFDeriv_succ_apply_left]

theorem Flat.smooth_indicator : ContDiff ℝ ∞ (s.indicator G) := by
  have hd (k : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ k (s.indicator G)) := by
    rw [h.iterated_indicator hG hs]
    exact fun x => (h.derivative_indicator hG hs k x).differentiableAt
  rw [contDiff_iff_continuous_differentiable]
  exact ⟨fun k _ => (hd k).continuous,fun k _ => hd k⟩

end


def quadrant (E : Type*) : Set (Tube E) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1}

theorem quadrant_closed (E : Type*) [TopologicalSpace E] : IsClosed (quadrant E) :=
  (isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_const continuous_snd.fst)

omit [NormedSpace ℝ E] in
theorem frontier_quadrant (p : Tube E) (h : p ∈ frontier (quadrant E)) :
    p.1 = 0 ∨ p.2.1 = 0 := by
  have hp := (quadrant_closed E).frontier_subset h
  by_contra! hn
  apply h.2
  rw [mem_interior_iff_mem_nhds]
  have hu : 0 < p.1 := lt_of_le_of_ne hp.1 hn.1.symm
  have hv : 0 < p.2.1 := lt_of_le_of_ne hp.2 hn.2.symm
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hu),
    continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hv)] with q h₁ h₂
  exact ⟨h₁.le,h₂.le⟩

theorem quadrant_flat {G : Tube E → F} (hG : ContDiff ℝ ∞ G)
    (hu : ∀ k, jetU k G = 0) (hv : ∀ k, jetV k G = 0) :
    Flat G (frontier (quadrant E)) := by
  let u := ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
  let v := (ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))
  have h₁ : NormalZero G u (eU E) univ := by
    rintro k ⟨a,b,x⟩ _ ha
    change a = 0 at ha
    subst a
    rw [← jetU_eq hG k (b,x),hu]
    rfl
  have h₂ : NormalZero G v (eV E) univ := by
    rintro k ⟨a,b,x⟩ _ hb
    change b = 0 at hb
    subst b
    rw [← jetV_eq hG k (a,x),hv]
    rfl
  intro k p hp
  rcases frontier_quadrant p hp with h|h
  · exact h₁.flat hG rfl isOpen_univ k p ⟨mem_univ _,h⟩
  · exact h₂.flat hG rfl isOpen_univ k p ⟨mem_univ _,h⟩

theorem quadrant_smooth {G : Tube E → F} (hG : ContDiff ℝ ∞ G)
    (hu : ∀ k, jetU k G = 0) (hv : ∀ k, jetV k G = 0) :
    ContDiff ℝ ∞ ((quadrant E).indicator G) :=
  (quadrant_flat hG hu hv).smooth_indicator hG (quadrant_closed E)

end Transverse

end

end NullPenrose.Characteristic.Goursat
