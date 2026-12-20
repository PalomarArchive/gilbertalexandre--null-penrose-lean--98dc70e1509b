module

public import NullPenrose.Restart.CornerContinuation

/-!
# A compact characteristic leg with a uniform neighborhood of physical agreement
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def longLeg (V : ℝ) (K : Set Plane) : Set Slice :=
  {(0:ℝ)} ×ˢ (Icc 0 V ×ˢ K)

theorem longLeg_compact {K : Set Plane} (hk : IsCompact K) (V : ℝ) :
    IsCompact (longLeg V K) := isCompact_singleton.prod (isCompact_Icc.prod hk)

omit [NormedSpace ℝ F] in
theorem tube {K : Set Plane} {V : ℝ} {g : Slice → F} {χ : Slice × F → ℝ}
    (hk : IsCompact K) (hg : Continuous g)
    (he : ∀ p ∈ longLeg V K, ∀ᶠ z in 𝓝 (p,g p), χ z = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ slab δ V K, ∀ y, ‖y - g p‖ ≤ δ → χ (p,y) = 1 := by
  let φ := fun z : (ℝ × Plane) × ℝ × F => ((z.2.1,z.1),g (z.2.1,z.1) + z.2.2)
  have hc : Continuous φ := by unfold φ; fun_prop
  have hc' : IsCompact (Icc 0 V ×ˢ K) := isCompact_Icc.prod hk
  let N := interior {z | χ z = 1}
  have hm : (Icc 0 V ×ˢ K) ×ˢ ({(0 : ℝ × F)} : Set _) ⊆ φ ⁻¹' N := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    have : q = 0 := hq
    subst q
    have hp' : (0,p) ∈ longLeg V K := ⟨rfl,hp⟩
    have h : ((0,p),g (0,p)) ∈ N := mem_interior_iff_mem_nhds.mpr (he _ hp')
    simpa [φ] using h
  obtain ⟨U,W,_,ho,h₁,h₂,hs⟩ := generalized_tube_lemma hc' isCompact_singleton
    (isOpen_interior.preimage hc) hm
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (h₂ rfl))
  refine ⟨δ,hδ,?_⟩
  intro p hp y hy
  have h : (p.1,y-g p) ∈ W := by
    apply hb
    rw [mem_closedBall_zero_iff,Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      abs_of_nonneg hp.1.1]
    exact ⟨hp.1.2,hy⟩
  have hu : φ (p.2,p.1,y-g p) ∈ N := hs ⟨h₁ hp.2,h⟩
  have hz : χ (φ (p.2,p.1,y-g p)) = 1 := interior_subset hu
  simpa [φ] using hz

/-- A robust, globally normalized operator together with the approximate
solution and compact perturbation extracted from the two original legs. -/
structure Prepared (P : Formula F) (f : Slice → F) (L V : ℝ) (K : Set Plane) where
  system : Principal F
  global : system.Global L
  function : Slice → F
  correction : ℝ → Slice → F
  approximation : Approximation system.reduced f function correction 1 V K
  canonical : ∀ p ∈ axes, Canonical (system.metric (p,function p))
  radius : ℝ
  positive : 0 < radius
  agrees : ∀ p ∈ slab radius V K, ∀ u : Slice → F, ‖u p - function p‖ ≤ radius →
    (p,u p) ∈ P.domain ∧ system.op u p = P.op u p

theorem prepared [FiniteDimensional ℝ F] (P : Formula F) {f : Slice → F}
    {Z : Set Slice} {V L : ℝ} {K : Set Plane} (hL : 0 < L) (hV : 0 < V)
    (hf : ContDiff ℝ ∞ f) (ho : IsOpen Z) (h : P.Initial f Z)
    (hk : IsCompact K) (ha : longLeg V K ⊆ Z) : Nonempty (Prepared P f L V K) := by
  have hm : longLeg V K ⊆ Z ∩ axes := fun p hp => ⟨ha hp,Or.inl hp.1⟩
  obtain ⟨χ,hχ,h₁⟩ := Formula.transition hL hf ho h (longLeg_compact hk V) hm
  let G := Formula.continuation hf hχ
  have h₂ := Formula.initial_continued hf hχ h
  have he (p) (hp : p ∈ axes) : G.reduced.op f p = 0 :=
    (congrFun (G.op_eq hf) p).trans (h₂ p hp).2
  have hc := G.canonical_axes (f := f) fun p hp => (h₂ p hp).1
  obtain ⟨g,B,H⟩ := G.reduced.approximation hf hc
    (fun v x => he (0,v,x) (Or.inl rfl)) (fun u x => he (u,0,x) (Or.inr rfl)) hk 1 hV
  have hfg (p) (hp : p ∈ axes) : g p = f p := by
    rcases p with ⟨u,v,x⟩
    have hj := H.retained 0 (by norm_num)
    rcases hp with hu|hv
    · change u = 0 at hu
      subst u
      exact congrFun hj.1 (v,x)
    · change v = 0 at hv
      subst v
      exact congrFun hj.2 (u,x)
  obtain ⟨δ,hδ,hd⟩ := tube hk H.smooth.continuous (V := V) (χ := χ)
    (fun p hp => by rw [hfg p (hm hp).2]; exact h₁ p hp)
  refine ⟨G,Formula.universal hf hχ hL,g,B,H,?_,δ,hδ,?_⟩
  · intro p hp
    rw [hfg p hp]
    exact (h₂ p hp).1
  · exact fun p hp u hu => Formula.continuation_eq hf hχ (hd p hp (u p) hu)

end Chart

end

end NullPenrose.Characteristic.Goursat
