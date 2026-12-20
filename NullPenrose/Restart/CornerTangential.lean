module

public import NullPenrose.Restart.CornerComposition

/-!
# Tangential differentiation preserves characteristic jet agreement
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

/-- The differential in the affine and angular variables. -/
def tangent (f : Tube E → F) (p : Tube E) : (ℝ × E) →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × E))

abbrev normal : (Tube E → F) → Tube E → F := D (eU E)

variable {f g : Tube E → F} {q r : Tube E → G} {n : ℕ}

theorem tangent_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (tangent f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem normal_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (normal f) :=
  D_smooth hf _

theorem J_tangent (hf : ContDiff ℝ ∞ f) (k : ℕ) (z y : ℝ × E) :
    J k (eU E) (tangent f) (0,z) y = fderiv ℝ (jetU k f) z y := by
  let w : Tube E := (0,y)
  have h := J_linear (ContinuousLinearMap.apply ℝ F y) (tangent_smooth hf) k (eU E) (0,z)
  have he : J k (eU E) (tangent f) (0,z) y = J k (eU E) (D w f) (0,z) := h.symm
  rw [he, show jetU k f = fun t => (normal^[k] f) (0,t) from funext (jetU_eq hf k)]
  have h₁ := (D_iterate_smooth hf (eU E) k).differentiable (by simp) (0,z)
  have h₂ := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  rw [show fderiv ℝ (fun t => (normal^[k] f) (0,t)) z =
      (fderiv ℝ (normal^[k] f) (0,z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × E))
    from (h₁.hasFDerivAt.comp z h₂).fderiv]
  exact congrFun (D_iterate hf w (eU E) k).symm (0,z)

def Through (n : ℕ) (f g : Tube E → F) : Prop := ∀ z, Matches n (eU E) f g (0,z)

theorem through_iff (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Through n f g ↔ ∀ k ≤ n, jetU k f = jetU k g := by
  constructor
  · intro h k hk
    funext z
    rw [jetU_eq hf, jetU_eq hg]
    exact h z k hk
  · intro h z k hk
    exact (jetU_eq hf k z).symm.trans ((congrFun (h k hk) z).trans (jetU_eq hg k z))

theorem Through.mono (h : Through n f g) {m : ℕ} (hm : m ≤ n) : Through m f g :=
  fun z => (h z).mono hm

theorem Through.normal (h : Through (n+1) f g) : Through n (normal f) (normal g) :=
  fun z => (h z).shift

theorem Through.tangent (h : Through n f g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Through n (tangent f) (tangent g) := by
  intro z k hk
  apply ContinuousLinearMap.ext
  intro y
  rw [J_tangent hf, J_tangent hg, (through_iff hf hg).mp h k hk]

theorem Through.pair (h : Through n f g) (h' : Through n q r)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    Through n (fun t => (f t,q t)) (fun t => (g t,r t)) :=
  fun z => (h z).prod (h' z) hf hg hq hr

theorem Through.refl (f : Tube E → F) : Through n f f := fun _ => Matches.refl f

theorem Through.comp (h : Through n f g) {L : F → G} (hL : ContDiff ℝ ∞ L)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Through n (L ∘ f) (L ∘ g) :=
  fun z => (h z).comp hL hf hg

abbrev State (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (Tube E × F) × ((ℝ × E) →L[ℝ] F) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] F)

def graph (f : Tube E → F) (p : Tube E) := (p,f p)

def state (f : Tube E → F) (p : Tube E) : State E F :=
  (graph f p, tangent f p, tangent (tangent f) p)

def augment (f : Tube E → F) (p : Tube E) : State E F × F := (state f p, normal f p)

theorem graph_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (graph f) :=
  contDiff_id.prodMk hf

theorem state_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (state f) :=
  (graph_smooth hf).prodMk ((tangent_smooth hf).prodMk (tangent_smooth (tangent_smooth hf)))

theorem augment_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (augment f) :=
  (state_smooth hf).prodMk (normal_smooth hf)

theorem Through.graph (h : Through n f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Through n (graph f) (graph g) :=
  (Through.refl id).pair h contDiff_id contDiff_id hf hg

theorem Through.state (h : Through n f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Through n (state f) (state g) := by
  have ht := h.tangent hf hg
  have h₁ := tangent_smooth hf
  have h₂ := tangent_smooth hg
  exact (h.graph hf hg).pair (ht.pair (ht.tangent h₁ h₂) h₁ h₂
    (tangent_smooth h₁) (tangent_smooth h₂)) (graph_smooth hf) (graph_smooth hg)
    (h₁.prodMk (tangent_smooth h₁)) (h₂.prodMk (tangent_smooth h₂))

theorem Through.augment (h : Through (n+1) f g) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Through n (augment f) (augment g) :=
  ((h.state hf hg).mono (Nat.le_succ n)).pair h.normal
    (state_smooth hf) (state_smooth hg) (normal_smooth hf) (normal_smooth hg)

end Reduction

end

end NullPenrose.Characteristic.Goursat
