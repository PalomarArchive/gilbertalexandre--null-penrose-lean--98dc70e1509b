module

public import NullPenrose.Restart.CornerWave

/-!
# Jet transport on an open piece of a characteristic leg
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Reduction

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Tube E → F} {z : ℝ × E} {n : ℕ} {W : Reduction.Wave E F}

/-- Agreement only in a neighborhood within the leg. Nothing is
prescribed along the remainder of either global extension. -/
def NearJet (n : ℕ) (f g : Tube E → F) (z : ℝ × E) : Prop :=
  ∀ᶠ y in 𝓝 z, Matches n (eU E) f g (0,y)

theorem NearJet.here (h : NearJet n f g z) : Matches n (eU E) f g (0,z) :=
  h.self_of_nhds

theorem NearJet.derivatives (h : NearJet n f g z)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    NearJet n (tangent f) (tangent g) z := by
  unfold NearJet at h ⊢
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  intro k hk
  have he : jetU k f =ᶠ[𝓝 y] jetU k g := by
    filter_upwards [hy] with x hx
    rw [jetU_eq hf,jetU_eq hg]
    exact hx k hk
  apply ContinuousLinearMap.ext
  intro v
  rw [J_tangent hf,J_tangent hg,he.fderiv_eq]

theorem NearJet.state (h : NearJet n f g z)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Matches n (eU E) (Reduction.state f) (Reduction.state g) (0,z) := by
  have ht := h.derivatives hf hg
  have h₁ := tangent_smooth hf
  have h₂ := tangent_smooth hg
  have h₃ := (Matches.refl id).prod h.here contDiff_id contDiff_id hf hg
  exact h₃.prod (ht.here.prod (ht.derivatives h₁ h₂).here h₁ h₂
    (tangent_smooth h₁) (tangent_smooth h₂)) (graph_smooth hf) (graph_smooth hg)
    (h₁.prodMk (tangent_smooth h₁)) (h₂.prodMk (tangent_smooth h₂))

theorem NearJet.normal (h : NearJet (n+1) f g z) :
    NearJet n (Reduction.normal f) (Reduction.normal g) z :=
  h.mono fun _ hx => hx.shift

def NullAt (W : Reduction.Wave E F) (f : Tube E → F) (z : ℝ × E) : Prop :=
  W.a (graph f (0,z)) = 0 ∧ W.b (graph f (0,z)) = (-2,0)

theorem local_mixed (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : NearJet n f g z) (hc : NullAt W f z) :
    J n (eU E) (W.mixedPart f) (0,z) - J n (eU E) (W.mixedPart g) (0,z) =
      (-2:ℝ) • (D (1,0) (jetU (n+1) f) z - D (1,0) (jetU (n+1) g) z) := by
  have hm : Matches n (eU E) (W.b ∘ graph f) (W.b ∘ graph g) (0,z) :=
    ((Matches.refl id).prod h.here contDiff_id contDiff_id hf hg).comp W.hb
      (graph_smooth hf) (graph_smooth hg)
  have hs (k : ℕ) (hk : k < n) : NearJet (k+1) f g z := h.mono fun _ hx => hx.mono hk
  have hb := J_bilinear (ContinuousLinearMap.apply ℝ F)
    (W.hb.comp (graph_smooth hf)) (W.hb.comp (graph_smooth hg))
    (tangent_smooth (normal_smooth hf)) (tangent_smooth (normal_smooth hg)) hm
    (fun k hk => ((hs k hk).normal.derivatives (normal_smooth hf)
      (normal_smooth hg)).here k le_rfl)
  have he : J n (eU E) (W.mixedPart f) (0,z) - J n (eU E) (W.mixedPart g) (0,z) =
      J n (eU E) (tangent (normal f)) (0,z) (W.b (graph f (0,z))) -
      J n (eU E) (tangent (normal g)) (0,z) (W.b (graph f (0,z))) := hb
  have hn {w : Tube E → F} (hw : ContDiff ℝ ∞ w) :
      jetU n (normal w) = jetU (n+1) w := by
    funext t
    rw [jetU_eq (normal_smooth hw), jetU_eq hw]
    rfl
  rw [he,hc.2,J_tangent (normal_smooth hf),J_tangent (normal_smooth hg),
    hn hf,hn hg,show ((-2:ℝ),(0:E)) = (-2:ℝ) • ((1:ℝ),(0:E)) by simp [Prod.smul_mk],
    map_smul,map_smul,smul_sub]
  rfl

theorem local_variation (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : NearJet (n+1) f g z) (hc : NullAt W f z) :
    jetU (n+1) (W.op f) z - jetU (n+1) (W.op g) z =
      W.matrix (n+1) f z (jetU (n+2) f z - jetU (n+2) g z) -
        (2:ℝ) • (D (1,0) (jetU (n+2) f) z - D (1,0) (jetU (n+2) g) z) := by
  have he : J (n+1) (eU E) (W.purePart f) (0,z) -
      J (n+1) (eU E) (W.purePart g) (0,z) =
      ((n+1 : ℕ) : ℝ) • normal (W.a ∘ graph f) (0,z) •
        (jetU (n+2) f z - jetU (n+2) g z) := by
    have hm := ((Matches.refl id).prod h.here contDiff_id contDiff_id hf hg).comp W.ha
      (graph_smooth hf) (graph_smooth hg)
    rw [jetU_eq hf,jetU_eq hg]
    exact J_degenerate (W.ha.comp (graph_smooth hf)) (W.ha.comp (graph_smooth hg))
      (normal_smooth (normal_smooth hf)) (normal_smooth (normal_smooth hg))
      hm hc.1 (fun k hk => h.here (k+2) hk)
  have hs := h.state hf hg
  have ha : Matches n (eU E) (augment f) (augment g) (0,z) :=
    (hs.mono (Nat.le_succ _)).prod h.normal.here (state_smooth hf) (state_smooth hg)
      (normal_smooth hf) (normal_smooth hg)
  have ht : J (n+1) (eU E) (W.q ∘ augment f) (0,z) -
      J (n+1) (eU E) (W.q ∘ augment g) (0,z) =
      D ((0 : State E F),jetU (n+2) f z - jetU (n+2) g z) W.q (augment f (0,z)) := by
    rw [D,J_comp_top W.hq (augment_smooth hf) (augment_smooth hg) ha]
    have hp {w : Tube E → F} (hw : ContDiff ℝ ∞ w) :
        J (n+1) (eU E) (augment w) (0,z) =
          (J (n+1) (eU E) (state w) (0,z), jetU (n+2) w z) := by
      rw [jetU_eq hw]
      exact J_prod (state_smooth hw) (normal_smooth hw) _ _ _
    rw [hp hf,hp hg,hs _ le_rfl,Prod.mk_sub_mk,sub_self]
  rw [W.decompose hf,W.decompose hg,add_sub_add_comm,add_sub_add_comm,he,
    local_mixed hf hg h hc,ht,neg_smul,add_assoc,add_comm (-_),← add_assoc,← sub_eq_add_neg]
  rfl

theorem local_first_variation (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : NearJet 0 f g z) (hc : NullAt W f z) (he : W.op f (0,z) = W.op g (0,z)) :
    (2:ℝ) • (D (1,0) (jetU 1 f) z - D (1,0) (jetU 1 g) z) =
      W.q (state f (0,z),jetU 1 f z) - W.q (state f (0,z),jetU 1 g z) := by
  have hm : W.mixedPart f (0,z) - W.mixedPart g (0,z) =
      (-2:ℝ) • (D (1,0) (jetU 1 f) z - D (1,0) (jetU 1 g) z) :=
    local_mixed hf hg h hc
  have hg' : graph f (0,z) = graph g (0,z) := congrArg (Prod.mk (0,z)) h.here.val
  rw [jetU_eq hf,jetU_eq hg,Function.iterate_one]
  rw [Reduction.Wave.op,Reduction.Wave.op,Reduction.Wave.purePart,Reduction.Wave.purePart,
    ← hg',hc.1,zero_smul,zero_smul,zero_add,zero_add,augment,augment,← (h.state hf hg).val] at he
  rw [neg_smul] at hm
  rw [← neg_neg ((2:ℝ) • _),← hm,neg_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (he.symm.trans (add_comm _ _))

end NullPenrose.Characteristic.Goursat.Crossing
