module

public import NullPenrose.Restart.CornerTangential
public import NullPenrose.Restart.CornerDegenerate

/-!
# The exact normal transport equation for a characteristic quasilinear wave system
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

/-- A second-order system written relative to the first characteristic leg.
The tangential part may use all tangential second derivatives. The principal
coefficients of derivatives involving the transverse variable depend only on
the base point and field value, as in the reduced metric and potential system. -/
structure Wave (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  a : Tube E × F → ℝ
  b : Tube E × F → ℝ × E
  q : State E F × F → F
  ha : ContDiff ℝ ∞ a
  hb : ContDiff ℝ ∞ b
  hq : ContDiff ℝ ∞ q

namespace Wave

variable (W : Wave E F) {f g : Tube E → F} {n : ℕ}

def purePart (f : Tube E → F) (p : Tube E) :=
  W.a (graph f p) • normal (normal f) p

def mixedPart (f : Tube E → F) (p : Tube E) :=
  tangent (normal f) p (W.b (graph f p))

def op (f : Tube E → F) (p : Tube E) :=
  W.purePart f p + W.mixedPart f p + W.q (augment f p)

def NullLeg (f : Tube E → F) : Prop :=
  ∀ z, W.a (graph f (0,z)) = 0 ∧ W.b (graph f (0,z)) = (-2,0)

theorem pure_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (W.purePart f) :=
  (W.ha.comp (graph_smooth hf)).fun_smul (normal_smooth (normal_smooth hf))

theorem mixed_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (W.mixedPart f) :=
  (tangent_smooth (normal_smooth hf)).clm_apply (W.hb.comp (graph_smooth hf))

theorem op_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (W.op f) :=
  ((W.pure_smooth hf).add (W.mixed_smooth hf)).add (W.hq.comp (augment_smooth hf))

theorem transfer (h : Through n f g) (hc : W.NullLeg g) : W.NullLeg f := by
  intro z
  unfold graph
  rw [(h z).val]
  exact hc z

/-- Coefficient of the undifferentiated unknown in the jet transport system. -/
def matrix (n : ℕ) (f : Tube E → F) (z : ℝ × E) : F →L[ℝ] F :=
  (n : ℝ) • normal (W.a ∘ graph f) (0,z) • ContinuousLinearMap.id ℝ F +
    (fderiv ℝ W.q (augment f (0,z))).comp (ContinuousLinearMap.inr ℝ (State E F) F)

theorem matrix_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (W.matrix n f) := by
  have hi : ContDiff ℝ ∞ (fun z : ℝ × E => ((0:ℝ),z)) := contDiff_const.prodMk contDiff_id
  have hp := (normal_smooth (W.ha.comp (graph_smooth hf))).comp hi
  have hq := (W.hq.fderiv_right (m := ∞) (by simp)).comp ((augment_smooth hf).comp hi)
  exact (contDiff_const.fun_smul (hp.fun_smul contDiff_const)).add
    (hq.clm_comp contDiff_const)

theorem pure_variation (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Through (n+1) f g) (hc : W.NullLeg f) (z : ℝ × E) :
    J (n+1) (eU E) (W.purePart f) (0,z) - J (n+1) (eU E) (W.purePart g) (0,z) =
      ((n+1 : ℕ) : ℝ) • normal (W.a ∘ graph f) (0,z) •
        (jetU (n+2) f z - jetU (n+2) g z) := by
  have hm := (h.graph hf hg).comp W.ha (graph_smooth hf) (graph_smooth hg)
  rw [jetU_eq hf, jetU_eq hg]
  exact J_degenerate (W.ha.comp (graph_smooth hf)) (W.ha.comp (graph_smooth hg))
    (normal_smooth (normal_smooth hf)) (normal_smooth (normal_smooth hg))
    (hm z) (hc z).1 (fun k hk => h z (k+2) hk)

/-- With the affine normalization of the metric on the leg, the mixed symbol
acts only in the generator direction. -/
theorem mixed_variation (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Through n f g) (hc : W.NullLeg f) (z : ℝ × E) :
    J n (eU E) (W.mixedPart f) (0,z) - J n (eU E) (W.mixedPart g) (0,z) =
      (-2:ℝ) • (D (1,0) (jetU (n+1) f) z - D (1,0) (jetU (n+1) g) z) := by
  have hm := (h.graph hf hg).comp W.hb (graph_smooth hf) (graph_smooth hg)
  have hb := J_bilinear (ContinuousLinearMap.apply ℝ F)
    (W.hb.comp (graph_smooth hf)) (W.hb.comp (graph_smooth hg))
    (tangent_smooth (normal_smooth hf)) (tangent_smooth (normal_smooth hg)) (hm z)
    (fun k hk => ((h.mono hk).normal.tangent (normal_smooth hf)
      (normal_smooth hg)) z k le_rfl)
  have he : J n (eU E) (W.mixedPart f) (0,z) - J n (eU E) (W.mixedPart g) (0,z) =
      J n (eU E) (tangent (normal f)) (0,z) (W.b (graph f (0,z))) -
      J n (eU E) (tangent (normal g)) (0,z) (W.b (graph f (0,z))) := hb
  have hn {w : Tube E → F} (hw : ContDiff ℝ ∞ w) :
      jetU n (normal w) = jetU (n+1) w := by
    funext t
    rw [jetU_eq (normal_smooth hw), jetU_eq hw]
    rfl
  rw [he, (hc z).2, J_tangent (normal_smooth hf), J_tangent (normal_smooth hg),
    hn hf, hn hg, show ((-2:ℝ),(0:E)) = (-2:ℝ) • ((1:ℝ),(0:E)) by simp [Prod.smul_mk],
    map_smul, map_smul, smul_sub]
  rfl

theorem tangential_variation (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Through (n+1) f g) (z : ℝ × E) :
    J (n+1) (eU E) (W.q ∘ augment f) (0,z) - J (n+1) (eU E) (W.q ∘ augment g) (0,z) =
      fderiv ℝ W.q (augment f (0,z)) (0,jetU (n+2) f z - jetU (n+2) g z) := by
  rw [J_comp_top W.hq (augment_smooth hf) (augment_smooth hg) (h.augment hf hg z)]
  have hp {w : Tube E → F} (hw : ContDiff ℝ ∞ w) :
      J (n+1) (eU E) (augment w) (0,z) =
        (J (n+1) (eU E) (state w) (0,z), jetU (n+2) w z) := by
    rw [jetU_eq hw]
    exact J_prod (state_smooth hw) (normal_smooth hw) _ _ _
  rw [hp hf, hp hg, h.state hf hg z _ le_rfl, Prod.mk_sub_mk, sub_self]

theorem decompose (hf : ContDiff ℝ ∞ f) (n : ℕ) (z : ℝ × E) :
    jetU n (W.op f) z = J n (eU E) (W.purePart f) (0,z) +
      J n (eU E) (W.mixedPart f) (0,z) + J n (eU E) (W.q ∘ augment f) (0,z) := by
  rw [jetU_eq (W.op_smooth hf)]
  have hl := W.pure_smooth hf
  have hr := W.mixed_smooth hf
  exact (J_add (hl.add hr) (W.hq.comp (augment_smooth hf)) n (eU E) (0,z)).trans
    (congrArg (· + J n (eU E) (W.q ∘ augment f) (0,z)) (J_add hl hr _ _ _))

/-- Exact difference equation for the order n+2 unknown, given all lower
orders. No estimates on the unresolved highest jet are needed. -/
theorem variation (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Through (n+1) f g) (hc : W.NullLeg f) (z : ℝ × E) :
    jetU (n+1) (W.op f) z - jetU (n+1) (W.op g) z =
      W.matrix (n+1) f z (jetU (n+2) f z - jetU (n+2) g z) -
        (2:ℝ) • (D (1,0) (jetU (n+2) f) z - D (1,0) (jetU (n+2) g) z) := by
  rw [W.decompose hf, W.decompose hg, add_sub_add_comm, add_sub_add_comm,
    W.pure_variation hf hg h hc, W.mixed_variation hf hg h hc,
    W.tangential_variation hf hg h, neg_smul, add_assoc, add_comm (-_),
    ← add_assoc, ← sub_eq_add_neg]
  rfl

theorem congruent (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Through (n+1) f g) (hc : W.NullLeg f) : jetU n (W.op f) = jetU n (W.op g) := by
  cases n with
  | zero =>
    funext z
    have he : W.mixedPart f (0,z) = W.mixedPart g (0,z) := by
      unfold mixedPart
      rw [((h.normal.tangent (normal_smooth hf) (normal_smooth hg)) z).val,
        ((h.graph hf hg) z).val]
    change W.op f (0,z) = W.op g (0,z)
    unfold op purePart
    rw [(hc z).1, ((W.transfer (f := g) (g := f)
      (n := 1) (fun y k hk => (h y k hk).symm) hc) z).1, zero_smul, zero_smul, he,
      ((h.augment hf hg) z).val]
  | succ n =>
    funext z
    have hv := W.variation hf hg (h.mono (Nat.le_succ (n+1))) hc z
    rw [(through_iff hf hg).mp h (n+2) le_rfl, sub_self, sub_self, map_zero,
      smul_zero, sub_zero] at hv
    exact sub_eq_zero.mp hv

theorem through_op (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Through (n+1) f g) (hc : W.NullLeg f) : Through n (W.op f) (W.op g) := by
  rw [through_iff (W.op_smooth hf) (W.op_smooth hg)]
  exact fun k hk => W.congruent hf hg (h.mono (Nat.succ_le_succ hk)) hc

end Wave

end Reduction

end

end NullPenrose.Characteristic.Goursat
