module

public import NullPenrose.Restart.CornerExhaustion

/-!
# Simultaneous wave-jet recursion on the two characteristic legs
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

def exchange (f : Tube E → F) (p : Tube E) := f (p.2.1,p.1,p.2.2)

theorem exchange_smooth {f : Tube E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (exchange f) := by unfold exchange; fun_prop

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem exchange_exchange (f : Tube E → F) : exchange (exchange f) = f := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem jetU_exchange (f : Tube E → F) (k : ℕ) : jetU k (exchange f) = jetV k f := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem jetV_exchange (f : Tube E → F) (k : ℕ) : jetV k (exchange f) = jetU k f := rfl

theorem Through.symm {f g : Tube E → F} {n : ℕ} (h : Through n f g) : Through n g f :=
  fun z k hk => (h z k hk).symm

theorem Through.trans {f g h : Tube E → F} {n : ℕ}
    (h₁ : Through n f g) (h₂ : Through n g h) : Through n f h :=
  fun z k hk => (h₁ z k hk).trans (h₂ z k hk)

namespace Wave

/-- Two presentations of the same nonlinear system, one for each orientation. -/
def Dual (W V : Wave E F) : Prop :=
  ∀ f, ContDiff ℝ ∞ f → V.op (exchange f) = exchange (W.op f)

variable {W V : Wave E F} {f g : Tube E → F} {n : ℕ}

theorem Dual.symm (h : W.Dual V) : V.Dual W := by
  intro f hf
  exact congrArg exchange (h (exchange f) (exchange_smooth hf)).symm

theorem Dual.congruent (h : W.Dual V) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : V.NullLeg (exchange f)) (he : ∀ k ≤ n+1, jetV k f = jetV k g) :
    jetV n (W.op f) = jetV n (W.op g) := by
  have h' := exchange_smooth hf
  have h'' := exchange_smooth hg
  have hm : Through (n+1) (exchange f) (exchange g) := (through_iff h' h'').mpr he
  rw [← jetU_exchange, ← jetU_exchange, ← h f hf, ← h g hg]
  exact V.congruent h' h'' hm hc

/-- The characteristic conditions involve values only and thus survive
every higher-order correction. -/
structure Prepared (W V : Wave E F) where
  u : Tube E → F
  smooth : ContDiff ℝ ∞ u
  first : W.NullLeg u
  second : V.NullLeg (exchange u)

structure Advances (f g : Prepared W V) (n : ℕ) : Prop where
  retain : Through (n+1) f.u g.u
  extend : jetU (n+1) (W.op g.u) = 0
  opposite : ∀ k, (∀ j < k, jetV j (W.op f.u) = 0) → jetV k g.u = jetV k f.u

section

variable [CompleteSpace F]

theorem Prepared.advance (f : Prepared W V) (n : ℕ) : ∃ g, Advances f g n := by
  obtain ⟨g, hg, hm, hz, hr⟩ := W.step f.smooth f.first n
  have hc := W.transfer hm.symm f.first
  have he : Through 0 (exchange g) (exchange f.u) := by
    rw [through_iff (exchange_smooth hg) (exchange_smooth f.smooth)]
    intro k hk
    exact hr k (fun j hj => (by omega : False).elim)
  exact ⟨⟨g,hg,hc,V.transfer he f.second⟩,hm,hz,hr⟩

theorem sequence (f : Prepared W V) :
    ∃ G : ℕ → Prepared W V, G 0 = f ∧ ∀ n, Advances (G n) (G (n+1)) n := by
  choose S hS using fun n (u : Prepared W V) => u.advance n
  exact ⟨fun n => Nat.rec f S n, rfl, fun n => hS n _⟩

end

variable {G : ℕ → Prepared W V} (hs : ∀ n, Advances (G n) (G (n+1)) n)

include hs

theorem stabilized {i j : ℕ} (h : i ≤ j) : Through (i+1) (G i).u (G j).u := by
  induction j, h using Nat.le_induction with
  | base => exact Through.refl _
  | succ j hij ih => exact ih.trans ((hs j).retain.mono (Nat.succ_le_succ hij))

theorem opposite (hd : W.Dual V) (m k : ℕ)
    (h₀ : ∀ j < k, jetV j (W.op (G 0).u) = 0) :
    jetV k (G m).u = jetV k (G 0).u := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    refine ((hs m).opposite k ?_).trans (ih k h₀)
    intro j hj
    refine (hd.congruent (G m).smooth (G 0).smooth (G m).second (n := j) ?_).trans (h₀ j hj)
    intro i hi
    exact ih i fun l hl => h₀ l (by omega)

theorem compatible {u : Tube E → F} (hu : ContDiff ℝ ∞ u)
    (he : ∀ k, jetU k u = jetU k (G k).u) (n : ℕ) : Through (n+1) (G n).u u := by
  rw [through_iff (G n).smooth hu]
  intro k hk
  rw [he]
  by_cases h : k ≤ n
  · exact ((through_iff (G k).smooth (G n).smooth).mp
      (stabilized hs h) k (Nat.le_succ k)).symm
  · have : k = n+1 := by omega
    subst k
    exact (through_iff (G n).smooth (G (n+1)).smooth).mp (hs n).retain _ le_rfl

theorem residual_zero {u : Tube E → F} (hu : ContDiff ℝ ∞ u)
    (he : ∀ k, jetU k u = jetU k (G k).u) (h₀ : jetU 0 (W.op (G 0).u) = 0)
    (n : ℕ) : jetU n (W.op u) = 0 := by
  rw [← W.congruent (G n).smooth hu (compatible hs hu he n) (G n).first]
  cases n with
  | zero => exact h₀
  | succ n => exact (hs n).extend

theorem increment_zero (hd : W.Dual V) (k : ℕ)
    (h₀ : ∀ j < k, jetV j (W.op (G 0).u) = 0) (m : ℕ) (x : E) :
    J k (1,0) (jetU m (fun p => (G m).u p - (G 0).u p)) (0,x) = 0 := by
  refine opposite_zeros ((G m).smooth.sub (G 0).smooth) ?_ m x
  funext z
  change jetV k (fun p => (G m).u p - (G 0).u p) z = 0
  rw [jetV_sub (G m).smooth (G 0).smooth, opposite hs hd m k h₀, sub_self]

theorem realize [FiniteDimensional ℝ E] [CompleteSpace F] (hd : W.Dual V) :
    ∃ u, ContDiff ℝ ∞ u ∧ (∀ k, jetU k u = jetU k (G k).u) ∧
      ∀ k, (∀ j < k, jetV j (W.op (G 0).u) = 0) → jetV k u = jetV k (G 0).u := by
  let a := fun m => jetU m (fun p => (G m).u p - (G 0).u p)
  have ha (m) : ContDiff ℝ ∞ (a m) := jetU_smooth ((G m).smooth.sub (G 0).smooth) _
  obtain ⟨H,hH,hu,hv⟩ := extend_family ha
  refine ⟨fun p => (G 0).u p + H p, (G 0).smooth.add hH, ?_, ?_⟩
  · intro k
    funext z
    rw [jetU_add (G 0).smooth hH, hu]
    unfold a
    rw [jetU_sub (G k).smooth (G 0).smooth]
    abel
  · intro k hk
    have hz : jetV k H = 0 :=
      hv k fun j hj => increment_zero hs hd j fun l hl => hk l (hl.trans_le hj)
    funext z
    rw [jetV_add (G 0).smooth hH, hz, Pi.zero_apply, add_zero]

omit hs

variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem solve_leg (hd : W.Dual V) (f : Prepared W V) (h₀ : jetU 0 (W.op f.u) = 0) :
    ∃ u, ContDiff ℝ ∞ u ∧ Through 1 f.u u ∧ (∀ k, jetU k (W.op u) = 0) ∧
      ∀ k, (∀ j < k, jetV j (W.op f.u) = 0) → jetV k u = jetV k f.u := by
  obtain ⟨G, hg, hs⟩ := sequence f
  subst f
  obtain ⟨u,hu,he,hv⟩ := realize hs hd
  exact ⟨u,hu,compatible hs hu he 0,residual_zero hs hu he h₀,hv⟩

/-- Formal solution through all orders on both characteristic legs. The
second solve keeps the entire first family of jets. In particular, the
mixed corner equations are consequences of the two transport recursions. -/
theorem solve_corner (hd : W.Dual V) (hf : ContDiff ℝ ∞ f)
    (h₁ : W.NullLeg f) (h₂ : V.NullLeg (exchange f))
    (hu : jetU 0 (W.op f) = 0) (hv : jetV 0 (W.op f) = 0) :
    ∃ u, ContDiff ℝ ∞ u ∧ Through 1 f u ∧ Through 1 (exchange f) (exchange u) ∧
      (∀ k, jetU k (W.op u) = 0) ∧ ∀ k, jetV k (W.op u) = 0 := by
  obtain ⟨g,hg,hgu,he,hr⟩ := solve_leg hd ⟨f,hf,h₁,h₂⟩ hu
  have hgv : Through 1 (exchange f) (exchange g) := by
    rw [through_iff (exchange_smooth hf) (exchange_smooth hg)]
    intro k hk
    exact (hr k (fun j hj => by rw [show j = 0 by omega]; exact hv)).symm
  have hz : jetU 0 (V.op (exchange g)) = 0 := by
    rw [hd g hg, jetU_exchange, ← hd.congruent hf hg h₂ (n := 0)
      ((through_iff (exchange_smooth hf) (exchange_smooth hg)).mp hgv)]
    exact hv
  obtain ⟨w,hw,hwv,hh,hr'⟩ := solve_leg hd.symm
    ⟨exchange g,exchange_smooth hg,V.transfer hgv.symm h₂,W.transfer hgu.symm h₁⟩ hz
  have hu' := exchange_smooth hw
  have hwu (k : ℕ) : Through k g (exchange w) := by
    rw [through_iff hg hu']
    intro j _
    refine (hr' j ?_).symm
    intro i _
    change jetV i (V.op (exchange g)) = 0
    rw [hd g hg, jetV_exchange, he]
  refine ⟨exchange w,hu',hgu.trans (hwu 1),hgv.trans hwv,?_,?_⟩
  · intro k
    rw [← W.congruent hg hu' (hwu (k+1)) (W.transfer hgu.symm h₁), he]
  · intro k
    rw [hd.symm w hw, jetV_exchange, hh]

end Wave

end Reduction

end

end NullPenrose.Characteristic.Goursat
