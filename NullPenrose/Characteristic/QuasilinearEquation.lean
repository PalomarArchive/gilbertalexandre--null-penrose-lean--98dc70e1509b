module

public import NullPenrose.Characteristic.QuasilinearTame

/-!
# The discrete equation and its differentiated remainder
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

universe u

variable {F V : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : MatrixField F} {f : Point × F × V → F} {S : Point × F → Bilinear F}
variable {a b ρ δ ε t : ℝ} {v : Point → V}
variable {N : ℕ} [NeZero N]
variable {k l : ℕ} {C R X B : ℝ} {w : Grid N → F}

def advect (A : MatrixField F) (t : ℝ) (w z : Grid N → F) : Grid N → F :=
  ∑ j, act (sample (A j) t w) (central j z)

def remainder (A : MatrixField F) (f : Point × F × V → F) (v : Point → V)
    (t : ℝ) (w : Grid N → F) (s : List Axis) :=
  jet s (rhs A f v t w) - advect A t w (jet s w)

def pairData (v : Point → V) (t : ℝ) (w : Grid N → F) (i : Grid N) :=
  (w i,data N v t i)

structure Bounds (A : MatrixField F) (f : Point × F × V → F) (v : Point → V)
    (t : ℝ) (w : Grid N → F) (C R X ε : ℝ) (k l : ℕ) : Prop where
  pos : 0 < C
  orders : 1 ≤ l ∧ l ≤ k ∧ k ≤ 2*l
  state : State k l w R X
  data_bound : SupBound k (data N v t) ε
  size : ε ≤ R
  matrix : ∀ j, Tame k l (sample (A j) t w) C X
  source : Tame k l (sample (factor f) t (pairData v t w)) C (X+ε)

theorem System.bounds [FiniteDimensional ℝ F] [FiniteDimensional ℝ V]
    (h : System A f S a b ρ) (k l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ k) (hk : k ≤ 2*l) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b,
      ∀ (w : Grid N → F) (v : Point → V) (X ε : ℝ), State k l w R X →
        SupBound k (data N v t) ε → ε ≤ R → Bounds A f v t w C R X ε k l := by
  choose M _ hM using fun j => (h.matrix j).tame a b R k l hk
  obtain ⟨D,hD,hd⟩ := axis_bound M
  obtain ⟨E,_,he⟩ := h.source.factor.tame a b R k l hk
  refine ⟨max D E,hD.trans_le (le_max_left _ _),?_⟩
  intro N _ t ht w v X ε hw hv hε
  have hx := hw.high.nonneg
  refine ⟨hD.trans_le (le_max_left _ _),⟨hl,hlk,hk⟩,hw,hv,hε,?_,?_⟩
  · exact fun j => (hM j N t ht w X hw).weaken hx ((hd j).trans (le_max_left _ _))
  exact (he N t ht _ _ (hw.pair (hv.state hlk hε))).weaken
    (add_nonneg hx hv.nonneg) (le_max_right _ _)

variable [FiniteDimensional ℝ F]

theorem System.rhs_eq (h : System A f S a b ρ) (ht : t ∈ Icc a b)
    (w : Grid N → F) (v : Point → V) :
    rhs A f v t w = advect A t w w +
      act (sample (factor f) t (pairData v t w)) (pairData v t w) := by
  funext i
  simp only [rhs,Pi.add_apply,advect,Finset.sum_apply,act,sample,pairData,data]
  rw [h.source.factor_apply _ _ (h.zero (t,gridPoint i) ht)]

theorem System.rem_eq (h : System A f S a b ρ) (ht : t ∈ Icc a b)
    (w : Grid N → F) (v : Point → V) (s : List Axis) :
    remainder A f v t w s = (∑ j, (jet s (act (sample (A j) t w) (central j w)) -
      act (sample (A j) t w) (central j (jet s w)))) +
      jet s (act (sample (factor f) t (pairData v t w)) (pairData v t w)) := by
  rw [remainder,h.rhs_eq ht,jet_add,add_sub_right_comm,advect,jet_sum,advect,
    Finset.sum_sub_distrib]

namespace Bounds

variable (h : Bounds A f v t w C R X ε k l)

include h

theorem residual (hs : System A f S a b ρ) (ht : t ∈ Icc a b)
    (s : List Axis) (hl : s.length ≤ k) :
    rms (remainder A f v t w s) ≤ 4*tameCost k C R*(X+ε) := by
  rw [hs.rem_eq ht]
  refine (rms_add_le _ _).trans ?_
  refine (add_le_add ((rms_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (h.matrix j).commutator h.orders.2.2 h.state j s hl))
    (h.source.applied h.orders.2.2 (h.state.pair (h.data_bound.state h.orders.2.1 h.size)) s hl)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he := h.data_bound.nonneg
  have hc := tameCost_nonneg k h.pos.le h.state.low.nonneg
  norm_num [Axis]
  nlinarith [mul_nonneg hc he]

theorem velocity (hs : System A f S a b ρ) (ht : t ∈ Icc a b)
    (hw : SupBound 1 w B) (he : ε ≤ B) (i : Grid N) : ‖rhs A f v t w i‖ ≤ 4*C*B := by
  have hp (j : Axis) := (h.matrix j).low [] (Nat.zero_le _) i
  have hq := h.source.low [] (Nat.zero_le _) i
  have hC := h.pos.le
  have hu (j : Axis) : ‖act (sample (A j) t w) (central j w) i‖ ≤ C*B :=
    ((sample (A j) t w i).le_opNorm _).trans
      (mul_le_mul (hp j) (central_bound (hw [j] le_rfl) i) (norm_nonneg _) hC)
  have hh : ‖pairData v t w i‖ ≤ B := by
    rw [pairData,Prod.norm_def]
    exact max_le (hw [] (Nat.zero_le _) i) ((h.data_bound [] (Nat.zero_le _) i).trans he)
  rw [hs.rhs_eq ht,Pi.add_apply,advect,Finset.sum_apply]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hu j))
    (((sample (factor f) t (pairData v t w) i).le_opNorm _).trans
      (mul_le_mul hq hh (norm_nonneg _) hC))).trans_eq ?_)
  simp [Axis]
  ring

theorem velocity_uniform (hs : System A f S a b ρ) (ht : t ∈ Icc a b) (i : Grid N) :
    ‖rhs A f v t w i‖ ≤ 4*C*R :=
  h.velocity hs ht (h.state.low.weaken h.orders.1 le_rfl) h.size i

theorem velocity_small (hs : System A f S a b ρ) (ht : t ∈ Icc a b) (i : Grid N) :
    ‖rhs A f v t w i‖ ≤ 4*C*(8*X+ε) :=
  h.velocity hs ht (h.state.small.weaken h.orders.1 (le_add_of_nonneg_right h.data_bound.nonneg))
    (le_add_of_nonneg_left (mul_nonneg (by norm_num) h.state.high.nonneg)) i

end Bounds

theorem System.rhs_sup [FiniteDimensional ℝ V] (h : System A f S a b ρ)
    (k : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, ∀ (w : Grid N → F) (v : Point → V),
      SupBound (k+1) w R → SupBound k (data N v t) R → SupBound k (rhs A f v t w) C := by
  choose M _ hM using fun j => (h.matrix j).sample_sup a b R k
  obtain ⟨D,hD,hd⟩ := axis_bound M
  obtain ⟨E,hE,he⟩ := h.source.sample_sup a b R k
  refine ⟨3 * (2^k * (D*R)) + E, by positivity,?_⟩
  intro N _ t ht w v hw hv s hs i
  have hl := hw.weaken (Nat.le_succ k) le_rfl
  have hm (j : Axis) : SupBound k (act (sample (A j) t w) (central j w)) (2^k * (D*R)) :=
    ((hM j N t ht w hl).weaken le_rfl (hd j)).applied (hw.centered le_rfl j)
  have hf := he N t ht (pairData v t w) ((hl.prod hv).weaken le_rfl (by simp))
  have hEq : rhs A f v t w = advect A t w w + sample f t (pairData v t w) := by
    funext z
    simp only [rhs,Pi.add_apply,advect,Finset.sum_apply,act,sample,pairData,data]
  rw [hEq,jet_add,Pi.add_apply,advect,jet_sum,Finset.sum_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hf s hs i))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hm j s hs i)).trans_eq ?_
  simp [Axis]

end NullPenrose.Characteristic.Quasilinear
