module

public import NullPenrose.Characteristic.QuasilinearSystem

/-!
# Bounds for the differentiated principal and source terms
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

variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {N k l : ℕ} [NeZero N] {B X C R : ℝ}

structure Tame (k l : ℕ) (w : Grid N → G) (C X : ℝ) : Prop where
  low : SupBound l w C
  high : MeanBound k w (C*(1+X))

structure State (k l : ℕ) (w : Grid N → F) (R X : ℝ) : Prop where
  low : SupBound l w R
  small : SupBound l w (8*X)
  high : MeanBound k w X

variable {w : Grid N → F} {Y : Grid N → G}

theorem State.low_min (h : State k l w R X) : SupBound l w (min R (8*X)) :=
  fun s hs i => le_min (h.low s hs i) (h.small s hs i)

theorem State.pair (h : State k l w R X) (hy : State k l Y R B) :
    State k l (fun i => (w i,Y i)) R (X+B) := by
  have hx := h.high.nonneg
  have hb := hy.high.nonneg
  exact ⟨(h.low.prod hy.low).weaken le_rfl (by simp),
    (h.small.prod hy.small).weaken le_rfl (max_le (by linarith) (by linarith)),
    h.high.prod hy.high⟩

theorem SupBound.state (h : SupBound k w B) (hl : l ≤ k) (hB : B ≤ R) : State k l w R B :=
  ⟨h.weaken hl hB,h.weaken hl (by linarith [h.nonneg]),h.mean⟩

theorem Tame.weaken (h : Tame k l Y C X) (hX : 0 ≤ X) (hB : C ≤ B) :
    Tame k l Y B X :=
  ⟨h.low.weaken le_rfl hB,h.high.weaken le_rfl
    (mul_le_mul_of_nonneg_right hB (by positivity))⟩

theorem PeriodicField.tame [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    {g : Point × F → G} (h : PeriodicField g) (a b R : ℝ) (k l : ℕ) (hk : k ≤ 2*l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b,
      ∀ (w : Grid N → F) (X : ℝ), State k l w R X → Tame k l (sample g t w) C X := by
  obtain ⟨L,hL,h₁⟩ := h.sample_sup a b R l
  obtain ⟨M,_,h₂⟩ := h.sample_mean a b R k l hk
  refine ⟨max L M,hL.trans_le (le_max_left _ _),?_⟩
  intro N _ t ht w X hw
  have hx := hw.high.nonneg
  exact ⟨(h₁ N t ht w hw.low).weaken le_rfl (le_max_left _ _),
    (h₂ N t ht w X hw.low hw.high).weaken le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

def tameCost (k : ℕ) (C R : ℝ) := 2^k * C * (9+R)

theorem tameCost_nonneg (k : ℕ) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ tameCost k C R := by unfold tameCost; positivity

private theorem tameCost_bound (k : ℕ) (hC : 0 ≤ C) (hX : 0 ≤ X) :
    2^k * (C*X+min R (8*X)*(C*(1+X))) ≤ tameCost k C R * X := by
  have he : min R (8*X) * (1+X) ≤ 8*X+R*X := by
    rw [mul_add,mul_one]
    exact add_le_add (min_le_right _ _) (mul_le_mul_of_nonneg_right (min_le_left _ _) hX)
  calc
    _ = 2^k * C * (X + min R (8*X) * (1+X)) := by ring
    _ ≤ 2^k * C * (X + (8*X+R*X)) := by gcongr
    _ = _ := by unfold tameCost; ring

theorem Tame.applied {M : Grid N → F →L[ℝ] G} (h : Tame k l M C X)
    (hk : k ≤ 2*l) (hw : State k l w R X) :
    MeanBound k (act M w) (tameCost k C R * X) :=
  (h.high.applied (by omega : k ≤ 2*l+1) hw.high h.low hw.low_min).weaken
    le_rfl (tameCost_bound k h.low.nonneg hw.high.nonneg)

theorem Tame.commutator {M : Grid N → F →L[ℝ] G} (h : Tame k l M C X)
    (hk : k ≤ 2*l) (hw : State k l w R X)
    (j : Axis) (s : List Axis) (hs : s.length ≤ k) :
    rms (jet s (act M (central j w)) - act M (central j (jet s w))) ≤ tameCost k C R * X :=
  (h.high.commutator hk hw.high h.low hw.low_min j s hs).trans
    (tameCost_bound k h.low.nonneg hw.high.nonneg)

end NullPenrose.Characteristic.Quasilinear
