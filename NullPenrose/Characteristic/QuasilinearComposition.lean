module

public import NullPenrose.Characteristic.QuasilinearSecant

/-!
# Uniform estimates for compositions with smooth periodic coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

universe u

variable {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {N : ℕ} [NeZero N] {k : ℕ} {R X : ℝ} {v : Grid N → F}

theorem supBound_mesh (k : ℕ) :
    SupBound k (fun _ : Grid N => (N:ℝ)⁻¹) 1 := by
  apply supBound_const
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos N)

theorem SupBound.adjacent (h : SupBound k v R) (j : Axis) :
    SupBound k (Quasilinear.adjacent v j) (max 1 R) := by
  exact ((supBound_mesh (N := N) k).prod (h.prod (h.shifted (Pi.single j 1)))).weaken
    le_rfl (by simp)

theorem MeanBound.adjacent (h : MeanBound k v X) (j : Axis) :
    MeanBound k (Quasilinear.adjacent v j) (1+(X+X)) :=
  (supBound_mesh k).mean.prod (h.prod (h.shifted _))

omit [NeZero N] in
theorem SupBound.increment (h : SupBound (k+1) v R) (j : Axis) :
    SupBound k (Quasilinear.increment v j) (max 1 R) :=
  (supBound_const k (norm_step j).le).prod (h.delta le_rfl j)

theorem MeanBound.increment (h : MeanBound (k+1) v X) (j : Axis) :
    MeanBound k (Quasilinear.increment v j) (1+X) :=
  (supBound_const k (norm_step j).le).mean.prod (h.delta le_rfl j)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
variable {g : Point × F → G}

omit [FiniteDimensional ℝ G] in
theorem PeriodicField.bound (h : PeriodicField g) (a b R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, p.1 ∈ Icc a b → ‖p.2‖ ≤ 1 →
      ∀ y, ‖y‖ ≤ R → ‖g (p,y)‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0:Space) 1) |>.prod (isCompact_closedBall (0:F) R)).exists_bound_of_continuousOn
      h.smooth.continuous.continuousOn
  exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun p hp hn y hy =>
    (hC _ ⟨⟨hp,mem_closedBall_zero_iff.mpr hn⟩,mem_closedBall_zero_iff.mpr hy⟩).trans
      (le_max_left _ _)⟩

theorem axis_bound (f : Axis → ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ j, f j ≤ C := by
  obtain ⟨C,hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun j =>
    (hC (mem_range_self _)).trans (le_max_left _ _)⟩

theorem PeriodicField.sample_sup (h : PeriodicField g) (a b R : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, ∀ v : Grid N → F,
      SupBound k v R → SupBound k (sample g t v) C := by
  induction k generalizing F G R with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.bound a b R
    refine ⟨C,hC,fun N _ t ht v hv w hw i => ?_⟩
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    exact hb (t,gridPoint i) ht (gridPoint_norm i) (v i) (hv [] le_rfl i)
  | succ k ih =>
    obtain ⟨C,hC,hb⟩ := h.bound a b R
    choose D hD hD' using fun j => ih (h.divided j) (max 1 R)
    obtain ⟨L,hL,hl⟩ := axis_bound D
    refine ⟨max C (2^k * (L * max 1 R)), hC.trans_le (le_max_left _ _),?_⟩
    intro N _ t ht v hv w hw i
    induction w using List.reverseRecOn with
    | nil =>
      exact (hb (t,gridPoint i) ht (gridPoint_norm i) _ (hv [] (Nat.zero_le _) i)).trans
        (le_max_left _ _)
    | append_singleton w j _ =>
      rw [jet_snoc,h.diff_sample]
      have ha := (hv.weaken (Nat.le_succ k) le_rfl).adjacent j
      have he := ((hD' j N t ht _ ha).weaken le_rfl (hl j)).applied (hv.increment j)
      exact (he w (by simpa using hw) i).trans (le_max_right _ _)

theorem PeriodicField.sample_mean (h : PeriodicField g) (a b R : ℝ) (k l : ℕ)
    (hk : k ≤ 2*l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ t ∈ Icc a b, ∀ (v : Grid N → F) (X : ℝ),
      SupBound l v R → MeanBound k v X → MeanBound k (sample g t v) (C*(1+X)) := by
  induction k generalizing F G R with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h.sample_sup a b R 0
    refine ⟨C,hC,fun N _ t ht v X hv hm => ?_⟩
    exact (hb N t ht v (hv.weaken (Nat.zero_le _) le_rfl)).mean.weaken le_rfl
      (le_mul_of_one_le_right hC.le (le_add_of_nonneg_right hm.nonneg))
  | succ k ih =>
    obtain ⟨C,hC,hb⟩ := h.bound a b R
    choose D _ hD using fun j => ih (h.divided j) (max 1 R) (by omega)
    obtain ⟨D',hD',hd⟩ := axis_bound D
    choose L _ hL using fun j => (h.divided j).sample_sup a b (max 1 R) (l-1)
    obtain ⟨L',hL',hl⟩ := axis_bound L
    let P := max 1 R
    have hP : 0 ≤ P := zero_le_one.trans (le_max_left _ _)
    refine ⟨max C (2^k * (L'+2*P*D')), hC.trans_le (le_max_left _ _),?_⟩
    intro N _ t ht v X hv hm w hw
    have hX := hm.nonneg
    induction w using List.reverseRecOn with
    | nil =>
      have h₁ : rms (sample g t v) ≤ C := rms_le_of_forall fun i =>
        hb (t,gridPoint i) ht (gridPoint_norm i) _ (hv [] (Nat.zero_le _) i)
      exact (h₁.trans (le_mul_of_one_le_right hC.le (le_add_of_nonneg_right hX))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    | append_singleton w j _ =>
      rw [jet_snoc,h.diff_sample]
      have ha := hv.adjacent j
      have h₁ := hD j N t ht _ _ ha ((hm.weaken (Nat.le_succ k) le_rfl).adjacent j)
      have h₂ := hL j N t ht _ (ha.weaken (Nat.sub_le l 1) le_rfl)
      have h₃ := (h₁.weaken le_rfl
        (mul_le_mul_of_nonneg_right (hd j) (by positivity))).applied
          (l := l-1) (by omega) (hm.increment j) (h₂.weaken le_rfl (hl j))
            ((hv.weaken (show l-1+1 ≤ l by omega) le_rfl).increment j)
      refine (h₃ w (by simpa using hw)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      exact le_of_eq (by unfold P; ring)

end NullPenrose.Characteristic.Quasilinear
