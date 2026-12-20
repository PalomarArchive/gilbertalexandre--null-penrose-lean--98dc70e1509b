module

public import NullPenrose.Characteristic.QuasilinearDifference

/-!
# Discrete product estimates at every derivative order
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {N : ℕ}

theorem jet_act_le (P : (Grid N → G) → ℝ)
    (hP : ∀ x y, P (x+y) ≤ P x + P y) (w : List Axis)
    (A : Grid N → F →L[ℝ] G) (u : Grid N → F) {C : ℝ}
    (h : ∀ r s : List Axis, r.length + s.length ≤ w.length → ∀ z : Grid N,
      P (act (jet r A) (shift z (jet s u))) ≤ C) :
    P (jet w (act A u)) ≤ 2^w.length * C := by
  induction w using List.reverseRecOn generalizing A u with
  | nil => simpa using h [] [] (by simp) 0
  | append_singleton w j ih =>
    rw [jet_snoc,diff_act,jet_add]
    refine (hP _ _).trans ((add_le_add (ih A (diff j u) ?_)
      (ih (diff j A) (shift (Pi.single j 1) u) ?_)).trans_eq ?_)
    · intro r s hs z
      rw [← jet_snoc]
      apply h
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · intro r s hs z
      rw [← jet_snoc,jet_shift,shift_shift]
      apply h
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add,pow_succ]
    ring

variable [NeZero N]

theorem jet_commutator_le (w : List Axis)
    (A : Grid N → F →L[ℝ] G) (u : Grid N → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r s : List Axis, r.length + s.length ≤ w.length → 0 < r.length →
      ∀ z : Grid N, rms (act (jet r A) (shift z (jet s u))) ≤ C) :
    rms (jet w (act A u) - act A (jet w u)) ≤ 2^w.length * C := by
  induction w using List.reverseRecOn generalizing u with
  | nil => simpa using hC
  | append_singleton w j ih =>
    rw [jet_snoc,diff_act,jet_add,jet_snoc,add_sub_right_comm]
    refine (rms_add_le _ _).trans ((add_le_add (ih (diff j u) ?_)
      (jet_act_le (C := C) rms rms_add_le w (diff j A) (shift (Pi.single j 1) u) ?_)).trans_eq ?_)
    · intro r s hs hr z
      rw [← jet_snoc]
      apply h _ _ _ hr
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    · intro r s hs z
      rw [← jet_snoc,jet_shift,shift_shift]
      apply h <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega
    simp only [List.length_append,List.length_cons,List.length_nil,zero_add,pow_succ]
    ring

omit [NeZero N] in
theorem central_bound {j : Axis} {u : Grid N → F} {B : ℝ}
    (h : ∀ i, ‖diff j u i‖ ≤ B) (i : Grid N) : ‖central j u i‖ ≤ B := by
  rw [central,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (h _) (h _))) (by norm_num)).trans_eq (by ring)

def SupBound (k : ℕ) (u : Grid N → F) (B : ℝ) :=
  ∀ w : List Axis, w.length ≤ k → ∀ i, ‖jet w u i‖ ≤ B

def MeanBound (k : ℕ) (u : Grid N → F) (B : ℝ) :=
  ∀ w : List Axis, w.length ≤ k → rms (jet w u) ≤ B

variable {k l : ℕ} {u : Grid N → F} {v : Grid N → G} {B C : ℝ}

omit [NeZero N] in
theorem SupBound.nonneg (h : SupBound k u B) : 0 ≤ B :=
  (norm_nonneg _).trans (h [] (Nat.zero_le _) 0)

theorem MeanBound.nonneg (h : MeanBound k u B) : 0 ≤ B :=
  (rms_nonneg _).trans (h [] (Nat.zero_le _))

omit [NeZero N] in
theorem SupBound.weaken (h : SupBound k u B) (hl : l ≤ k) (hC : B ≤ C) : SupBound l u C :=
  fun w hw i => (h w (hw.trans hl) i).trans hC

theorem MeanBound.weaken (h : MeanBound k u B) (hl : l ≤ k) (hC : B ≤ C) : MeanBound l u C :=
  fun w hw => (h w (hw.trans hl)).trans hC

theorem SupBound.mean (h : SupBound k u B) : MeanBound k u B :=
  fun w hw => rms_le_of_forall (h w hw)

omit [NeZero N] in
theorem SupBound.prod (h : SupBound k u B) (h' : SupBound k v C) :
    SupBound k (fun i => (u i,v i)) (max B C) := by
  intro w hw i
  rw [jet_prod,Prod.norm_def]
  exact max_le_max (h w hw i) (h' w hw i)

theorem MeanBound.prod (h : MeanBound k u B) (h' : MeanBound k v C) :
    MeanBound k (fun i => (u i,v i)) (B+C) := by
  intro w hw
  rw [jet_prod]
  exact (rms_prod_le _ _).trans (add_le_add (h w hw) (h' w hw))

omit [NeZero N] in
theorem SupBound.shifted (h : SupBound k u B) (z : Grid N) : SupBound k (shift z u) B := by
  intro w hw i
  rw [jet_shift]
  exact h w hw _

theorem MeanBound.shifted (h : MeanBound k u B) (z : Grid N) : MeanBound k (shift z u) B := by
  intro w hw
  rw [jet_shift,rms_shift_eq]
  exact h w hw

omit [NeZero N] in
theorem SupBound.delta (h : SupBound k u B) (hl : l+1 ≤ k) (j : Axis) :
    SupBound l (diff j u) B := by
  intro w hw i
  rw [jet_diff]
  exact h (j::w) (Nat.succ_le_succ hw |>.trans hl) i

theorem MeanBound.delta (h : MeanBound k u B) (hl : l+1 ≤ k) (j : Axis) :
    MeanBound l (diff j u) B := by
  intro w hw
  rw [jet_diff]
  exact h (j::w) (Nat.succ_le_succ hw |>.trans hl)

omit [NeZero N] in
theorem SupBound.centered (h : SupBound k u B) (hl : l+1 ≤ k) (j : Axis) :
    SupBound l (central j u) B := by
  intro w hw i
  rw [jet_central]
  exact central_bound (h (j::w) (Nat.succ_le_succ hw |>.trans hl)) i

theorem MeanBound.centered (h : MeanBound k u B) (hl : l+1 ≤ k) (j : Axis) :
    MeanBound l (central j u) B := by
  intro w hw
  rw [jet_central]
  exact (rms_central_le _ _).trans (h (j::w) (Nat.succ_le_succ hw |>.trans hl))

omit [NeZero N] in
theorem supBound_const (k : ℕ) {x : F} (hx : ‖x‖ ≤ B) :
    SupBound k (fun _ : Grid N => x) B := by
  intro w hw i
  induction w using List.reverseRecOn with
  | nil => exact hx
  | append_singleton w j _ =>
    have h : diff j (fun _ : Grid N => x) = 0 := by funext _; simp [diff]
    rw [jet_snoc,h,jet_zero,Pi.zero_apply,norm_zero]
    exact (norm_nonneg x).trans hx

omit [NeZero N] in
theorem SupBound.applied {A : Grid N → F →L[ℝ] G} (ha : SupBound k A C)
    (h : SupBound k u B) : SupBound k (act A u) (2^k * (C*B)) := by
  intro w hw i
  have hC := ha.nonneg
  have hB := h.nonneg
  refine (jet_act_le (C := C*B) (fun v => ‖v i‖) (fun _ _ => norm_add_le _ _) w A u ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (by positivity))
  intro r s hrs z
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (ha r (by omega) i) (h s (by omega) (i+z)) (norm_nonneg _) hC)

theorem MeanBound.applied {A : Grid N → F →L[ℝ] G} {B' C' : ℝ} (hk : k ≤ 2*l+1)
    (ha : MeanBound k A C) (h : MeanBound k u B)
    (ha' : SupBound l A C') (h' : SupBound l u B') :
    MeanBound k (act A u) (2^k * (C'*B+B'*C)) := by
  intro w hw
  have hC := ha.nonneg
  have hB := h.nonneg
  have hC' := ha'.nonneg
  have hB' := h'.nonneg
  refine (jet_act_le (C := C'*B+B'*C) rms rms_add_le w A u ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (by positivity))
  intro r s hrs z
  by_cases hr : r.length ≤ l
  · refine (rms_act_left _ _ (ha' r hr)).trans ?_
    rw [rms_shift_eq]
    exact (mul_le_mul_of_nonneg_left (h _ (by omega)) hC').trans
      (le_add_of_nonneg_right (by positivity))
  exact (rms_act_right _ _ (fun i => h' s (by omega) (i+z))).trans
    ((mul_le_mul_of_nonneg_left (ha _ (by omega)) hB').trans
      (le_add_of_nonneg_left (by positivity)))

theorem MeanBound.commutator {A : Grid N → F →L[ℝ] G} {B' C' : ℝ} (hk : k ≤ 2*l)
    (ha : MeanBound k A C) (h : MeanBound k u B)
    (ha' : SupBound l A C') (h' : SupBound l u B')
    (j : Axis) (w : List Axis) (hw : w.length ≤ k) :
    rms (jet w (act A (central j u)) - act A (central j (jet w u))) ≤
      2^k * (C'*B+B'*C) := by
  have hC := ha.nonneg
  have hB := h.nonneg
  have hC' := ha'.nonneg
  have hB' := h'.nonneg
  rw [← jet_central]
  refine (jet_commutator_le (C := C'*B+B'*C) w A _ (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (by positivity))
  intro r s hrs hpos z
  by_cases hr : r.length ≤ l
  · refine (rms_act_left _ _ (ha' r hr)).trans ?_
    rw [rms_shift_eq]
    exact (mul_le_mul_of_nonneg_left
      (h.centered (l := s.length) (by omega) j s le_rfl) hC').trans
      (le_add_of_nonneg_right (by positivity))
  have hh := h'.centered (l := s.length) (by omega) j s le_rfl
  exact (rms_act_right _ _ (fun i => hh (i+z))).trans
    ((mul_le_mul_of_nonneg_left (ha _ (by omega)) hB').trans
      (le_add_of_nonneg_left (by positivity)))

end NullPenrose.Characteristic.Quasilinear
