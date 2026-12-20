module

public import NullPenrose.Characteristic.QuasilinearGrid
public import NullPenrose.Characteristic.QuasilinearRms

/-!
# A uniform discrete Sobolev estimate on the periodic three-grid

On each coordinate circle a telescoping sum bounds the value by
the means of the field norm and the norm of its forward difference.
Three iterations give eight terms, each controlled by one square mean.
The constant is independent of the mesh size and of the target space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear

open Finset

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : ℕ} [NeZero N]

namespace QuasilinearSobolev

private lemma npos (N : ℕ) [NeZero N] : (0:ℝ) < N :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))

private def mean (j : Axis) (f : Grid N → ℝ) (i : Grid N) :=
  (∑ a : ZMod N, f (i + Pi.single j a)) / (N:ℝ)

private lemma mean_mono (j : Axis) {f g : Grid N → ℝ} (h : f ≤ g) :
    mean j f ≤ mean j g := by
  intro i
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (by positivity)

private lemma mean_add (j : Axis) (f g : Grid N → ℝ) :
    mean j (f + g) = mean j f + mean j g := by
  ext i
  simp [mean,sum_add_distrib,add_div]

private lemma mean_sum (j : Axis) (f : Grid N → ℝ) :
    ∑ i, mean j f i = ∑ i, f i := by
  have he (a : ZMod N) : ∑ i, f (i + Pi.single j a) = ∑ i, f i :=
    Fintype.sum_equiv (Equiv.addRight (Pi.single j a)) _ _ (fun _ => rfl)
  unfold mean
  rw [← Finset.sum_div,Finset.sum_comm]
  simp only [he,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (npos N).ne'

private lemma mean_invariant (j : Axis) (f : Grid N → ℝ) (i : Grid N) (a : ZMod N) :
    mean j f (i + Pi.single j a) = mean j f i := by
  unfold mean
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
  change f ((i + Pi.single j a) + Pi.single j b) = f (i + Pi.single j (a + b))
  rw [Pi.single_add,add_assoc]

private lemma mean_transfer (j : Axis) {f : Grid N → ℝ} {z : Grid N}
    (h : ∀ i, f (i+z) = f i) (i : Grid N) : mean j f (i+z) = mean j f i := by
  unfold mean
  congr 1
  exact sum_congr rfl fun b _ => by rw [add_right_comm,h]

private def full (f : Grid N → ℝ) := mean 0 (mean 1 (mean 2 f))

private lemma full_constant (f : Grid N → ℝ) (i k : Grid N) :
    full f i = full f k := by
  let z := i-k
  have he : i = ((k + Pi.single 0 (z 0)) + Pi.single 1 (z 1)) + Pi.single 2 (z 2) := by
    ext j
    fin_cases j <;> simp [z]
  have h₂ (x : Grid N) : full f (x + Pi.single 2 (z 2)) = full f x :=
    mean_transfer 0 (mean_transfer 1 (fun _ => mean_invariant 2 f _ _)) x
  have h₁ (x : Grid N) : full f (x + Pi.single 1 (z 1)) = full f x :=
    mean_transfer 0 (fun _ => mean_invariant 1 (mean 2 f) _ _) x
  calc full f i = _ := congrArg (full f) he
    _ = full f k := by rw [h₂,h₁]; exact mean_invariant 0 _ _ _

omit [NormedSpace ℝ F] in
private lemma full_bound (u : Grid N → F) (i : Grid N) :
    full (fun x => ‖u x‖) i ≤ rms u := by
  let f := fun i => ‖u i‖
  have he : (Fintype.card (Grid N):ℝ) * full f i = ∑ j, f j := by
    calc
      _ = ∑ _j : Grid N, full f i := by simp
      _ = ∑ j, full f j := sum_congr rfl fun j _ => full_constant f i j
      _ = _ := by unfold full; rw [mean_sum,mean_sum,mean_sum]
  apply (mul_le_mul_iff_right₀ (grid_card_pos N)).mp
  rw [he]
  have h := sum_pair_le u (fun _ => (1:ℝ))
  have hm : rms (fun _ : Grid N => (1:ℝ)) ≤ 1 := rms_le_of_forall (by simp)
  have hh := h.trans (mul_le_of_le_one_right
    (mul_nonneg (grid_card_pos N).le (rms_nonneg u)) hm)
  simpa [f] using hh

private lemma osc (j : Axis) (u : Grid N → F) (i : Grid N) (a : ZMod N) :
    ‖u (i + Pi.single j a) - u i‖ ≤ mean j (fun z => ‖diff j u z‖) i := by
  let f := fun k : ℕ => u (i + Pi.single j (k:ZMod N))
  have he : u (i + Pi.single j a) - u i = ∑ k ∈ range a.val, (f (k+1)-f k) := by
    rw [sum_range_sub f]
    simp [f]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  unfold mean
  rw [le_div_iff₀' (npos N),Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun k : ℕ => (k:ZMod N)) ?_
    (subset_univ _) ?_ (fun _ _ _ => norm_nonneg _)
  · intro k hk l hl h
    have hk' : k < N := (mem_range.mp hk).trans a.val_lt
    have hl' : l < N := (mem_range.mp hl).trans a.val_lt
    simpa only [ZMod.val_natCast_of_lt hk',ZMod.val_natCast_of_lt hl'] using
      congrArg ZMod.val h
  intro k _
  simp only [diff,norm_smul,Real.norm_eq_abs,Nat.abs_cast,f,Nat.cast_add,Nat.cast_one,
    Pi.single_add,add_assoc,le_refl]

private def magnitude (u : Grid N → F) (i : Grid N) := ‖u i‖

private lemma line (j : Axis) (u : Grid N → F) :
    magnitude u ≤ mean j (magnitude u) + mean j (magnitude (diff j u)) := by
  intro i
  let A := mean j (magnitude (diff j u)) i
  have he (a : ZMod N) : magnitude u i - A ≤ magnitude u (i+Pi.single j a) := by
    have h := osc j u i a
    have ht := norm_sub_le (u (i+Pi.single j a)) (u (i+Pi.single j a)-u i)
    rw [sub_sub_cancel] at ht
    exact sub_le_iff_le_add.mpr (ht.trans (add_le_add le_rfl h))
  change magnitude u i ≤ _ + A
  rw [← sub_le_iff_le_add,mean,le_div_iff₀' (npos N)]
  have hf := sum_le_sum (s := univ) fun a _ => he a
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] using hf

private lemma two_axes (u : Grid N → F) (i : Grid N) :
    mean 0 (mean 1 (magnitude u)) i ≤ rms u + rms (diff 2 u) := by
  have h := mean_mono 0 (mean_mono 1 (line 2 u)) i
  rw [mean_add,mean_add] at h
  exact h.trans (add_le_add (full_bound u i) (full_bound (diff 2 u) i))

private lemma one_axis (u : Grid N → F) (i : Grid N) :
    mean 0 (magnitude u) i ≤ (rms u + rms (diff 2 u)) +
      (rms (diff 1 u) + rms (diff 2 (diff 1 u))) := by
  have h := mean_mono 0 (line 1 u) i
  rw [mean_add] at h
  exact h.trans (add_le_add (two_axes u i) (two_axes (diff 1 u) i))

end QuasilinearSobolev

open QuasilinearSobolev in
/-- The constant eight holds for every target norm and every periodic
mesh, including the one-point grid. Only eight ordered jets are needed. -/
theorem sobolev {u : Grid N → F} {B : ℝ}
    (h : ∀ w : List Axis, w.length ≤ 3 → rms (jet w u) ≤ B) (i : Grid N) :
    ‖u i‖ ≤ 8*B := by
  have he := (line 0 u i).trans (add_le_add (one_axis u i) (one_axis (diff 0 u) i))
  refine he.trans ?_
  have hh := add_le_add
    (add_le_add (add_le_add (h [] (by decide)) (h [2] (by decide)))
      (add_le_add (h [1] (by decide)) (h [2,1] (by decide))))
    (add_le_add (add_le_add (h [0] (by decide)) (h [2,0] (by decide)))
      (add_le_add (h [1,0] (by decide)) (h [2,1,0] (by decide))))
  exact hh.trans_eq (by ring)

end NullPenrose.Characteristic.Quasilinear
