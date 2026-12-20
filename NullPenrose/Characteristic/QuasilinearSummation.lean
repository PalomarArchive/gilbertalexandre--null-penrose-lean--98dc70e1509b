module

public import NullPenrose.Characteristic.QuasilinearEquation

/-!
# Discrete symmetric integration by parts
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

def pairSum (M : Grid N → Bilinear F) (u w : Grid N → F) : ℝ :=
  (∑ i, M i (u i) (w i)) / Fintype.card (Grid N)

variable (M : Grid N → Bilinear F) (u w : Grid N → F) {C μ : ℝ}

theorem pairSum_le (hM : ∀ i, ‖M i‖ ≤ C) : pairSum M u w ≤ C * rms u * rms w := by
  have hC := (norm_nonneg (M 0)).trans (hM 0)
  refine (div_le_iff₀' (grid_card_pos N)).mpr ?_
  calc
    _ ≤ ∑ i, C * (‖u i‖ * ‖w i‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he := ((M i).le_opNorm (u i)).trans
        (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
      rw [← mul_assoc]
      exact (le_abs_self _).trans (((M i (u i)).le_opNorm (w i)).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_pair_le u w) hC).trans_eq (by ring)

theorem pairSum_coercive (hM : ∀ i x, μ * ‖x‖^2 ≤ M i x x) :
    μ * rms u ^ 2 ≤ pairSum M u u := by
  rw [rms_sq,pairSum,← mul_div_assoc,Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hM i _)
    (grid_card_pos N).le

theorem pairSum_add (z : Grid N → F) :
    pairSum M (u+w) z = pairSum M u z + pairSum M w z := by
  simp only [pairSum,Pi.add_apply,map_add,add_apply,Finset.sum_add_distrib,add_div]

theorem pairSum_sum {ι : Type*} (s : Finset ι) (z : ι → Grid N → F) :
    pairSum M (∑ j ∈ s, z j) u = ∑ j ∈ s, pairSum M (z j) u := by
  simp only [pairSum,Finset.sum_apply,map_sum,sum_apply,← Finset.sum_div]
  rw [Finset.sum_comm]

omit [NeZero N] in
theorem central_formula (j : Axis) (i : Grid N) :
    central j u i = ((N:ℝ)/2) • (u (i+Pi.single j 1) - u (i-Pi.single j 1)) := by
  rw [central,diff,diff,sub_add_cancel,← smul_add]
  rw [show u (i+Pi.single j 1) - u i + (u i - u (i-Pi.single j 1)) =
    u (i+Pi.single j 1) - u (i-Pi.single j 1) by abel,smul_smul]
  ring_nf

theorem symmetric_parts (j : Axis) (hs : ∀ i x y, M i x y = M i y x) :
    2 * pairSum M (central j u) u =
      pairSum (-diff j M) (shift (Pi.single j 1) u) u := by
  let e : Grid N := Pi.single j 1
  have hsum :
      (∑ i, M i (u (i-e)) (u i)) = ∑ i, M (i+e) (u (i+e)) (u i) := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight e) _ _ ?_
    intro i
    rw [Equiv.coe_addRight,add_sub_cancel_right,hs]
  simp only [pairSum,central_formula,map_smul,smul_apply,smul_eq_mul,map_sub,sub_apply,
    Pi.neg_apply,neg_apply,diff,shift]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  dsimp [e] at hsum
  rw [hsum]
  ring

theorem symmetric_bound (j : Axis) (hs : ∀ i x y, M i x y = M i y x)
    (hM : ∀ i, ‖diff j M i‖ ≤ C) :
    2 * pairSum M (central j u) u ≤ C * rms u ^ 2 := by
  rw [symmetric_parts M u j hs]
  refine (pairSum_le _ _ _ (C := C) ?_).trans_eq ?_
  · intro i
    exact (norm_neg (diff j M i)).le.trans (hM i)
  rw [rms_shift_eq,sq,mul_assoc]

def weighted (A : MatrixField F) (S : Point × F → Bilinear F) (j : Axis)
    (z : Point × F) : Bilinear F := (S z).comp (A j z)

theorem System.weighted (h : System A f S a b ρ) (j : Axis) :
    PeriodicField (Quasilinear.weighted A S j) := by
  refine ⟨h.weight.smooth.clm_comp (h.matrix j).smooth,?_⟩
  intro p z y
  rw [Quasilinear.weighted,Quasilinear.weighted,h.weight.periodic,(h.matrix j).periodic]

theorem System.advect_bound (h : System A f S a b ρ) (ht : t ∈ Icc a b)
    (hw : ∀ i, ‖w i‖ ≤ ρ)
    (hb : ∀ j i, ‖diff j (sample (Quasilinear.weighted A S j) t w) i‖ ≤ C) :
    2 * pairSum (sample S t w) (advect A t w u) u ≤ 3 * C * rms u ^ 2 := by
  rw [advect,pairSum_sum,Finset.mul_sum]
  have ha (j : Axis) :
      2 * pairSum (sample S t w) (act (sample (A j) t w) (central j u)) u ≤
        C * rms u ^ 2 :=
    symmetric_bound (sample (Quasilinear.weighted A S j) t w) u j
      (fun i x y => h.principal (t,gridPoint i) ht _ (hw i) j x y) (hb j)
  refine (Finset.sum_le_sum fun j _ => ha j).trans_eq ?_
  simp [Axis]
  ring

end NullPenrose.Characteristic.Quasilinear
