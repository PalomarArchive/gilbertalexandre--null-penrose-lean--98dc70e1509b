module

public import NullPenrose.Characteristic.QuasilinearWaveSlab
public import NullPenrose.Restart.CornerNormalize

/-!
# Recovering the exact characteristic equation after Cauchy perturbation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Reduction
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}

variable {R : Reduced Plane F} {f g : Slice → F} {B : ℝ → Slice → F}
variable {U V L ε δ c : ℝ} {K : Set Plane} {q : Slice}

theorem differential_bound (h : ‖firstJet w p‖ ≤ δ) : ‖fderiv ℝ w p‖ ≤ 4 * δ := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans h
  have h₁ := (norm_snd_le (firstJet w p)).trans h
  have hdir (i : Slot) : ‖fderiv ℝ w p (direction i)‖ ≤ δ := by
    cases i using Fin.cases with
    | zero => exact (norm_fst_le _).trans h₁
    | succ j => exact (norm_le_pi_norm _ j).trans ((norm_snd_le _).trans h₁)
  have hco (x : Point) (i : Slot) : ‖coords x i‖ ≤ ‖x‖ := by
    cases i using Fin.cases with
    | zero => exact norm_fst_le x
    | succ j => exact (norm_le_pi_norm x.2 j).trans (norm_snd_le x)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  conv_lhs => rw [← decompose x,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Slot, ‖x‖ * δ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul,norm_smul]
      exact mul_le_mul (hco x i) (hdir i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Slot]; ring

theorem Equation.Solves.c1_pullback {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Equation F W} {v : Point → W} (h : Q.Solves v a b c δ w)
    (A : E →L[ℝ] Point) {x : E} (hp : A x ∈ region a b) :
    ContDiffAt ℝ ∞ (w ∘ A) x ∧ ‖(w ∘ A) x‖ ≤ δ ∧
      ‖fderiv ℝ (w ∘ A) x‖ ≤ 4 * δ * ‖A‖ := by
  have hw := h.smooth _ hp
  have hd := h.small _ hp
  refine ⟨hw.comp x A.contDiff.contDiffAt,(norm_fst_le _).trans hd,?_⟩
  rw [fderiv_comp x (hw.differentiableAt (by simp)) A.differentiableAt,A.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (differential_bound hd) (norm_nonneg _))

/-- At a point where the prescribed forcing cancels the background
residual, the perturbed section solves the original characteristic equation. -/
theorem recover_at (P : Principal F) (hL : 0 < L) (hg : ContDiff ℝ ∞ g)
    (hw : ContDiffAt ℝ ∞ w (encode L q))
    (h₀ : lapse L (P.metric (q,g q)) ∈ Icc 1 3)
    (h₁ : lapse L (P.metric (q,g q+w (encode L q))) ∈ Icc 1 3)
    (he : (P.normalized L).op (g ∘ decode L + w) (encode L q) =
      (P.normalized L).op (g ∘ decode L) (encode L q) +
        P.factor L (encode L q,g q) • P.op g q) :
    P.op (g + w ∘ encode L) q = 0 := by
  have hu : ContDiffAt ℝ ∞ (g ∘ decode L) (encode L q) :=
    (hg.comp (decode L).contDiff).contDiffAt
  have hh : (g ∘ decode L) ∘ encode L = g := by
    funext x
    simp only [Function.comp_apply,decode_encode hL]
  have hm : (g ∘ decode L + w) ∘ encode L = g + w ∘ encode L := by
    funext x
    simp only [Function.comp_apply,Pi.add_apply,decode_encode hL]
  have h₀' : lapse L (P.table L (encode L q,(g ∘ decode L) (encode L q))) ∈ Icc 1 3 := by
    simpa [Principal.table,decode_encode hL] using h₀
  have h₁' : lapse L (P.table L (encode L q,(g ∘ decode L + w) (encode L q))) ∈ Icc 1 3 := by
    simpa [Principal.table,decode_encode hL] using h₁
  rw [P.normalized_op (u := g ∘ decode L + w) hL (hu.add hw) h₁',P.normalized_op hL hu h₀',hm,hh,
    Function.comp_apply,decode_encode hL,neg_add_cancel,neg_eq_zero,smul_eq_zero] at he
  exact he.resolve_left (reciprocal_pos _).ne'

theorem recover_slab (P : Principal F) (hA : Approximation R f g B U V K)
    (hL : 0 < L) (hε : 0 < ε) (hU : ε ≤ U)
    (hw : ((P.normalized L).perturbation (g ∘ decode L)).Interior L
      (fun p => P.factor L (p,g (decode L p)) • B ε (decode L p)) a b 0 δ w)
    (hq : q ∈ Transverse.slab ε V K) (ht : encode L q ∈ region a b)
    (hx : ‖(encode L q).2‖ ≤ 1/4)
    (hr : P.op g q = R.op g q)
    (hs : ∀ y : F, ‖y‖ ≤ δ → lapse L (P.metric (q,g q+y)) ∈ Icc 1 3) :
    P.op (g + w ∘ encode L) q = 0 := by
  have hd : ‖w (encode L q)‖ ≤ δ := (norm_fst_le (firstJet w _)).trans (hw.small _ ht)
  have h₀ := hs 0 ((norm_zero (E := F)).le.trans ((norm_nonneg _).trans hd))
  rw [add_zero] at h₀
  apply recover_at P hL hA.smooth (hw.smooth _ ht) h₀ (hs _ hd)
  have he := hw.op_eq (hA.smooth.comp (decode L).contDiff) ht hx
  have hb : R.op g q = B ε q := sub_eq_zero.mp (hA.vanish ε hε hU hq)
  simpa only [hr,hb,decode_encode hL] using he

end NullPenrose.Characteristic.Quasilinear.Wave
