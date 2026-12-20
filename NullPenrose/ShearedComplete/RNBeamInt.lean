module

public import NullPenrose.ShearedComplete.RNBundle

/-!
# Absolute convergence and exact truncation of the charged moments
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN

lemma finite_correction {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (he : ∀ s, t < s → f s = g s) :
    (∫ s in Ioi (0:ℝ), f s) = (∫ s in Ioi (0:ℝ), g s) +
      ∫ s in (0:ℝ)..t, f s - g s := by
  have hx : IntegrableOn (fun s => f s - g s) (Ioi 0) := hf.sub hg
  have hz : (∫ s in Ioi t, f s - g s) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (show EqOn (fun s => f s-g s) (fun _ => 0) (Ioi t) from fun _ hs => sub_eq_zero.mpr (he _ hs))]
    simp
  rw [← sub_eq_iff_eq_add',← integral_sub hf hg,intervalIntegral.integral_of_le ht,
    ← Ioc_union_Ioi_eq_Ioi ht,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hx.mono_set (fun _ hs => hs.1)) (hx.mono_set (Ioi_subset_Ioi ht)),
    hz,add_zero]

lemma continuous_tail {f F g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn F (Ici 0)) (hi : ∀ s ∈ Ioo 0 t, f s = F s)
    (hg : IntegrableOn g (Ioi 0)) (he : ∀ s, t < s → f s = g s) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi ht]
  refine IntegrableOn.union ?_ ((hg.mono_set (Ioi_subset_Ioi ht)).congr_fun
    (fun s hs => (he s hs).symm) measurableSet_Ioi)
  rw [IntegrableOn,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hF : IntegrableOn F (Ioo 0 t) :=
    (hf.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact hF.congr_fun (fun s hs => (hi s hs).symm) measurableSet_Ioo

namespace Beam

variable (N : Beam)

lemma T_pos : 0 < N.T := N.X.hT

lemma M_cont (i j : Fin 2) : ContinuousOn (fun s => N.M s i j) (Ici 0) :=
  NonzeroImpactRay.continuousOn_ofPM N.X.continuousOn_α N.X.continuousOn_β i j

lemma weighted {w : ℝ → ℝ} (hw : ∀ u, IntegrableOn (fun s => w s * (s+u)) (Ioi 0))
    (i j : Fin 2) : IntegrableOn (fun s => w s * N.M s i j) (Ioi 0) := by
  have hi : IntegrableOn w (Ioi 0) :=
    ((hw 1).sub (hw 0)).congr_fun (fun s _ => by simp; ring) measurableSet_Ioi
  have hc : ContinuousOn (fun s => N.M s i j - s * (1:M2) i j) (Ici 0) :=
    (N.M_cont i j).sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨C,_,hC⟩ := NonzeroImpactRay.exists_bound_of_tendsto hc (N.X.M_asym i j)
  have hb := hi.mul_bdd ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (c := C) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs]
      exact hC s hs.le)
  refine (hb.add ((hw 0).mul_const ((1:M2) i j))).congr ?_
  filter_upwards with s
  simp only [Pi.add_apply]
  ring

lemma C_cont : ContinuousOn N.C (Ici 0) :=
by
  have hr : ContinuousOn N.r (Ici 0) := fun _ hs =>
    (N.h.diff_R hs).continuousAt.continuousWithinAt
  exact continuousOn_const.div (hr.pow 3) (fun _ hs => pow_ne_zero _ (N.h.pos hs).ne')

lemma G_cont : ContinuousOn N.G (Ici 0) :=
  fun _ hs => (N.h.g_diff hs).continuousAt.continuousWithinAt

lemma l_cont : ContinuousOn N.l (Ici 0) :=
  fun _ hs => (N.h.l_diff hs).continuousAt.continuousWithinAt

lemma Λ_cont : ContinuousOn N.Λ (Ici 0) := by
  intro s hs
  have hp := N.h.pos hs
  have hd := (N.h.diff_R hs).continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  unfold Λ lamY tidal y
  fun_prop (disch := positivity)

lemma insert_cont (i : Fin 2) :
    ContinuousOn (fun s => insertRow (N.inner s) (N.C s) i) (Ici 0) :=
  (continuousOn_const.mul N.C_cont).mul
    (((continuous_apply i).comp N.hi).continuousOn)

lemma insert_tail_cont (i : Fin 2) :
    ContinuousOn (fun s => insertRow (N.tail.field s) (N.C s) i) (Ici 0) :=
  (continuousOn_const.mul N.C_cont).mul
    (((continuous_apply i).comp N.tail.continuous).continuousOn)

lemma Ξ_tail {s : ℝ} (hs : N.T ≤ s) :
    N.Ξ s = insertRow (N.tail.field s) (N.C s) := by simp [Ξ,t,hs.not_gt]

lemma Ξ_zero {s : ℝ} (hs : N.T ≤ s) (he : N.tail = TailCurrent.empty) :
    N.Ξ s = 0 := by simp [N.Ξ_tail hs,he,TailCurrent.empty,insertRow]

lemma srcX_cont (i : Fin 2) : ContinuousOn (N.srcX i) (Ici 0) :=
  N.h.k_cont.mul (N.M_cont 0 i)

lemma srcX_int (i : Fin 2) : IntegrableOn (N.srcX i) (Ioi 0) :=
  N.weighted (w := N.κ) N.h.integrableK 0 i

lemma srcY_int (i : Fin 2) : IntegrableOn (N.srcY i) (Ioi 0) := by
  refine continuous_tail N.T_pos.le
    ((N.h.K_cont.mul (N.M_cont 1 i)).add ((N.G_cont.mul N.l_cont).mul (N.insert_cont i)))
    ?_ ((N.weighted (w := N.K) N.h.integrableY 1 i).fun_add
      (N.h.current_l_int N.tail N.d i)) ?_
  · intro s hs
    simp only [srcY,Ξ,t,ite_eq_left hs.2]
    rfl
  intro s hs
  simp only [srcY,N.Ξ_tail hs.le]
  rfl

lemma srcB_int (i : Fin 2) : IntegrableOn (N.srcB i) (Ioi 0) := by
  refine continuous_tail N.T_pos.le
    (((((continuousOn_const (c := (2:ℝ))).mul N.Λ_cont).mul N.G_cont).mul (N.M_cont 1 i)).add
      (N.G_cont.mul (N.insert_cont i)))
    ?_ (N.weighted (w := fun s => 2 * N.Λ s * N.G s) N.h.integrable_driftY 1 i |>.fun_add
      (N.h.current_int N.tail N.d i)) ?_
  · intro s hs
    simp only [srcB,Ξ,t,ite_eq_left hs.2]
    rfl
  intro s hs
  simp only [srcB,N.Ξ_tail hs.le]
  rfl

end Beam

namespace Test

variable {θ : Voltage} (Z : Test θ) (S : Physical) (A : Current)
  {τ : ℝ} (hτ : 0 ≤ τ) (ω : Angle)

lemma beam_M_outer {s : ℝ} (hs : max 0 (S.T (sky ω)-τ) < s) :
    (Z.beam S A hτ ω).M s = (s + shifted S τ (sky ω)) • (1:M2) := by
  have ht : (S.X ω).T ≤ τ+s := by
    rw [S.graph]
    change S.T (sky ω) ≤ τ+s
    linarith [(max_lt_iff.mp hs).2]
  rw [Z.beam_M S A hτ ω (max_lt_iff.mp hs).1.le, Current.active,E,Turn.matrix_ofPM,
    (S.X ω).hαtail _ ht,(S.X ω).hβtail _ ht,S.radius]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM,shifted,sky] <;> ring

lemma beam_t_outer {s : ℝ} (hs : max 0 (S.T (sky ω)-τ) < s) :
    (Z.beam S A hτ ω).t s = 0 := by
  have ht : ¬ τ+s < (S.X ω).T := by
    rw [S.graph]
    change ¬ τ+s < S.T (sky ω)
    linarith [(max_lt_iff.mp hs).2]
  rw [Z.beam_t S A hτ ω (max_lt_iff.mp hs).1.le, Current.rotated,ite_eq_right ht]

lemma TX_eq (i : Fin 2) :
    (Z.beam S A hτ ω).TX i =
      baseX θ Z.a (Z.y (sky ω)) (shifted S τ (sky ω)) * (1:M2) 0 i +
        ∫ s in (0:ℝ)..max 0 (S.T (sky ω)-τ), (Z.beam S A hτ ω).srcX i s -
          shiftedK θ Z.a (Z.y (sky ω)) (shifted S τ (sky ω)) s * (1:M2) 0 i := by
  have h := Z.domain ω
  have hg := h.integrableK (shifted S τ (sky ω))
  have he := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hg tendsto_id)
    (h.tends_shiftK (shifted S τ (sky ω)))
  rw [← he,← integral_mul_const,Beam.TX]
  refine finite_correction (le_max_left _ _) ((Z.beam S A hτ ω).srcX_int i)
    (hg.mul_const _) ?_
  intro s hs
  rw [Beam.srcX,Z.beam_M_outer S A hτ ω hs,Matrix.smul_apply,smul_eq_mul,← mul_assoc,
    Beam.κ,Z.beam_y]
  rfl

lemma TY_eq (i : Fin 2) :
    (Z.beam S A hτ ω).TY i =
      baseY θ Z.a (Z.y (sky ω)) (shifted S τ (sky ω)) * (1:M2) 1 i +
        ∫ s in (0:ℝ)..max 0 (S.T (sky ω)-τ), (Z.beam S A hτ ω).srcY i s -
          shiftedY θ Z.a (Z.y (sky ω)) (shifted S τ (sky ω)) s * (1:M2) 1 i := by
  have h := Z.domain ω
  have hg := h.integrableY (shifted S τ (sky ω))
  have he := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hg tendsto_id)
    (h.tends_shiftY (shifted S τ (sky ω)))
  rw [← he,← integral_mul_const,Beam.TY]
  refine finite_correction (le_max_left _ _) ((Z.beam S A hτ ω).srcY_int i)
    (hg.mul_const _) ?_
  intro s hs
  simp only [Beam.srcY,Z.beam_M_outer S A hτ ω hs,Matrix.smul_apply,smul_eq_mul,
    Beam.Ξ,Z.beam_t_outer S A hτ ω hs,insertRow,smul_zero,Pi.zero_apply,mul_zero,add_zero,
    ← mul_assoc,Beam.K,Z.beam_y]
  rfl

end Test

end RN


end

end NullPenrose.ShearedFit
