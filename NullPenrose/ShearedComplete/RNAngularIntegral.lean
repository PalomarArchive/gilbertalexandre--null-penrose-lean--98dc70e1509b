module

public import NullPenrose.ShearedComplete.RNPath
public import NullPenrose.ShearedComplete.RNOneSided

/-!
# Exact integration of the translated angular row term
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


namespace Beam

variable (N : Beam) (z : ℝ)

def free (s : ℝ) :=
  linear ((s+N.u) • (1:M2)) N.H N.d (N.κ s) (N.K s) z

lemma free_eq :
    N.free z = fun s => N.d * kY N.θ N.a N.y s * z +
      shiftedK N.θ N.a N.y N.u s * N.H 1 1 +
      shiftedY N.θ N.a N.y N.u s * N.H 0 0 := by
  funext s
  simp [free,linear,wedge,κ,K,shiftedK,shiftedY]
  ring

lemma free_int : IntegrableOn (N.free z) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), N.free z s) =
      N.d * chi N.θ N.a N.y * z + baseX N.θ N.a N.y N.u * N.H 1 1 +
        baseY N.θ N.a N.y N.u * N.H 0 0 := by
  have hk := N.h.integrable_dk rfl N.hd
  have hx := N.h.integrableK N.u
  have hy := N.h.integrableY N.u
  have h₁ := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hk tendsto_id)
    (N.h.tends_dk rfl)
  have h₂ := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hx tendsto_id)
    (N.h.tends_shiftK N.u)
  have h₃ := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hy tendsto_id)
    (N.h.tends_shiftY N.u)
  rw [N.free_eq]
  have hi := (hk.mul_const z).fun_add (hx.mul_const (N.H 1 1))
  refine ⟨hi.add (hy.mul_const _),?_⟩
  change (∫ s in Ioi (0:ℝ), N.d * kY N.θ N.a (N.d^2) s * z +
      shiftedK N.θ N.a (N.d^2) N.u s * N.H 1 1 +
      shiftedY N.θ N.a (N.d^2) N.u s * N.H 0 0) = _
  rw [integral_add hi (hy.mul_const _),
    integral_add (hk.mul_const _) (hx.mul_const _),
    integral_mul_const,integral_mul_const,integral_mul_const,h₁,h₂,h₃]
  rfl

lemma drift_cont {c : ℝ → ℝ} (hc : Continuous c) :
    ContinuousOn (fun s => N.drift s (c s)) (Ici 0) := by
  have hκ : ContinuousOn N.κ (Ici 0) := N.h.k_cont
  have hK : ContinuousOn N.K (Ici 0) := N.h.K_cont
  exact (((continuousOn_const.mul hκ).mul hc.continuousOn).add
    (hκ.mul (wedge_cont (N.M_cont 0) (Y := fun _ => N.H 1) (fun _ => continuousOn_const)))).add
      (hK.mul (wedge_cont (X := fun _ => N.H 0) (fun _ => continuousOn_const) (N.M_cont 1)))

end Beam


namespace Test

variable {θ : Voltage} (Z : Test θ) (S : Physical) (A : Current)
  {τ : ℝ} (hτ : 0 ≤ τ) (ω : Angle) {s : ℝ}

def zEnd (ω : Angle) := project (Z.basis ω) (tgrad S.u (sky ω)) 0

lemma inner_col_cont (τ : ℝ) :
    Continuous (fun s => Turn.vec (Z.angle ω) (L (S.d ω (τ+s))) 0) := by
  have h : Continuous (fun s => L (S.d ω s)) := by
    simp_rw [← S.columns_eq ω]
    apply continuous_pi
    intro i
    exact (S.columns_C1.continuous.comp
      (continuous_id.prodMk continuous_const)).dotProduct continuous_const
  exact (continuous_apply 0).comp
    ((vec_continuous _).comp (h.comp (continuous_const.add continuous_id)))

lemma angular_outer (hs : max 0 (S.T (sky ω)-τ) < s) :
    (Z.carrier S A hτ ω).angular s = (Z.beam S A hτ ω).free (Z.zEnd S ω) s := by
  have ht : ¬ τ+s < (S.X ω).T := by
    rw [S.graph]
    change ¬ τ+s < S.T (sky ω)
    linarith [(max_lt_iff.mp hs).2]
  rw [Carrier.angular,Beam.drift,Z.beam_M_outer S A hτ ω hs,Beam.free,Z.beam_u]
  simp only [carrier,col,ite_eq_right ht,zEnd,← Turn.project_basis]
  rfl

lemma angular_inner (hs : s ∈ Ioo 0 (max 0 (S.T (sky ω)-τ))) :
    (Z.carrier S A hτ ω).angular s =
      (Z.beam S A hτ ω).drift s (Turn.vec (Z.angle ω) (L (S.d ω (τ+s))) 0) := by
  have ht : τ+s < (S.X ω).T := by
    rw [S.graph]
    change τ+s < S.T (sky ω)
    linarith [(lt_max_iff.mp hs.2).resolve_left hs.1.not_gt]
  simp only [Carrier.angular,carrier,col,ite_eq_left ht]

lemma angular_int :
    IntegrableOn (Z.carrier S A hτ ω).angular (Ioi 0) :=
  continuous_tail (le_max_left 0 (S.T (sky ω)-τ))
    ((Z.beam S A hτ ω).drift_cont (Z.inner_col_cont S ω τ))
    (fun _ hs => Z.angular_inner S A hτ ω hs)
    ((Z.beam S A hτ ω).free_int (Z.zEnd S ω)).1
    (fun _ hs => Z.angular_outer S A hτ ω hs)


lemma angular_eq :
    (∫ s in Ioi (0:ℝ), (Z.carrier S A hτ ω).angular s) = Z.skyTerm S τ ω := by
  let R := max 0 (S.T (sky ω)-τ)
  have hr : 0 ≤ R := le_max_left _ _
  have hf := (Z.beam S A hτ ω).free_int (Z.zEnd S ω)
  rw [finite_correction hr (Z.angular_int S A hτ ω) hf.1
    (fun _ hs => Z.angular_outer S A hτ ω hs),hf.2,Z.beam_y,Z.beam_u]
  unfold skyTerm
  dsimp only
  congr 1
  rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hr,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro t ht
  dsimp only
  rw [Z.angular_inner S A hτ ω ht,Beam.drift,Z.beam_M S A hτ ω ht.1.le,Beam.free,
    Z.beam_u,Beam.κ,Beam.K,Z.beam_y]
  rfl


def gap :=
  (Z.beam S A hτ ω).loss + ∫ s in Ioi (0:ℝ), Z.remainder S A hτ ω s

theorem radial {Q : ℝ} (hl : A.Laws S τ Z Q) :
    IntegrableOn (Z.remainder S A hτ ω) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), A.price S τ ω s) - (∫ s in Ioi (0:ℝ), A.payment S τ ω Z s) -
      Z.skyTerm S τ ω = (Z.beam S A hτ ω).operatorFar +
        (1-θ.val^2)*(Z.beam S A hτ ω).ρ 0/(2*Z.a) +
        ∫ s in Ioi (0:ℝ), Z.remainder S A hτ ω s := by
  have hi := (hl.cost ω).fun_sub (hl.smoothWork ω)
  have hj := Z.angular_int S A hτ ω
  obtain ⟨hr,he⟩ := integral_remainder (Z.beam S A hτ ω).T_pos
    (Z.carrier S A hτ ω).total_cont (Z.carrier S A hτ ω).total_tends
    (φ := fun s => A.price S τ ω s - A.payment S τ ω Z s -
      (Z.carrier S A hτ ω).angular s)
    (fun _ hs hn => Z.charged_diff S A hτ ω hs hn)
    (hi.fun_sub hj) (fun _ hs hn => Z.remainder_nonneg S A hτ ω hl hs hn)
  rw [integral_sub hi hj,integral_sub (hl.cost ω) (hl.smoothWork ω),
    Z.angular_eq,(Z.carrier S A hτ ω).total_zero,sub_neg_eq_add] at he
  exact ⟨hr,he⟩

lemma gap_nonneg {Q : ℝ} (hl : A.Laws S τ Z Q) : 0 ≤ Z.gap S A hτ ω := by
  refine add_nonneg (Z.beam S A hτ ω).loss_nonneg (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    Measure.ae_ne _ ((Z.beam S A hτ ω).T)] with s hs hn
  exact Z.remainder_nonneg S A hτ ω hl hs hn

end Test

end RN


end

end NullPenrose.ShearedFit
