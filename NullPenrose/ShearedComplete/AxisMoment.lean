module

public import NullPenrose.ShearedComplete.AxisParallel

/-!
# Zero-impact moments for the anisotropic screen

At a zero of the comparison field both kernel weights agree. The
resulting real moment depends strictly on the squared latitude.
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


namespace AxisSheet

def sky : Polar := (metric.coframe (metric.strict_convergence focusing)).polar

def integrand (a k s : ℝ) : ℝ :=
  kY a 0 s * (Real.sqrt (g k s) + Real.sqrt (g 1 s) - 2*(s+3))

def moment (a k : ℝ) : ℝ := ∫ s in (0:ℝ)..1, integrand a k s

lemma zero_domain {a : ℝ} (ha : 0 < a) : (0:ℝ) ∈ YD a :=
  SkyTransport.YD_of_sub ha le_rfl (sq_pos_of_pos (dc_pos ha))

lemma kernel_pos {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) : 0 < kY a 0 s :=
  div_pos ha (pow_pos (ha.trans_le (a_le_rayY ha (zero_domain ha) hs)) _)

lemma integrand_cont {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ContinuousOn (integrand a k) (Icc 0 1) := by
  have hy := RoundRay.isRay_round ha le_rfl (sq_pos_of_pos (dc_pos ha))
  have hr : ContinuousOn (rayY a 0) (Icc 0 1) :=
    continuousOn_of_forall_continuousAt fun x hx => (hy.hderiv x hx.1).continuousAt
  have hk : ContinuousOn (kY a 0) (Icc 0 1) :=
    continuousOn_const.div (hr.pow 3) (fun x hx => pow_ne_zero 3 (hy.R_pos hx.1).ne')
  have h (z : ℝ) : Continuous (g z) := by unfold g; fun_prop
  exact hk.mul (((h k).sqrt.add (h 1).sqrt).sub
    (continuous_const.mul (continuous_id.add continuous_const))).continuousOn

lemma moment_smaller {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (hk' : k ≤ 1) :
    moment a k < moment a 0 := by
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (integrand_cont ha _) (integrand_cont ha _)
  · intro t ht
    have hg : g k t ≤ g 0 t := by unfold g; nlinarith [mul_nonneg hk.le (sq_nonneg (t-1))]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [Real.sqrt_le_sqrt hg]) (kernel_pos ha ht.1.le).le
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    have hg : g k 0 < g 0 0 := by unfold g; linarith
    have hs := Real.sqrt_lt_sqrt (g_pos ⟨hk.le,hk'⟩ ⟨le_rfl,zero_le_one⟩).le hg
    exact mul_lt_mul_of_pos_left (by linarith only [hs]) (kernel_pos ha le_rfl)

lemma turned_trace (t : ℝ) (M : M2) : Matrix.trace (Turn.matrix t M) = Matrix.trace M := by
  rw [Turn.matrix,Matrix.trace_mul_comm,← Matrix.mul_assoc,Turn.orthogonal,Matrix.one_mul]

lemma tested_trace (Q : Trial) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    Matrix.trace (frame (sky.tested Q ω) s) =
      Real.sqrt (g (cos ω.1 ^ 2) s) + Real.sqrt (g 1 s) := by
  have hm : E (sky.X ω) s = skyBlock metric.Q ω s :=
    metric.polar_frame (metric.strict_convergence focusing) ω hs.2
  rw [sky.tested_frame,turned_trace,hm,Q_diagonal ω hs,trace_diag]


variable (Q : Trial) (ω : ℝ × ℝ) (hb : Q.b (nVec ω.1 ω.2) = 0)
include hb

lemma zero_impact : sqS Q.b ω.1 ω.2 = 0 := by rw [sqS,hb,zero_dotProduct]

lemma zero_weights {s : ℝ} (hs : 0 ≤ s) :
    firstWeight (sky.tested Q ω) s = kY Q.a 0 s ∧
    secondWeight (sky.tested Q ω) s = kY Q.a 0 s := by
  have hw := weight_eq ((sky.comparison Q).aligned ω) hs
  change firstWeight (sky.tested Q ω) s = kY Q.a (sqS Q.b ω.1 ω.2) s ∧
    secondWeight (sky.tested Q ω) s = kY Q.a (sqS Q.b ω.1 ω.2) s +
      sqS Q.b ω.1 ω.2 * hY Q.a (sqS Q.b ω.1 ω.2) s at hw
  rwa [zero_impact Q ω hb,zero_mul,add_zero] at hw

lemma trace_value {s : ℝ} (hs : s ∈ Icc 0 1) :
    traceChange (sky.tested Q ω) s = integrand Q.a (cos ω.1 ^ 2) s := by
  have hu : (sky.tested Q ω).X.u = 3 := by
    change (4:ℝ) - 1 = 3
    norm_num
  obtain ⟨h1,h2⟩ := zero_weights Q ω hb hs.1
  have ht := tested_trace Q ω hs
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply] at ht
  rw [traceChange,h1,h2,integrand,hu,← ht]
  ring


lemma real_moment (hd : divS Q.b ω.1 ω.2 = 0) :
    ((sky.tested Q ω).ζr).re = Lker Q.a 0 * (3 - intercept Q.a 0) +
      moment Q.a (cos ω.1 ^ 2) / 2 := by
  let N := sky.tested Q ω
  have hu : N.X.u = 3 := by change (4:ℝ)-1 = 3; norm_num
  have hi : (∫ s in (0:ℝ)..N.X.T, traceChange N s) = moment Q.a (cos ω.1 ^ 2) := by
    change (∫ s in (0:ℝ)..1, traceChange N s) = _
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ hs => trace_value Q ω hb hs
  have ht := trace_moment (N := N) ((sky.comparison Q).aligned ω) (by rw [hu];norm_num)
  have hm : N.ζr = ((N.L : ℂ) * plus N.H + plus N.Tm - 1) := by
    rw [NonzeroImpactRay.ζr,NonzeroImpactRay.M,plus_sub,plus_add,plus_smul,plus_one]
  have he : N.d = 0 := by
    change Real.sqrt (sqS Q.b ω.1 ω.2) = _
    rw [zero_impact Q ω hb,Real.sqrt_zero]
  have hl : N.L = Lker Q.a 0 := by rw [NonzeroImpactRay.L,he];rfl
  have hh : N.H = Hadapt Q.b ω.1 ω.2 := rfl
  rw [hi,hu,hl,he] at ht
  change N.ζr.re = _
  rw [hm,hh,plus_Hadapt,plus_Hframe,hd]
  simp [ht,show N.a = Q.a from rfl]
  ring

end AxisSheet


end

end NullPenrose.ShearedFit
