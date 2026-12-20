module

public import NullPenrose.ShearedComplete.RNFitData

/-!
# A smooth monotone cutoff of the squared impact

A monotone cutoff keeps a largest impact largest after truncation. At a
maximum this makes the normalized inverse length at most its average, even
if the truncation is active. The angular tests only differentiate in
directions orthogonal to the impact.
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


open NullPenrose.Theorem12Fit (dot_ofLp)
open NullPenrose.Fit.FitData NullPenrose.SphereGreenOperator

namespace RN

variable {θ : Voltage}

/-- Two strictly subcritical thresholds for the dimensionless squared impact. -/
structure Cap (θ : Voltage) where
  m : ℝ
  Y : ℝ
  pos : 0 < m
  gap : m < Y
  sub : Y < 1 / peak θ

namespace Cap

variable (K : Cap θ) {r t a : ℝ}

def weight (t : ℝ) := 1 - Real.smoothTransition ((t-K.m)/(K.Y-K.m))
def cut (r : ℝ) := ∫ t in (0:ℝ)..r, K.weight t

theorem weight_smooth : ContDiff ℝ 2 K.weight :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem smooth : ContDiff ℝ 2 K.cut := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  exact smooth_primitive (f := fun (_ : ℝ) t => K.weight t) contDiffAt_const contDiffAt_id
    fun t _ => (K.weight_smooth.comp contDiff_snd).contDiffAt

theorem mono : Monotone K.cut := by
  intro r t h
  apply sub_nonneg.mp
  unfold cut
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (K.weight_smooth.continuous.intervalIntegrable (0:ℝ) r)
    (K.weight_smooth.continuous.intervalIntegrable r t),add_sub_cancel_left]
  exact intervalIntegral.integral_nonneg (f := K.weight) h fun _ _ =>
    sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem low (hr : r ≤ K.m) : K.cut r = r := by
  have h : ∀ t ∈ uIcc 0 r, K.weight t = 1 := by
    intro t ht
    have ht' : t ≤ K.m := ht.2.trans (max_le K.pos.le hr)
    simp [weight,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht') (sub_nonneg.mpr K.gap.le))]
  unfold cut
  rw [intervalIntegral.integral_congr h]
  simp

theorem high (hr : K.Y ≤ r) : K.cut r = K.cut K.Y := by
  have h : ∀ t ∈ uIcc K.Y r, K.weight t = 0 := by
    rw [uIcc_of_le hr]
    intro t ht
    have ht' : 1 ≤ (t - K.m) / (K.Y - K.m) := by
      rw [le_div_iff₀ (sub_pos.mpr K.gap)]
      linarith [ht.1]
    simp [weight, Real.smoothTransition.one_of_one_le ht']
  unfold cut
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (K.weight_smooth.continuous.intervalIntegrable (0:ℝ) K.Y)
    (K.weight_smooth.continuous.intervalIntegrable _ _), intervalIntegral.integral_congr h]
  simp

theorem zero : K.cut 0 = 0 := K.low K.pos.le

theorem nonneg (hr : 0 ≤ r) : 0 ≤ K.cut r := K.zero.ge.trans (K.mono hr)

theorem positive (hr : 0 < r) : 0 < K.cut r := by
  rcases le_total r K.m with h | h
  · rwa [K.low h]
  exact K.pos.trans_le ((K.low le_rfl).ge.trans (K.mono h))

theorem le_self (hr : 0 ≤ r) : K.cut r ≤ r := by
  have hi : K.cut r ≤ ∫ _ in (0:ℝ)..r, (1:ℝ) :=
    intervalIntegral.integral_mono_on hr (K.weight_smooth.continuous.intervalIntegrable _ _)
      intervalIntegrable_const fun _ _ => sub_le_self _ (Real.smoothTransition.nonneg _)
  simpa using hi

theorem le_top (hr : 0 ≤ r) : K.cut r ≤ K.Y := by
  rcases le_total r K.Y with h | h
  · exact (K.le_self hr).trans h
  rw [K.high h]
  exact K.le_self (K.pos.trans K.gap).le

def scale (r : ℝ) := if r = 0 then 1 else Real.sqrt (K.cut r / r)

theorem scale_low (hr : r ≤ K.m) : K.scale r = 1 := by
  by_cases h : r = 0
  · simp [scale,h]
  simp [scale,h,K.low hr]

theorem scale_sq (hr : 0 ≤ r) : K.scale r ^ 2 * r = K.cut r := by
  rcases hr.eq_or_lt with h | h
  · simp [← h,K.zero]
  rw [scale,ite_eq_right h.ne',Real.sq_sqrt (div_nonneg (K.nonneg hr) hr),div_mul_cancel₀ _ h.ne']

theorem scale_pos (hr : 0 ≤ r) : 0 < K.scale r := by
  rcases hr.eq_or_lt with h | h
  · simp [← h,scale]
  rw [scale,ite_eq_right h.ne']
  exact Real.sqrt_pos.mpr (div_pos (K.positive h) h)

theorem scale_smooth : ContDiff ℝ 2 K.scale := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  rcases lt_or_ge r K.m with h | h
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    exact K.scale_low (le_of_lt ht)
  have hp := K.pos.trans_le h
  refine ((K.smooth.contDiffAt.div contDiffAt_id hp.ne').sqrt
    (div_pos (K.positive hp) hp).ne').congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hp] with t ht
  exact ite_eq_right (ne_of_gt ht)

/-- Scale a *vector* by the square root of the normalized squared cutoff. -/
def damp (a : ℝ) (p : Arg) : Arg :=
  (p.1,K.scale (impact p / a^2) • p.2)

theorem damp_length (a : ℝ) (p : Arg) :
    impact (K.damp a p) = K.scale (impact p / a^2) ^ 2 * impact p := by
  simp [damp,impact,smul_dotProduct,dotProduct_smul]
  ring

theorem ratio (a : ℝ) (p : Arg) :
    impact (K.damp a p) / a^2 = K.cut (impact p / a^2) := by
  rw [K.damp_length, mul_div_assoc]
  exact K.scale_sq (div_nonneg (dot_self_nonneg' _) (sq_nonneg _))

theorem subcritical (ha : 0 < a) (p : Arg) : Sub θ a (impact (K.damp a p)) := by
  have hb := (K.le_top (r := impact p / a^2)
    (div_nonneg (dot_self_nonneg' _) (sq_nonneg _))).trans_lt K.sub
  rw [← K.ratio, div_lt_iff₀ (pow_pos ha 2),one_div,inv_mul_eq_div] at hb
  exact ⟨ha,dot_self_nonneg' _,hb⟩

theorem damp_low {p : Arg} (hp : impact p / a^2 ≤ K.m) : K.damp a p = p := by
  simp [damp,K.scale_low hp]

theorem damp_smooth (a : ℝ) : ContDiff ℝ 2 (K.damp a) :=
  contDiff_fst.prodMk ((K.scale_smooth.comp (smooth_impact.div_const _)).smul contDiff_snd)

theorem damp_cont (ha : 0 < a) (p : Arg) : ContinuousAt K.damp.uncurry (a,p) :=
  continuousAt_snd.fst.prodMk ((K.scale_smooth.continuous.continuousAt.comp
    ((smooth_impact.continuous.continuousAt.comp continuousAt_snd).div
      (continuousAt_fst.pow 2) (pow_ne_zero 2 ha.ne'))).smul continuousAt_snd.snd)

theorem damp_deriv (a : ℝ) {p q : Arg} (ho : p.2 ⬝ᵥ q.2 = 0) :
    HasDerivAt (fun s : ℝ => K.damp a (p + s • q))
      (q.1, K.scale (impact p / a^2) • q.2) 0 := by
  have hh := (K.scale_smooth.differentiable (by norm_num) (impact p / a^2)).hasDerivAt
  have hd := hh.comp_of_eq (0:ℝ) ((orth_deriv ho).div_const (a^2)) (by simp [impact])
  refine (line_deriv p.1 q.1).prodMk ((hd.smul (line_deriv p.2 q.2)).congr_deriv ?_)
  simp [impact]

/-- Delayed intercept and inverse length at the capped impact. -/
def intercept (a : ℝ) (p : Arg) := c θ a (impact (K.damp a p))
def inverse (a : ℝ) (p : Arg) := 1 / Lker θ a (impact (K.damp a p))

theorem intercept_eq (a : ℝ) (p : Arg) :
    K.intercept a p = a * (1 - delay θ (K.cut (impact p / a^2))) := by
  rw [intercept,c,K.ratio]

theorem inverse_eq (a : ℝ) (p : Arg) :
    K.inverse a p = a / length θ (K.cut (impact p / a^2)) := by
  rw [inverse,Lker,K.ratio,one_div,inv_div]

theorem inverse_pos (ha : 0 < a) (p : Arg) : 0 < K.inverse a p :=
  one_div_pos.mpr (K.subcritical ha p).L_pos

theorem intercept_le (ha : 0 < a) (p : Arg) : K.intercept a p ≤ a :=
  (K.subcritical ha p).c_le

theorem scalar_smooth {φ : ℝ × ℝ → ℝ}
    (hφ : ∀ t, Sub θ a t → ContDiffAt ℝ 2 φ (a,t)) (ha : 0 < a) :
    ContDiff ℝ 2 (fun p => φ (a,impact (K.damp a p))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact (hφ _ (K.subcritical ha p)).comp p
    (contDiffAt_const.prodMk (smooth_impact.comp (K.damp_smooth a)).contDiffAt)

theorem intercept_smooth (ha : 0 < a) : ContDiff ℝ 2 (K.intercept a) :=
  K.scalar_smooth (φ := fun p => c θ p.1 p.2) (fun _ h => h.smooth_c) ha

theorem inverse_smooth (ha : 0 < a) : ContDiff ℝ 2 (K.inverse a) :=
  K.scalar_smooth (φ := fun p => 1 / Lker θ p.1 p.2)
    (fun _ h => contDiffAt_const.div h.smooth_L h.L_pos.ne') ha

theorem intercept_cont (ha : 0 < a) (p : Arg) : ContinuousAt K.intercept.uncurry (a,p) :=
  (K.subcritical ha p).smooth_c.continuousAt.comp_of_eq (x := (a,p))
    (continuousAt_fst.prodMk (smooth_impact.continuous.continuousAt.comp (K.damp_cont ha p))) rfl

theorem inverse_cont (ha : 0 < a) (p : Arg) : ContinuousAt K.inverse.uncurry (a,p) := by
  have hc : ContinuousAt (fun q : ℝ × Arg => (q.1, impact (K.damp q.1 q.2))) (a,p) :=
    continuousAt_fst.prodMk (smooth_impact.continuous.continuousAt.comp (K.damp_cont ha p))
  have hh := (K.subcritical ha p).smooth_L.continuousAt.comp_of_eq hc rfl
  exact continuousAt_const.div hh (K.subcritical ha p).L_pos.ne'

theorem ratio_le (a : ℝ) (p : Arg) : impact (K.damp a p) / a^2 ≤ K.Y := by
  rw [K.ratio]
  exact K.le_top (div_nonneg (dot_self_nonneg' _) (sq_nonneg _))

theorem inverse_anti (ha : 0 < a) {p q : Arg} (ho : impact p ≤ impact q) :
    K.inverse a q ≤ K.inverse a p := by
  apply one_div_le_one_div_of_le (K.subcritical ha p).L_pos
  apply div_le_div_of_nonneg_right _ ha.le
  apply length_mono _ (K.subcritical ha q).ratio_lt
  rw [K.ratio,K.ratio]
  exact K.mono (div_le_div_of_nonneg_right ho (sq_nonneg _))

theorem scalar_orth {φ : ℝ → ℝ} {p q : Arg}
    (hφ : DifferentiableAt ℝ φ (impact (K.damp a p))) (ho : p.2 ⬝ᵥ q.2 = 0) :
    fderiv ℝ (fun x => φ (impact (K.damp a x))) p q = 0 := by
  have hm := (smooth_impact.differentiable (by norm_num) (K.damp a p))
  have hc := hφ.comp _ hm
  have h₁ := hc.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) (K.damp_deriv a ho) (by simp)
  have h₂ := (hc.comp p ((K.damp_smooth a).differentiable (by norm_num) p)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) (line_deriv p q) (by simp)
  change fderiv ℝ ((φ ∘ impact) ∘ K.damp a) p q = _
  rw [h₂.unique h₁, fderiv_comp _ hφ hm, ContinuousLinearMap.comp_apply,impact_angular, map_zero]
  simp [damp,smul_dotProduct,dotProduct_smul,ho]

theorem intercept_orth (ha : 0 < a) {p q : Arg} (ho : p.2 ⬝ᵥ q.2 = 0) :
    fderiv ℝ (K.intercept a) p q = 0 :=
  K.scalar_orth (φ := c θ a)
    (((K.subcritical ha p).smooth_c.differentiableAt (by norm_num)).comp _
      (differentiableAt_const a |>.prodMk differentiableAt_id)) ho

theorem inverse_orth (ha : 0 < a) {p q : Arg} (ho : p.2 ⬝ᵥ q.2 = 0) :
    fderiv ℝ (K.inverse a) p q = 0 :=
  K.scalar_orth (φ := fun y => 1 / Lker θ a y)
    ((differentiableAt_const _).div
      (((K.subcritical ha p).smooth_L.differentiableAt (by norm_num)).comp _
        (differentiableAt_const a |>.prodMk differentiableAt_id))
      (K.subcritical ha p).L_pos.ne') ho

theorem intercept_bound {A : ℝ} (ha : 0 < a) (hA : a ≤ A) (p : Arg) :
    |K.intercept a p| ≤ A * (1 + delay θ K.Y) := by
  have h := K.subcritical ha p
  have h₁ := delay_mono h.ratio_nonneg (K.ratio_le a p) K.sub
  have h₂ := delay_nonneg h.ratio_lt h.ratio_nonneg
  rw [intercept,c,abs_mul,abs_of_pos ha]
  exact mul_le_mul hA (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (ha.le.trans hA)

theorem inverse_upper {A : ℝ} (ha : 0 < a) (hA : a ≤ A) (p : Arg) :
    K.inverse a p ≤ A / length θ 0 := by
  have h := K.subcritical ha p
  have hz := length_pos (θ := θ) (one_div_pos.mpr (peak_pos θ))
  rw [inverse,Lker,one_div,inv_div]
  exact div_le_div₀ (ha.le.trans hA) hA hz (length_mono h.ratio_nonneg h.ratio_lt)

theorem inverse_lower {l : ℝ} (hl : 0 < l) (ha : l ≤ a) (p : Arg) :
    l / length θ K.Y ≤ K.inverse a p := by
  have h := K.subcritical (hl.trans_le ha) p
  rw [inverse,Lker,one_div,inv_div]
  exact div_le_div₀ h.ha.le ha (length_pos h.ratio_lt)
    (length_mono (K.ratio_le a p) K.sub)

end Cap

namespace Kernel

variable {l M : ℝ} (F : Kernel θ l M) (K : Cap θ) {a : ℝ}

def capped (a : ℝ) (p : Arg) := F.Q a (K.damp a p)

theorem capped_cont (ha : 0 < a) (p : Arg) : ContinuousAt (F.capped K).uncurry (a,p) :=
  (F.continuous _ _ (K.subcritical ha p)).comp_of_eq
    (continuousAt_fst.prodMk (K.damp_cont ha p)) rfl

theorem capped_smooth (ha : 0 < a) : ContDiff ℝ 2 (F.capped K a) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    (F.smooth _ _ (K.subcritical ha p)).comp p (K.damp_smooth a).contDiffAt

theorem capped_bound (ha : 0 < a) (hl : l ≤ a) {p : Arg} (hp : p.1 ∈ S2) :
    |F.capped K a p| ≤ M :=
  F.size _ _ hl (K.subcritical ha p) hp

theorem capped_angular (ha : 0 < a) (hl : l ≤ a) (p : Arg) (hp : p.1 ∈ S2) (q : Arg)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hq' : ‖q.2‖ ≤ Real.sqrt (impact p)) :
    |fderiv ℝ (F.capped K a) p q| ≤ M := by
  let r := K.scale (impact p / a^2)
  have hd := K.subcritical ha p
  have hr : 0 ≤ r := (K.scale_pos (div_nonneg (dot_self_nonneg' _) (sq_nonneg _))).le
  have hQ := (F.smooth _ _ hd).differentiableAt (by norm_num)
  have h₁ := hQ.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    (K.damp_deriv a ho) (by simp)
  have h₂ := ((F.capped_smooth K ha).differentiable (by norm_num) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) (line_deriv p q) (by simp)
  rw [h₂.unique h₁]
  refine F.angular _ _ hl hd hp (q.1, r • q.2) ?_ hq ?_
  · simp [Cap.damp,smul_dotProduct,dotProduct_smul,ho]
  · change ‖r • q.2‖ ≤ _
    rw [K.damp_length,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr,norm_smul,
      Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hq' hr

end Kernel

end RN


end

end NullPenrose.ShearedFit
