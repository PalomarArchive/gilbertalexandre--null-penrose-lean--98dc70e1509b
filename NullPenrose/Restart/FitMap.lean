module

public import NullPenrose.Restart.FitCap

/-!
# The capped charged Hodge map

All fields in the fixed-point space are continuous. The source pair has zero
mean for every input. The clipping of the scale and of the dimensionless
squared impact gives uniform bounds before any maximum estimate.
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

variable {θ : Voltage} {u : V3 → ℝ} {M : ℝ}

theorem mean_pos (hu : Continuous u) (hp : ∀ x ∈ S2, 0 < u x) : 0 < mean u :=
  integral_pos_sky (fun ω => hp _ (nVec_dot_self ω.1 ω.2))
    (integrable_skyProb (hu.comp continuous_nVec).continuousOn)

abbrev State := ℝ × Fld

structure Window (θ : Voltage) (u : V3 → ℝ) where
  cap : Cap θ
  A : ℝ
  high : mean u < A
  smooth : ContDiff ℝ 2 u
  positive : ∀ x ∈ S2, 0 < u x

namespace Window

variable (W : Window θ u) (F G : Kernel θ (mean u) M)

include W in
theorem low : 0 < mean u := mean_pos W.smooth.continuous W.positive
theorem top : 0 < W.A := W.low.trans W.high

def clamp (a : ℝ) := min (max (mean u) a) W.A

theorem range (a : ℝ) : W.clamp a ∈ Icc (mean u) W.A :=
  ⟨le_min (le_max_left _ _) W.high.le, min_le_right _ _⟩

theorem valid {a : ℝ} (ha : a ∈ Icc (mean u) W.A) : W.clamp a = a := by
  rw [clamp,max_eq_right ha.1,min_eq_left ha.2]

theorem clamp_cont : Continuous W.clamp :=
  (continuous_const.max continuous_id).min continuous_const

def a (z : State) := W.clamp z.1

theorem lower (z : State) : mean u ≤ W.a z := (W.range z.1).1
theorem upper (z : State) : W.a z ≤ W.A := (W.range z.1).2
theorem pos (z : State) : 0 < W.a z := W.low.trans_le (W.lower z)
theorem a_cont : Continuous W.a := W.clamp_cont.comp continuous_fst

def arg (z : State) (x : Sph) : Arg := (pt x,WithLp.ofLp (z.2 x))

theorem arg_cont : Continuous arg.uncurry :=
  (continuous_pt.comp continuous_snd).prodMk
    ((PiLp.continuous_ofLp 2 _).comp ((continuous_snd.comp continuous_fst).eval continuous_snd))

def value (f : ℝ → Arg → ℝ)
    (hf : ∀ {a}, 0 < a → ∀ p, ContinuousAt f.uncurry (a,p)) : C(State,SF) :=
  ContinuousMap.curry ⟨fun q => f (W.a q.1) (arg q.1 q.2),by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (hf (W.pos q.1) _).comp_of_eq
      (((W.a_cont.comp continuous_fst).prodMk arg_cont).continuousAt) rfl⟩

def start : SF := ⟨fun x => u (pt x),W.smooth.continuous.comp continuous_pt⟩
def time : C(State,SF) := W.value W.cap.intercept W.cap.intercept_cont
def inv : C(State,SF) := W.value W.cap.inverse W.cap.inverse_cont
def values : C(State,SF) := W.value (F.capped W.cap) (F.capped_cont W.cap)

theorem start_apply (x : Sph) : W.start x = u (pt x) := rfl
theorem time_apply (z : State) (x : Sph) : W.time z x = W.cap.intercept (W.a z) (arg z x) := rfl
theorem inv_apply (z : State) (x : Sph) : W.inv z x = W.cap.inverse (W.a z) (arg z x) := rfl
theorem values_apply (z : State) (x : Sph) :
    W.values F z x = F.capped W.cap (W.a z) (arg z x) := rfl

theorem start_mean : avg W.start = mean u := rfl

theorem inv_pos (z : State) (x : Sph) : 0 < W.inv z x := W.cap.inverse_pos (W.pos z) _

theorem avg_inv_le (z : State) : mean u / length θ W.cap.Y ≤ avg (W.inv z) :=
  le_avg_of_le fun _ => W.cap.inverse_lower W.low (W.lower z) _

theorem avg_inv_pos (z : State) : 0 < avg (W.inv z) :=
  (div_pos W.low (length_pos W.cap.sub)).trans_le (W.avg_inv_le z)

theorem time_bound (z : State) : ‖W.time z‖ ≤ W.A * (1 + delay θ W.cap.Y) := by
  have hu := W.top
  have hr := delay_nonneg W.cap.sub (W.cap.pos.trans W.cap.gap).le
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ W.A * (1 + delay θ W.cap.Y))).mpr
  intro x
  rw [Real.norm_eq_abs, time_apply]
  exact W.cap.intercept_bound (W.pos z) (W.upper z) _

theorem inv_bound (z : State) : ‖W.inv z‖ ≤ W.A / length θ 0 := by
  have hu := W.top
  have hr := length_pos (θ := θ) (one_div_pos.mpr (peak_pos θ))
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ W.A / length θ 0)).mpr
  intro x
  rw [Real.norm_of_nonneg (W.inv_pos z x).le,inv_apply]
  exact W.cap.inverse_upper (W.pos z) (W.upper z) _

theorem values_bound (hM : 0 ≤ M) (z : State) : ‖W.values F z‖ ≤ M := by
  apply (ContinuousMap.norm_le _ hM).mpr
  intro x
  rw [Real.norm_eq_abs,values_apply]
  exact F.capped_bound W.cap (W.pos z) (W.lower z) (ofLp_dot_self x)

def shift (z : State) := avg (W.values F z) / avg (W.inv z)

theorem shift_cont : Continuous (W.shift F) :=
  (continuous_avg.comp (W.values F).continuous).div (continuous_avg.comp W.inv.continuous)
    fun z => (W.avg_inv_pos z).ne'

theorem shift_avg (z : State) : W.shift F z * avg (W.inv z) = avg (W.values F z) :=
  div_mul_cancel₀ _ (W.avg_inv_pos z).ne'

def balance (z : State) := W.shift F z • W.inv z - W.values F z

theorem balance_mean (z : State) : avg (W.balance F z) = 0 := by
  rw [balance,avg_sub,avg_smul,shift_avg,sub_self]

theorem balance_cont : Continuous (W.balance F) :=
  ((W.shift_cont F).smul W.inv.continuous).sub (W.values F).continuous

theorem balance_bound (hM : 0 ≤ M) (z : State) :
    ‖W.balance F z‖ ≤ M / (mean u / length θ W.cap.Y) * (W.A / length θ 0) + M := by
  have hs : |W.shift F z| ≤ M / (mean u / length θ W.cap.Y) := by
    rw [shift,abs_div,abs_of_pos (W.avg_inv_pos z)]
    exact div_le_div₀ hM ((abs_avg_le _).trans (W.values_bound F hM z))
      (div_pos W.low (length_pos W.cap.sub)) (W.avg_inv_le z)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hs (W.inv_bound z) (norm_nonneg _)
    ((abs_nonneg _).trans hs)) (W.values_bound F hM z)

/-- Both sources are mean free even before solving the scalar equation. -/
def centered (z : State) :=
  W.time z - W.start - ContinuousMap.const Sph (avg (W.time z) - mean u)

theorem centered_mean (z : State) : avg (W.centered z) = 0 := by
  rw [centered,avg_sub,avg_sub,start_mean,avg_const,sub_self]

theorem centered_cont : Continuous W.centered := by
  have hc : Continuous (fun z => ContinuousMap.const Sph (avg (W.time z) - mean u)) := by
    have hc : Continuous (fun p : State × Sph => avg (W.time p.1) - mean u) :=
      (continuous_avg.comp (W.time.continuous.comp continuous_fst)).sub continuous_const
    exact (ContinuousMap.curry ⟨_,hc⟩).continuous
  exact (W.time.continuous.sub continuous_const).sub hc

theorem centered_bound (z : State) :
    ‖W.centered z‖ ≤ 2 * (W.A * (1 + delay θ W.cap.Y) + ‖W.start‖) := by
  have hb : ‖W.time z - W.start‖ ≤ W.A * (1 + delay θ W.cap.Y) + ‖W.start‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (W.time_bound z) _)
  have hc : ‖ContinuousMap.const Sph (avg (W.time z) - mean u)‖ ≤ ‖W.time z - W.start‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    rw [ContinuousMap.const_apply,Real.norm_eq_abs,← W.start_mean,← avg_sub]
    exact abs_avg_le _
  unfold centered
  exact (norm_sub_le _ _).trans (by linarith)

def sources (z : State) : SF × SF :=
  ((2:ℝ) • (W.centered z + W.balance F z), (2:ℝ) • W.balance G z)

theorem sources_mean (z : State) :
    avg (W.sources F G z).1 = 0 ∧ avg (W.sources F G z).2 = 0 := by
  simp only [sources,avg_smul,avg_add,centered_mean,balance_mean,add_zero,mul_zero,and_self]

theorem sources_cont : Continuous (W.sources F G) :=
  ((W.centered_cont.add (W.balance_cont F)).const_smul (2:ℝ)).prodMk
    ((W.balance_cont G).const_smul (2:ℝ))

theorem sources_bounded (hM : 0 ≤ M) : ∃ C : ℝ, ∀ z, ‖W.sources F G z‖ ≤ C := by
  let R := M / (mean u / length θ W.cap.Y) * (W.A / length θ 0) + M
  let D := 2 * (W.A * (1 + delay θ W.cap.Y) + ‖W.start‖)
  refine ⟨2 * D + 2 * R,fun z => ?_⟩
  have hd : ‖W.centered z‖ ≤ D := W.centered_bound z
  have hf : ‖W.balance F z‖ ≤ R := W.balance_bound F hM z
  have hg : ‖W.balance G z‖ ≤ R := W.balance_bound G hM z
  rw [sources,Prod.norm_def]
  simp only [norm_smul,Real.norm_two]
  exact max_le (by linarith [norm_add_le (W.centered z) (W.balance F z)])
    (by linarith [norm_nonneg (W.centered z)])

def update (z : State) : State :=
  (W.clamp (W.a z - avg (W.time z) + mean u),hodgeOp (W.sources F G z))

theorem update_cont : Continuous (W.update F G) :=
  (W.clamp_cont.comp ((W.a_cont.sub (continuous_avg.comp W.time.continuous)).add
    continuous_const)).prodMk (hodgeOp.continuous.comp (W.sources_cont F G))

theorem fixed (hM : 0 ≤ M) : ∃ z, W.update F G z = z := by
  obtain ⟨C,hC⟩ := W.sources_bounded F G hM
  let J := Icc (mean u) W.A ×ˢ closure (hodgeOp '' Metric.closedBall 0 C)
  have hJ : IsCompact J :=
    isCompact_Icc.prod (hodgeOp_isCompact.isCompact_closure_image_closedBall _)
  have hR : MapsTo (W.update F G) univ J := by
    intro z _
    exact ⟨W.range _,subset_closure ⟨_,mem_closedBall_zero_iff.mpr (hC z),rfl⟩⟩
  obtain ⟨z,_,hz⟩ := Degree.schauder_fixedPoint convex_univ isClosed_univ univ_nonempty
    (W.update_cont F G).continuousOn (mapsTo_univ _ _) hJ hR
  exact ⟨z,hz⟩

end Window

end RN


end

end NullPenrose.ShearedFit
