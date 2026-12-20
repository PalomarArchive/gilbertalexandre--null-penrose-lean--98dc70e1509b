module

public import NullPenrose.ShearedComplete.RadiationVoltage
public import NullPenrose.ShearedComplete.RadiationEquality
public import NullPenrose.ShearedComplete.D3Pointwise

/-!
# Intrinsic continuity of the complete charge payment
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


namespace Radiation

variable {θ : Voltage} (A : Radiation) (S : D3Smooth) (h : A.Regular)
  (Z : Test θ) {ω : Angle} {w : ℕ → Angle} {s : ℝ}

lemma φ₁_cont (hs : 0 ≤ s) {x : V3} (hx : x ∈ S2) :
    ContinuousAt (Z.φ₁ s) x := by
  have hr : ContinuousAt (Z.radius s) x :=
    (Z.smooth_radius hs hx).continuousAt.comp (f := fun y => (s,y))
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have h := Z.sub_at hx
  have hd : ContinuousAt (fun y => D θ Z.a (Z.y y) (Z.radius s y)) x :=
    (h.range.smooth_D (h.above hs).le).continuousAt.comp
      (f := fun y => (Z.a,Z.y y,Z.radius s y))
      (continuousAt_const.prodMk_nhds (Z.smooth_y.continuous.continuousAt.prodMk_nhds hr))
  exact (continuousAt_const.div (hr.pow 2) (pow_ne_zero _ (h.pos hs).ne')).mul hd

include h in
lemma current_cont (hs : 0 ≤ s) {x : V3} (hx : x ∈ S2) :
    ContinuousAt (fun y => fderiv ℝ (Z.φ s) y (Maxwell.current A.star s y)) x := by
  have hf : ContDiffAt ℝ 2 (Z.φ s) x :=
    (Z.φ_smooth hs hx).comp x (f := fun y => (s,y))
      (contDiffAt_const.prodMk contDiffAt_id)
  have he : Continuous (Maxwell.current A.star s) :=
    (Horizon.cross_smooth (h.smooth.comp (contDiff_const.prodMk contDiff_id))
      contDiff_id).continuous
  exact (hf.continuousAt_fderiv (by norm_num)).clm_apply he.continuousAt


include h in
lemma payment_limit (he : S.layered.RegularField A.electric)
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)))
    (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    Tendsto (fun n => A.payment S.toComplete Z (w n) s) atTop
      (𝓝 (A.payment S.toComplete Z ω s)) := by
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  simp only [A.payment_eq _ _ _ _ hs.le,Maxwell.angular_tangent _ _ (Maxwell.current_tan ..)]
  exact (Tendsto.sub (((S.layered.tendsto_area hw hs.le).mul
    ((φ₁_cont Z hs.le hx).tendsto.comp hw)).mul (S.layered.tendsto_field he hw hs hn))
      ((A.current_cont h Z hs.le hx).tendsto.comp hw)).const_mul 2


variable (C : ℝ) (ω : Angle)

def principal :=
  (1-θ.val^2)*Z.a/2 - S.u (sky ω) + Z.correction ω - divS Z.b ω.1 ω.2 +
    (1-θ.val^2)*(S.X ω).ρ 0 / (2*Z.a)

def endpoint :=
  principal S Z ω + ∫ t in Ioi (0:ℝ), C/(1+t)^2

def positiveCost (s : ℝ) :=
  S.toComplete.price ω s - A.payment S.toComplete Z ω s -
    angular Z S.toComplete ω s + C/(1+s)^2

lemma principal_eq (hf : A.Matched S.toComplete h Z 0) :
    principal S Z ω =
      (A.beam S.toComplete h Z ω).operatorFar - (A.beam S.toComplete h Z ω).loss +
        (1-θ.val^2)*(S.X ω).ρ 0 / (2*Z.a) := by
  rw [principal,Beam.operatorFar,hf.plus ω,A.beam_c,A.beam_L,Test.correction,
    show (A.beam S.toComplete h Z ω).θ = θ from rfl,
    show (A.beam S.toComplete h Z ω).a = Z.a from rfl,
    show (A.beam S.toComplete h Z ω).u = S.u (sky ω) from S.radius ω,
    show (A.beam S.toComplete h Z ω).H = Z.H ω from rfl,Z.plus_H]
  simp [pair]
  ring

lemma endpoint_limit (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    Tendsto (fun n => endpoint S Z C (w n)) atTop (𝓝 (endpoint S Z C ω)) :=
  ((((tendsto_const_nhds.sub ((S.delay.continuous.tendsto _).comp hw)).add
    (Z.tendsto_correction hw)).sub (Z.tendsto_divergence hw)).add
      (((S.layered.tendsto_area hw le_rfl).const_mul _).div_const _)).add tendsto_const_nhds


variable {Q : ℝ}

lemma integral_eq (hl : S.toComplete.Laws) (hf : A.Matched S.toComplete h Z 0)
    (hw : A.Laws S.toComplete Z Q) :
    IntegrableOn (A.positiveCost S Z C ω) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), A.positiveCost S Z C ω t) =
      endpoint S Z C ω + A.gap S.toComplete h Z ω := by
  have hi := hw.smoothWork ω
  have ha := (cancellation Z S).1 ω
  have hr := (A.radial S.toComplete h Z ω hl S.layered.slow hw ha).2
  have hz := Tail.quadratic C
  refine ⟨(((hl.radial ω).fun_sub hi).fun_sub ha).fun_add hz,?_⟩
  simp only [positiveCost,endpoint]
  rw [integral_add (((hl.radial ω).fun_sub hi).fun_sub ha) hz,
    integral_sub ((hl.radial ω).fun_sub hi) ha,integral_sub (hl.radial ω) hi,
    A.principal_eq S h Z ω hf]
  rw [Complete.cost] at hr
  linarith

include h in
lemma positive_limit (hW : S.layered.RegularField S.W) (he : S.layered.RegularField S.e)
    (hf : S.layered.RegularField A.electric)
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi 0),
      Tendsto (fun n => A.positiveCost S Z C (w n) t) atTop
        (𝓝 (A.positiveCost S Z C ω t)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_off_finite (S.X ω).finite] with t ht hn
  simp only [positiveCost,angular_eq Z S _ (le_of_lt ht)]
  exact (((S.layered.tendsto_price hW he hw ht hn).sub
    (A.payment_limit S h Z hf hw ht hn)).sub
      (Z.tendsto_div (regular Z S) hw t)).add tendsto_const_nhds


lemma exact_all (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)
    (hw : A.Laws S.toComplete Z Q) (hW : S.layered.RegularField S.W)
    (he : S.layered.RegularField S.e) (hf : S.layered.RegularField A.electric)
    (hm : A.Matched S.toComplete h Z 0)
    (ht : 2*S.toComplete.energy = (1-θ.val^2)*S.toComplete.area + 2*θ.val*Q) :
    A.Exact S.toComplete h Z ω := by
  obtain ⟨C,hC⟩ := A.deficit_upper h Z S
  have hz := (hm.gap_zero hl S.layered.cancellation hw (cancellation Z S) hp ht).2.2
  refine A.exact_of_gap S.toComplete h Z ω hl S.layered.slow hw
    ((cancellation Z S).1 ω) (hm.plus ω) ?_
  refine zero_gap (F := A.positiveCost S Z C) (H := endpoint S Z C)
    (fun η => (A.integral_eq S h Z C η hl hm hw).1) ?_
    (fun η _ => A.positive_limit S h Z C η hW he hf)
    (fun η _ => endpoint_limit S Z C η)
    (fun η => (A.integral_eq S h Z C η hl hm hw).2)
    (fun η => A.gap_nonneg S.toComplete h Z η hw) hz ω
  intro η
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_off_finite (S.X η).finite] with t hs hn
  rw [Pi.zero_apply,positiveCost]
  linarith [hC η t hs (hw.cone η t hs hn)]

end Radiation

end RN


end

end NullPenrose.ShearedFit
