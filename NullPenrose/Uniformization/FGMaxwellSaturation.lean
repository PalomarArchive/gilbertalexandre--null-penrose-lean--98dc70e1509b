module

public import NullPenrose.Uniformization.FGMaxwellClock
public import NullPenrose.Uniformization.FGMaxwellSamples


/-!
# Optical saturation in the limiting charged rest frame

The area radius diverges along every ray. This follows by transporting
the terminal cuts to a fixed label through the measured round maps.
Consequently vanishing volume loss forces an affine area profile even
when the extremal radius exceeds the initial one.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open EM
variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer}
  {G : A.GeneratorFlow 5} {W U : TwoForm} {P : ℝ → Cyl → Event}

open NullPenrose.ChargedPenrose

variable {a Q : ℝ} {V : Sheet} {J : A.GeneratorFlow 1}
    {D : Exhaustion B a}

lemma cap_moving (D : Exhaustion B a) (O : Observer) (x : ℕ → Sph) :
    Tendsto (fun n => time (D.boosted O n) (x n) + intercept (D.boosted O n) (x n))
      atTop atTop := by
  choose w hw using fun n => represents (x n)
  let u := fun n => skyPt (O.source (w n))
  have hs : Tendsto (fun n => B.scale (D.z n) (u n)) atTop (𝓝 1) := by
    obtain ⟨C,_,h⟩ := B.aligned
    have hz : Tendsto D.z atTop (𝓝 0) := D.wall_limit.mono_right nhdsWithin_le_nhds
    have h₁ : Tendsto (fun n => 1 - D.z n ^ 2 / 4) atTop (𝓝 1) := by
      simpa using ((hz.pow 2).div_const 4).const_sub 1
    have h₂ : Tendsto (fun n => C * D.z n ^ 3) atTop (𝓝 0) := by
      simpa using (hz.pow 3).const_mul C
    have hl := h₁.sub h₂
    have hu := h₁.add h₂
    rw [sub_zero] at hl
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
    · filter_upwards [D.wall_limit.eventually h] with n hn
      linarith [(abs_le.mp (hn.1 (u n)).2).1]
    · filter_upwards [D.wall_limit.eventually h] with n hn
      linarith [(abs_le.mp (hn.1 (u n)).2).2]
  have hr : Tendsto (fun n => B.radius (D.z n) (u n)) atTop atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp D.wall_limit).atTop_mul_pos
      (mul_pos A.length zero_lt_one) (hs.const_mul A.L)).congr fun n => ?_
    rw [Data.Atlas.radius,div_eq_mul_inv,mul_comm]
    rfl
  obtain ⟨y,_,hy⟩ := (isCompact_univ (X := Sph)).exists_isMinOn
    ⟨u 0,mem_univ _⟩ (O.f_C1.continuous.comp continuous_pt).continuousOn
  apply tendsto_atTop_mono' _ _ (hr.const_mul_atTop (O.fpos (pt y)))
  filter_upwards [hr.eventually (eventually_ge_atTop 0)] with n hn
  have hlo : O.f (pt y) ≤ O.factor (w n) := by
    have he : O.f (pt y) ≤ O.f (pt (u n)) := hy (mem_univ _)
    rw [show pt (u n) = Observer.n (O.source (w n)) from pt_skyPt _] at he
    exact he
  refine (mul_le_mul_of_nonneg_right hlo hn).trans_eq ?_
  rw [time,intercept,← hw,Exhaustion.boosted,O.cut,O.delay,← mul_add,← (D.endpoint n).radius]
  simp only [u,pt_skyPt,GraphCoframe.R_eq]
  rfl

lemma large (H : D.OnSheet O J V) (h : B.AlignedJets) (x : Sph) (M : ℝ) :
    ∃ s > 0, M < (H.clock h).v x s := by
  let C := H.clock h
  let y : ℕ → Sph := fun n => (D.labels O J n).φ.symm x
  have hu := (D.label_convergence O J h).measure_bounded (D.labels_oriented O J)
  have hv := (cap_moving D O y).eventually (eventually_gt_atTop (2 * |M|))
  obtain ⟨n,h₁,h₂⟩ := (hu.and hv).exists
  refine ⟨C.stop n (y n),C.stop_pos _ _,?_⟩
  have hj : C.jac n (y n) ≤ 2 := (h₁ (y n)).2.1
  have he : C.label n (y n) = x := (D.labels O J n).φ.apply_symm_apply _
  rw [C.last,he] at h₂
  by_contra! hn
  exact h₂.not_ge ((mul_le_mul_of_nonneg_left (hn.trans (le_abs_self M))
      (C.positive n (y n)).le).trans (mul_le_mul_of_nonneg_right hj (abs_nonneg _)))

lemma optical_saturation (H : D.OnSheet O J V) (h : B.AlignedJets)
    (he : V.horizon = a) (ha : 0 < a) (L : Series (D.boosted O) a A.nu Q)
    (hl : Tendsto L.costAt atTop (𝓝 (mCharged A.nu Q a))) :
    (H.clock h).Affine a := by
  obtain ⟨M,_,hM⟩ := L.rms_bound A.nu_pos hl
  apply affine (H.clock h) ha _ (D.boosted_area O) (D.cap_limit O) (large H h)
    ⟨M,hM⟩ (L.surplus_limit A.nu_pos hl)
  have hz (x : Sph) : (H.clock h).v x 0 = V.radius x 0 := by
    change V.radius x (H.initialGauge.normalized x 0) = _
    rw [Sheet.InitialGauge.normalized,zero_div]
  simp_rw [hz]
  exact he

/-- The optimizing boost for a charged comparison. -/
structure RestObserver (A : Data) (a Q : ℝ) (O : Observer) : Prop where
  axis : inner ℝ (WithLp.toLp 2 O.v : Fit.E3) A.boundaryDipole = -‖A.boundaryDipole‖
  rapidity : Real.sinh O.t = ‖A.boundaryDipole‖ / mCharged A.nu Q a

lemma rest_observer (A : Data) (a Q : ℝ) : ∃ O, RestObserver A a Q O := by
  obtain ⟨v,hv,hd⟩ := SkyMomentum.opposite_axis A.boundaryDipole
  exact ⟨⟨v,Real.arsinh (‖A.boundaryDipole‖ / mCharged A.nu Q a),hv⟩,hd,Real.sinh_arsinh _⟩

theorem RestObserver.energy (ho : RestObserver A a Q O) (ha : 0 < a) :
    observedEnergy A O = mCharged A.nu Q a ↔
      A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mCharged A.nu Q a ^ 2) := by
  have hm : 0 < mCharged A.nu Q a := mCharged_pos ha A.nu_pos.le
  have hp := mul_pos (Real.cosh_pos O.t) hm
  have hyp := Real.cosh_sq_sub_sinh_sq O.t
  rw [ho.rapidity] at hyp
  field_simp at hyp
  have hc : (Real.cosh O.t * mCharged A.nu Q a)^2 =
      ‖A.boundaryDipole‖^2 + mCharged A.nu Q a^2 := by nlinarith
  rw [← hc,Real.sqrt_sq hp.le,observedEnergy,ho.axis,ho.rapidity]
  constructor
  · intro he
    field_simp at he
    apply mul_left_cancel₀ hp.ne'
    linarith
  · intro he
    rw [he]
    field_simp
    nlinarith

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
