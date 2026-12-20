module

public import NullPenrose.Uniformization.FGMaxwellCost

/-!
# Charged rigidity in a common affine gauge

Equality at infinity is equivalent to the charged radial geometry above the
extremal threshold. The argument recovers roundness from the actual pulled-back
screen blocks, with a Jacobian fixed by the sky maps. The converse uses the
finite Maxwell data and the compensated energy limit.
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
open NullPenrose.ChargedPenrose Polar Rest.Exhaustion

variable {A : Data} {B : A.Atlas} {a Q : ℝ} {D : Exhaustion B a}
    {O : Observer} {J : A.GeneratorFlow 1} {P : Rest.Sheet}

/-- Intrinsic charged equality geometry in the original affine coordinate.
The derivative of the initial area radius fixes the change of parameter to
the rest frame, including the torsion correction. -/
structure RNGeometry (P : Rest.Sheet) (a Q : ℝ) : Prop where
  expanding : ∀ x, 0 < P.speed x
  metric : ∀ x t, 0 ≤ t → ∀ u v : V3, u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
    P.q x t u ⬝ᵥ v = (a + P.speed x*t)^2 * (u ⬝ᵥ v)
  pressure : ∀ x, P.p x = 0
  torsion : ∀ x, P.w x = (P.speed x)⁻¹ • tgrad (P.speed ∘ pole) (pt x)
  energy : ∀ x t, 0 ≤ t → P.e x t = Q^2/(a + P.speed x*t)^4

lemma affine_metric (V : D.Common O J) (h : B.AlignedJets) (hr : (V.clock h).Affine a)
    (x : Sph) (t : ℝ) (ht : 0 ≤ t) : ∀ u v : V3, u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
    V.q x t u ⬝ᵥ v = (a+t)^2 * (u ⬝ᵥ v) := by
  obtain ⟨w,hw⟩ := represents x
  have hx : skyPt w = x := sph_ext hw
  subst x
  apply (round_iff (axes_frame w) _ _).mp
  let C := V.clock h
  have hj := C.measure_limit (skyPt w)
  have hlim : Tendsto (fun n => (C.jac n (skyPt w) * t + C.jac n (skyPt w) * a)^2 • (1 : M2))
      atTop (𝓝 ((a+t)^2 • (1 : M2))) := by
    simpa only [one_mul,add_comm t a] using
      (((hj.mul_const t).add (hj.mul_const a)).pow 2).smul_const (1 : M2)
  refine tendsto_nhds_unique (V.block_limit h w t) (hlim.congr' ?_)
  filter_upwards [(C.stop_limit (D.cap_limit O (skyPt w))).eventually (eventually_ge_atTop t)]
    with n hn
  have hs := C.at_time n (skyPt w) ⟨ht,hn⟩
  rw [Rest.time_eq _ (pt_skyPt w).symm] at hs
  have hm := V.metric n w _ hs
  dsimp only at hm
  change _ = block _ (V.q _ (C.scale n (skyPt w) * t / C.scale n (skyPt w))) at hm
  rw [mul_div_cancel_left₀ _ (C.expanding _ _).ne',hr.metric n w hs.1,
    hr.scale_eq] at hm
  exact hm


variable (H : D.OnSheet O J P) (h : B.AlignedJets)

lemma affine_of_RN (ha : 0 < a) (hp : RNGeometry P a Q) :
    (H.clock h).Affine a := by
  intro x s hs
  let I := H.initialGauge
  let t := I.normalized x s
  have ht : 0 ≤ t := div_nonneg hs (I.positive _).le
  obtain ⟨u,v,hf⟩ := CK.frame_at (pt_dot_self x)
  let U := ![u,v]
  have F : Frame (U 0) (U 1) (pt x) := hf
  have hu := (round_iff F _ _).mpr (hp.metric x t ht)
  have he : P.speed x * t = s := by
    rw [← I.speed_eq]
    exact mul_div_cancel₀ _ (I.positive x).ne'
  change Rest.Geometry.radius x (P.q x t) = _
  rw [Rest.Geometry.radius,Rest.Geometry.gramDet,det_block F,hu,he,Matrix.det_smul,Matrix.det_one,mul_one]
  change Real.sqrt (Real.sqrt (((a+s)^2)^2)) = a + s
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (by positivity)]

lemma intrinsic_iff (hr : (H.clock h).Affine a) :
    Spherical ((H.common h hr).gauge h) a Q ↔ RNGeometry P a Q := by
  let I := H.initialGauge
  constructor
  · intro he
    refine ⟨I.speed_pos,?_,?_,?_,?_⟩
    · intro x s hs u v hu hv
      have ht := affine_metric (H.common h hr) h hr x (I.d (pt x)*s)
        (mul_nonneg (I.positive _).le hs) u v hu hv
      change P.q x (I.normalized x (I.d (pt x)*s)) u ⬝ᵥ v = _ at ht
      rw [I.at_time,I.speed_eq] at ht
      exact ht
    · intro x
      have hp : I.d (pt x) * P.p x = 0 := he.pressure x
      exact (mul_eq_zero.mp hp).resolve_left (I.positive x).ne'
    · intro x
      have hw : P.w x + I.weight x = 0 := he.torsion x
      rw [I.weight_eq,← sub_eq_add_neg] at hw
      exact sub_eq_zero.mp hw
    · intro x t ht
      have he' : P.e x (I.normalized x (I.d (pt x)*t)) = Q^2/(I.d (pt x)*t+a)^4 :=
        he.energy x _ (mul_nonneg (I.positive _).le ht)
      rwa [I.at_time,I.speed_eq,add_comm] at he'
  · intro he
    refine ⟨hr,?_,?_,?_⟩
    · intro x
      change I.d (pt x) * P.p x = _
      rw [he.pressure,mul_zero]
    · intro x
      change P.w x + I.weight x = _
      rw [I.weight_eq,he.torsion,add_neg_cancel]
    · intro x t ht
      change P.e x (I.normalized x t) = _
      rw [he.energy x (I.normalized x t) (div_nonneg ht (I.positive x).le),← I.speed_eq,
        Sheet.InitialGauge.normalized,mul_div_cancel₀ _ (I.positive x).ne',add_comm]

include H h

theorem equality_iff (ha : 0 < a) (he : P.horizon = a) (ho : RestObserver A a Q O)
    (L : Series (D.boosted O) a A.nu Q)
    (hl : Tendsto L.costAt atTop (𝓝 (observedEnergy A O))) :
    A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mCharged A.nu Q a ^ 2) ↔
      ChargedPenrose.ae A.nu Q ≤ a ∧ RNGeometry P a Q := by
  rw [← ho.energy ha]
  constructor
  · intro heq
    rw [heq] at hl
    have hr := optical_saturation H h he ha L hl
    let G := (H.common h hr).gauge h
    exact ⟨(Series.extremal G hr ha L A.nu_pos.le hl).1,
      (intrinsic_iff H h hr).mp (spherical G hr ha (D.cap_limit O) L A.nu_pos.le hl)⟩
  · rintro ⟨hb,hP⟩
    have hr := affine_of_RN H h ha hP
    exact tendsto_nhds_unique hl (((intrinsic_iff H h hr).mpr hP).cost_limit L ha hb)

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
