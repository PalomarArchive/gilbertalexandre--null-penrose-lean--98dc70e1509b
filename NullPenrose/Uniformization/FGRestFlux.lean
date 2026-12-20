module

public import NullPenrose.Uniformization.FGRestReadings

/-!
# Dyonic fields on every finite rest-sky cut

The terminal slope fixes the affine scale on each ray. The momentum
equation propagates zero torsion and the mixed Einstein component
becomes the radial Coulomb energy. Conservation and equality in the
integrated Cauchy inequality then determine the two flux components
separately at every level, also for zero charge.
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

open EM NullPenrose.ChargedPenrose AffineChart

open NullPenrose.ChargedPenrose Coulomb Polar
namespace RoundLevel

variable {P : Sheet} {S : Physical} {a Q : ℝ}
    (R : P.Restriction S Diffeo.identity) (h : RNGeometry P a Q)
    (ha : 0 < a)

lemma identity_oriented : Diffeo.identity.Oriented := by
  intro x
  rw [Diffeo.jacobian_identity]
  exact zero_lt_one

include h ha in
lemma radius (x : Sph) {s : ℝ} (hs : 0 ≤ s) : P.radius x s = a + P.speed x*s := by
  obtain ⟨w,hw⟩ := represents x
  have hx : skyPt w = x := sph_ext hw
  subst x
  have ht := (Exhaustion.round_iff (axes_frame w) _ _).mpr
    (h.metric (skyPt w) s hs)
  rw [Sheet.radius,Geometry.radius,Geometry.gramDet,pt_skyPt,det_block (axes_frame w),
    ht,Matrix.det_smul,Matrix.det_one,mul_one]
  have hp := h.expanding (skyPt w)
  change Real.sqrt (Real.sqrt (((a+P.speed (skyPt w)*s)^2)^2)) = _
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (by positivity)]

include R h ha

lemma ray_eqn (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    ray S x s = a + P.speed x * (s/R.scale (pt x)) := by
  rw [R.area identity_oriented x hs,Diffeo.Oriented.measure_eq,Diffeo.jacobian_identity,
    Real.sqrt_one,one_mul]
  exact radius h ha x (div_nonneg hs.1 (R.positive _).le)

lemma scale (x : Sph) : R.scale (pt x) = P.speed x := by
  obtain ⟨w,hw⟩ := represents x
  have hc : P.speed x / R.scale (pt x) = 1 := by
    refine unit_slope (X := S.X w) (u := a) ?_
    intro s hs
    rw [← Rest.time_eq S hw] at hs
    rw [← ray_eq S hw hs,ray_eqn R h ha x hs]
    ring
  exact ((div_eq_one_iff_eq (R.positive x).ne').mp hc).symm

lemma delay (x : Sph) : intercept S x = a := by
  have ht := ray_eqn R h ha x (s := time S x) ⟨(time_pos _ _).le,le_rfl⟩
  rw [ray_last,scale R h ha,mul_div_cancel₀ _ (h.expanding _).ne'] at ht
  linarith

lemma saturation : S.Saturated := by
  intro x hx
  obtain ⟨x,rfl⟩ := Relabel.unit hx
  have hi := initial_sq S x
  have hh := ray_eqn R h ha x (s := 0) ⟨le_rfl,(time_pos _ _).le⟩
  rw [zero_div,mul_zero,add_zero] at hh
  change initial S x = a at hh
  rw [hh,← delay R h ha x] at hi
  exact hi.symm


lemma constant_delay (x : Sph) : tgrad S.u (pt x) = 0 := by
  have hu := S.delay.differentiable (by norm_num) (pt x)
  rw [← Pi.zero_apply (M := fun _ : V3 => V3) (pt x),← tgrad_const a]
  ext i
  rw [tgrad_component,tgrad_component]
  exact derivative_on_sphere hu (differentiableAt_const _) (delay R h ha)
    (project_tan x (basis i))

lemma initial_twist (x : Sph) : connection S x 0 = 0 := by
  let I : P.InitialGauge := ⟨R.scale,R.smooth,R.positive,scale R h ha⟩
  have hw : P.w x + backShift R.scale (pt x) = 0 := by
    change P.w x + I.weight x = 0
    rw [I.weight_eq,h.torsion,add_neg_cancel]
  have hh : connection S x 0 ⬝ᵥ pt x = 0 := tproj_tangent (pt_dot_self x) _
  apply dotProduct_self_eq_zero.mp
  rw [R.torsion x _ hh]
  change P.w x ⬝ᵥ fderiv ℝ id (pt x) _ + _ = 0
  rw [fderiv_id,ContinuousLinearMap.id_apply,← add_dotProduct,hw,zero_dotProduct]

lemma zero_twist (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    connection S x s = 0 := by
  have ht := MomentumLaw.connection_law (saturation R h ha) x hs
  rw [initial_twist R h ha,constant_delay R h ha,smul_zero,smul_zero,sub_zero] at ht
  exact (smul_eq_zero.mp ht).resolve_left
    (pow_ne_zero _ (add_pos_of_nonneg_of_pos hs.1 (Rest.intercept_pos _ _)).ne')

lemma energy (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    S.e s (pt x) = Q^2/(s+a)^4 := by
  have hm := R.matter x s hs
  rw [Sheet.Restriction.saturated_shift (saturation R h ha) _ hs] at hm
  change S.e s (pt x) = P.e x (s/R.scale (pt x)) at hm
  rw [hm,h.energy x _ (div_nonneg hs.1 (R.positive _).le),scale R h ha,
    mul_div_cancel₀ _ (h.expanding _).ne',add_comm]


variable {D : RN.Maxwell.Field} (m : D.Equations S) (hQ : D.totalCharge S = Q)

include m

lemma pointwise (x : Sph) : total S D x ≤ Q^2 := by
  have hs : (0:ℝ) ∈ Icc 0 (time S x) := ⟨le_rfl,(time_pos _ _).le⟩
  have hm := matter_bound (saturation R h ha) m x hs
  rw [Rest.matter,energy R h ha x hs,delay R h ha,zero_add] at hm
  exact (div_le_div_iff_of_pos_right (pow_pos ha _)).mp hm

include hQ

lemma constant_pairing (x : Sph) : paired S D x = Q^2 := by
  let _ := round_sky_full_support
  let f := fun y => Q^2 - paired S D y
  have hf : Continuous f := continuous_const.sub paired_cont
  have hi : (∫ y, f y ∂skyMeasure) = 0 := by
    unfold f
    rw [integral_sub (compact_integrable continuous_const) (compact_integrable paired_cont),
      integral_const,integral_paired,hQ,probReal_univ,one_smul,sub_self]
  have hp (y : Sph) : paired S D y ≤ Q^2 := by
    have hh := @paired_bound S D y
    rw [hQ] at hh
    apply hh.trans
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [mul_pow,Real.sq_sqrt (total_nonnegative _)]
    exact (mul_le_mul_of_nonneg_left (pointwise R h ha m y) (sq_nonneg Q)).trans_eq
      (pow_two _).symm
  have hv := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ f from fun y => sub_nonneg.mpr (hp y)) (compact_integrable hf)).mp hi
  exact (sub_eq_zero.mp (congrFun (Measure.eq_of_ae_eq hv hf continuous_const) x)).symm

lemma constant_fields (x : Sph) :
    first S D x = D.Q S ∧ second S D x = D.magneticCharge S := by
  have hp := constant_pairing R h ha m hQ x
  have hn := @norm_identity S D
  rw [hQ] at hn
  have he : (first S D x - D.Q S)^2 + (second S D x - D.magneticCharge S)^2 ≤ 0 := by
    have hh := pointwise R h ha m x
    unfold total at hh
    unfold paired at hp
    linear_combination hh - 2 * hp - hn
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) he) (sq_nonneg _))),
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (le_trans (le_add_of_nonneg_left (sq_nonneg _)) he) (sq_nonneg _)))⟩


/-- On every finite portion cut in the rest sky, equality of the
mixed energy with the Coulomb density forces constant fluxes of the
two components separately. Both may vanish. -/
theorem dyonic (he : P.horizon = a) : D.Dyonic S := by
  have hu := (R.horizon_eq identity_oriented).trans he
  have hp (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
      D.t (s,pt x) = 0 ∧ D.p (s,pt x) = D.Q S / (s+S.aC)^2 ∧
      D.b (s,pt x) = D.magneticCharge S / (s+S.aC)^2 := by
    have ht := components (saturation R h ha) m x hs
    rw [(constant_fields R h ha m hQ x).1,(constant_fields R h ha m hQ x).2,
      delay R h ha,← hu] at ht
    exact ht
  refine ⟨saturation R h ha,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := Relabel.unit hy
    exact (delay R h ha x).trans hu.symm
  · intro y hy
    obtain ⟨x,rfl⟩ := Relabel.unit hy
    rw [R.pressure,h.pressure,mul_zero]
  · intro y hy s hs
    obtain ⟨x,rfl⟩ := Relabel.unit hy
    exact zero_twist R h ha x hs
  · intro y hy s hs
    obtain ⟨x,rfl⟩ := Relabel.unit hy
    rw [energy R h ha x hs,hQ,hu,div_pow,← pow_mul]
  · intro y hy s hs
    obtain ⟨x,rfl⟩ := Relabel.unit hy
    exact (hp x hs).1
  · intro y hy s hs
    obtain ⟨x,rfl⟩ := Relabel.unit hy
    exact (hp x hs).2.1
  · intro y hy s hs
    obtain ⟨x,rfl⟩ := Relabel.unit hy
    exact (hp x hs).2.2

end RoundLevel
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
