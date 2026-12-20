module

public import NullPenrose.Uniformization.FGMaxwellSaturation


/-!
# Maxwell conservation after optical saturation

The finite intercept varies with direction. Saturation still eliminates
the radiation by the residual energy condition. The two Maxwell equations
then make each area-weighted normal component constant along its ray.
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

open NullPenrose.ChargedPenrose
open RN RN.Maxwell RN.Maxwell.Field
open NullPenrose.ShearedSkyTransport (divZS)
open Polar

namespace Coulomb

variable {S : Physical} {D : Maxwell.Field} (h : S.Saturated) (m : D.Equations S)

include h in
lemma area (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    S.q (s,pt x) = (s + intercept S x)^2 := by
  obtain ⟨w,hw⟩ := represents x
  have hr : ray S x s = s + intercept S x := by
    rw [ray_eq S hw hs,intercept,← hw,h.radius w hs.1]
    rfl
  rw [← hr,ray,Real.sq_sqrt (S.q_pos _).le]

include h m

lemma radiation (w : RN.Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X w).T) :
    D.t (s,sky w) = 0 := by
  have hj : Field.normSq S (s,sky w) (D.t (s,sky w)) ≤ (S.X w).j s :=
    sub_nonneg.mp (m.dec w s hs).1
  rw [h.density w hs.1,normSq_eq S w hs] at hj
  have hd := (det_E_pos (S.X w) hs.1).ne'
  rw [div_le_iff₀ (sq_pos_of_ne_zero hd),zero_mul] at hj
  have hp := Current.Coulomb.zero_of_sq_P hd hj
  exact dotProduct_self_eq_zero.mp (projection_zero (axes_frame w) hp
    (D.tangent _ (nVec_dot_self _ _)))

lemma zero_current (w : RN.Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X w).T) :
    Maxwell.current (D.star S) s (sky w) = 0 ∧ Maxwell.current D.t s (sky w) = 0 := by
  simp [Maxwell.current,Field.star,radiation h m w hs]

omit h m in
lemma div_zero {V : Base → V3} (hV : ContDiff ℝ 2 V)
    (hv : ∀ w : RN.Angle, ∀ s ∈ Icc 0 (S.X w).T, Maxwell.current V s (sky w) = 0)
    (w : RN.Angle) {s : ℝ} (h₁ : 0 < s) (h₂ : s < S.T (sky w)) :
    divZS (Maxwell.current V) s w = 0 := by
  let U := fun p : Base => Maxwell.current V p.1 p.2
  have hu : ContDiff ℝ 1 U :=
    Horizon.cross_smooth (hV.of_le (by norm_num)) contDiff_snd
  have he : jdiv U s w.1 w.2 = 0 := by
    apply jdiv_zero_cap S.time.continuous hu h₂
    intro θ φ ht
    exact hv (θ,φ) s ⟨h₁.le,ht.le.trans_eq (S.graph (θ,φ)).symm⟩
  rw [jdiv_slice hu] at he
  exact he

omit h m in
lemma constant {f : Base → ℝ} (hf : Continuous f) (w : RN.Angle)
    (hd : ∀ t, 0 < t → t < S.T (sky w) →
      HasDerivAt (fun r => density S f r (sky w)) 0 t) {s : ℝ}
    (hs : s ∈ Icc 0 (S.X w).T) :
    density S f s (sky w) = density S f 0 (sky w) := by
  rcases hs.1.eq_or_lt with rfl|h₀
  · rfl
  let g := fun r => density S f r (sky w)
  have hc : Continuous g := (S.q_C2.continuous.mul hf).comp
    (continuous_id'.prodMk continuous_const)
  obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h₀ hc.continuousOn
    (fun t ht => hd t ht.1 (ht.2.trans_le (hs.2.trans_eq (S.graph w))))
  rw [sub_zero,eq_div_iff h₀.ne',zero_mul] at he
  exact sub_eq_zero.mp he.symm

lemma electric (w : RN.Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X w).T) :
    density S D.p s (sky w) = density S D.p 0 (sky w) := by
  apply constant D.hp w _ hs
  intro t ht ht'
  exact (m.electric w t ht ht').congr_deriv
    (div_zero (D.smooth_star S) (fun w _ hw => (zero_current h m w hw).1) w ht ht')

lemma magnetic (w : RN.Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X w).T) :
    density S D.b s (sky w) = density S D.b 0 (sky w) := by
  apply constant D.hb w _ hs
  intro t ht ht'
  exact (m.magnetic w t ht ht').congr_deriv
    (div_zero D.ht (fun w _ hw => (zero_current h m w hw).2) w ht ht')

variable (S D) in
def first (x : Sph) := density S D.p 0 (pt x)
variable (S D) in
def second (x : Sph) := density S D.b 0 (pt x)
variable (S D) in
def total (x : Sph) := first S D x ^ 2 + second S D x ^ 2

lemma flux_eq (x : Sph) : D.H S (pt x) = total S D x := by
  obtain ⟨w,hw⟩ := represents x
  have ht : S.T (sky w) ∈ Icc 0 (S.X w).T := by
    rw [← show (S.X w).T = S.T (sky w) from S.graph w]
    exact ⟨(S.X w).hT.le,le_rfl⟩
  have hz : sky w = pt x := hw
  obtain ⟨he,hb⟩ := zero_current h m w ht
  rw [total,first,second,← hz,Field.H,Field.ge,Field.gm,Field.trace,Field.trace,
    he,hb,map_zero,add_zero,add_zero,electric h m w ht,magnetic h m w ht]

lemma components (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    D.t (s,pt x) = 0 ∧
      D.p (s,pt x) = first S D x / (s + intercept S x)^2 ∧
      D.b (s,pt x) = second S D x / (s + intercept S x)^2 := by
  obtain ⟨w,hw⟩ := represents x
  have ht : s ∈ Icc 0 (S.X w).T := by rw [← Rest.time_eq S hw]; exact hs
  have hz : sky w = pt x := hw
  have he := electric h m w ht
  have hb := magnetic h m w ht
  rw [hz,Field.density,area h x hs,mul_comm] at he hb
  have hp := (sq_pos_of_pos (add_pos_of_nonneg_of_pos hs.1 (intercept_pos S x))).ne'
  exact ⟨hz ▸ radiation h m w ht,(eq_div_iff hp).mpr he,(eq_div_iff hp).mpr hb⟩

lemma matter_bound (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    total S D x / (s + intercept S x) ^ 4 ≤ matter S x s := by
  obtain ⟨w,hw⟩ := represents x
  have ht : s ∈ Icc 0 (S.X w).T := by rw [← Rest.time_eq S hw]; exact hs
  have hz : sky w = pt x := hw
  obtain ⟨_,hp,hb⟩ := components h m x hs
  have he : D.p (s,sky w)^2 + D.b (s,sky w)^2 ≤ S.e s (sky w) :=
    sub_nonneg.mp (m.dec w s ht).2.1
  rw [hz,hp,hb,div_pow,div_pow,← add_div,← pow_mul] at he
  exact he

lemma rate_bound (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    total S D x / (s + intercept S x) ^ 2 ≤ rate S x s := by
  have hr : ray S x s = s + intercept S x := by
    rw [ray,area h x hs,Real.sqrt_sq (add_nonneg hs.1 (Rest.intercept_pos _ _).le)]
  rw [rate_round h x hs,hr]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) ?_
  have hp := add_pos_of_nonneg_of_pos hs.1 (Rest.intercept_pos S x)
  exact (show total S D x / (s + intercept S x) ^ 2 =
    (s + intercept S x)^2 * (total S D x / (s + intercept S x)^4) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left (matter_bound h m x hs) (sq_nonneg _))

end Coulomb
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
