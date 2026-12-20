module

public import NullPenrose.Uniformization.FGSheetComparison

/-!
# Initial affine normalization from the finite restriction

The outgoing speed obtained from the area radius fixes a single affine
gauge on the common sheet. Differentiate the change of scale on tangent
vectors to recover the initial normal connection in that gauge. The
mixed matter contraction is needed only after optical saturation.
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

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


open AngularFlow

namespace Sheet
namespace InitialGauge
variable {P : Sheet} (I : P.InitialGauge)

/-- Change from the given affine parameter to initial radial speed one. -/
def normalized (x : Sph) (s : ℝ) := s / I.d (pt x)

lemma normalized_cont : Continuous I.normalized.uncurry :=
  continuous_snd.div (I.smooth.continuous.comp (continuous_pt.comp continuous_fst))
    (fun _ => (I.positive _).ne')

lemma radius_normalized (x : Sph) :
    HasDerivAt (fun s => P.radius x (I.normalized x s)) 1 0 := by
  have hd : HasDerivAt (P.radius x) (I.d (pt x)) (0 / I.d (pt x)) := by
    rw [zero_div,I.speed_eq]
    exact (P.initial x).hasDerivAt
  have h := hd.comp 0 ((hasDerivAt_id' 0).div_const (I.d (pt x)))
  rwa [mul_one_div_cancel (I.positive x).ne'] at h

def weight (x : Sph) := backShift I.d (pt x)

lemma weight_cont : Continuous I.weight := by
  have hg : Continuous (grad I.d) := continuous_pi fun i =>
    (I.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht : Continuous (tgrad I.d) := hg.sub ((hg.dotProduct continuous_id).smul continuous_id)
  exact ((I.smooth.continuous.comp continuous_pt).inv₀ (fun x => (I.positive x).ne')).neg.smul
    (ht.comp continuous_pt)

lemma weight_tangent (x : Sph) : I.weight x ⬝ᵥ pt x = 0 := by
  rw [weight,backShift,smul_dotProduct,tgrad_tan I.d _ (pt_dot_self x),smul_zero]

def rescale : Sheet where
  q x t := P.q x (I.normalized x t)
  regular := P.regular.comp (continuous_fst.prodMk I.normalized_cont)
  initial x := (I.radius_normalized x).differentiableAt
  w x := P.w x + I.weight x
  p x := I.d (pt x) * P.p x
  e x t := P.e x (I.normalized x t)
  w_cont := P.w_cont.add I.weight_cont
  p_cont := (I.smooth.continuous.comp continuous_pt).mul P.p_cont
  e_cont := P.e_cont.comp (continuous_fst.prodMk I.normalized_cont)
  tangent x := by rw [add_dotProduct,P.tangent,I.weight_tangent,add_zero]

lemma radius_cont : Continuous I.rescale.radius.uncurry := I.rescale.radius_cont

lemma initial (x : Sph) : HasDerivAt (I.rescale.radius x) 1 0 := I.radius_normalized x

end InitialGauge

namespace Restriction
variable {P : Sheet} {S : Physical} {F : Diffeo} (R : P.Restriction S F) (I : P.InitialGauge)

lemma rescaling :
    ∃ r : V3 → ℝ, ContDiff ℝ 1 r ∧
      ∀ x : Sph, r (pt x) = R.scale (pt x) / I.d (pt (F.φ x)) := by
  let g := R.scale / (I.d ∘ F.F)
  have hg (x : Sph) : ContDiffAt ℝ 1 g (pt x) := by
    refine R.smooth.contDiffAt.div
      (I.smooth.contDiffAt.comp _ ((F.fC _).of_le (by norm_num))) ?_
    rw [Function.comp_apply,F.f_eq]
    exact (I.positive _).ne'
  obtain ⟨r,hr,he⟩ := smooth_extension hg
  refine ⟨r,hr,fun x => ?_⟩
  rw [he]
  simp only [g,Pi.div_apply,Function.comp_apply,F.f_eq]

def rescaled := (R.rescaling I).choose

lemma regular : ContDiff ℝ 1 (R.rescaled I) := (R.rescaling I).choose_spec.1

lemma rescaled_eq (x : Sph) :
    R.rescaled I (pt x) = R.scale (pt x) / I.d (pt (F.φ x)) :=
  (R.rescaling I).choose_spec.2 x

lemma rescaled_pos (x : Sph) : 0 < R.rescaled I (pt x) := by
  rw [rescaled_eq]
  exact div_pos (R.positive _) (I.positive _)

lemma change_time (x : Sph) (s : ℝ) :
    I.normalized (F.φ x) (s / R.rescaled I (pt x)) = s / R.scale (pt x) := by
  rw [InitialGauge.normalized,div_div,rescaled_eq,div_mul_cancel₀ _ (I.positive _).ne']

lemma change_area (h : F.Oriented) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x)) :
    ray S x s = h.measure (pt x) * I.rescale.radius (F.φ x) (s / R.rescaled I (pt x)) := by
  change _ = _ * P.radius (F.φ x) (I.normalized _ _)
  rw [change_time,R.area h x hs]

lemma change_metric (w : ℝ × ℝ) (s : ℝ) (hs : s ∈ Icc 0 (S.X w).T) :
    let x := skyPt w
    let M := E (S.X w) s
    Mᵀ * M = block (Geometry.pulledAxes F w)
      (I.rescale.q (F.φ x) (s / R.rescaled I (pt x))) := by
  simp only [InitialGauge.rescale,change_time]
  exact R.metric w s hs

lemma change_pressure (x : Sph) :
    S.p (pt x) = R.rescaled I (pt x) * I.rescale.p (F.φ x) := by
  simp only [InitialGauge.rescale,R.pressure,rescaled_eq,← mul_assoc,
    div_mul_cancel₀ _ (I.positive _).ne']

lemma back_change (x : Sph) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    backShift R.scale (pt x) ⬝ᵥ v =
      I.weight (F.φ x) ⬝ᵥ fderiv ℝ F.F (pt x) v + backShift (R.rescaled I) (pt x) ⬝ᵥ v := by
  have ht := (dotProduct_comm _ _).trans hv
  have hf := (R.regular I).differentiable one_ne_zero (pt x)
  have hg := I.smooth.differentiable one_ne_zero (F.F (pt x))
  have hu := (hf.hasFDerivAt.mul (hg.hasFDerivAt.comp _ (F.diff x).hasFDerivAt))
  have hd := derivative_on_sphere (R.smooth.differentiable one_ne_zero (pt x))
    hu.differentiableAt (by
      intro y
      rw [Pi.mul_apply,Function.comp_apply,F.f_eq,rescaled_eq,
        div_mul_cancel₀ _ (I.positive _).ne']) ht
  have hp := R.positive x
  have hq := I.positive (F.φ x)
  have hk := (dotProduct_comm _ _).trans (F.tangent _ _ ht)
  simp only [InitialGauge.weight,backShift,smul_dotProduct,smul_eq_mul,
    tgrad_dot_tan hv,tgrad_dot_tan hk,hd,hu.fderiv,add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,Function.comp_apply,F.f_eq,rescaled_eq]
  field_simp
  ring

lemma change_torsion (x : Sph) (v : V3) (hv : v ⬝ᵥ pt x = 0) :
    connection S x 0 ⬝ᵥ v = I.rescale.w (F.φ x) ⬝ᵥ fderiv ℝ F.F (pt x) v +
      backShift (R.rescaled I) (pt x) ⬝ᵥ v := by
  rw [R.torsion _ _ hv,R.back_change I x hv,InitialGauge.rescale,add_dotProduct,add_assoc]

lemma saturated_shift (hsat : S.Saturated) (x : Sph) {s : ℝ} (hs : s ∈ Icc 0 (time S x))
    (b : V3 → V3) : S.shiftE b (s,pt x) = S.e s (pt x) := by
  obtain ⟨w,hw⟩ := represents x
  rw [time_eq S hw] at hs
  rw [← hw,Observer.n]
  dsimp only [Physical.shiftE,Physical.pairing]
  rw [S.j_eq w hs,hsat.density w hs.1,hsat.representative w hs,map_zero,zero_dotProduct,
    zero_div,mul_zero,sub_zero,mul_zero,zero_mul,add_zero]

/-- Only the equality case needs the stress tensor in the rescaled
parameter. Saturation has already killed the two components which would
mix with this contraction. -/
lemma change_matter (hsat : S.Saturated) (x : Sph) (s : ℝ) (hs : s ∈ Icc 0 (time S x)) :
    S.shiftE (backShift (R.rescaled I)) (s,pt x) =
      I.rescale.e (F.φ x) (s / R.rescaled I (pt x)) := by
  change _ = P.e _ (I.normalized (F.φ x) (s / R.rescaled I (pt x)))
  rw [change_time,← R.matter _ _ hs,saturated_shift hsat x hs,
    saturated_shift hsat x hs]

end Restriction
end Sheet
end Rest

end NullPenrose.Uniformization.FG
end
