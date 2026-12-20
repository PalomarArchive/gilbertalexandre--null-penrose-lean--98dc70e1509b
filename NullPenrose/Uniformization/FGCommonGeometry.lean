module

public import NullPenrose.Uniformization.FGLabelMetric

/-!
# Common affine geometry and the AdS rigidity hypothesis

A common sheet is given by the two-metric in the limiting rest sky,
its initial normal data and the matter contraction in that gauge.
The ray labels, area factors, derivative estimates and bounds in the
rigidity argument are obtained from the metric and the null flow.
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

namespace Exhaustion
variable {A : Data} {B : A.Atlas} {a : ℝ} {D : Exhaustion B a} {O : Observer}
  {G : A.GeneratorFlow 1}

/-- Common physical data in the angular coordinates at the conformal
boundary. The affine scale takes the initial-radius gauge into each
terminal gauge. The two-metric is compared on the two pulled-back axes.
The remaining comparisons are the usual null rescalings of the normal
pair, including the change in the sections used to contract the matter
tensor. There is no assumption on the asymptotics of the affine scales. -/
structure Common (D : Exhaustion B a) (O : Observer) (G : A.GeneratorFlow 1) where
  q : Sph → ℝ → Endo
  regular : Continuous q.uncurry
  normalized : ∀ x, HasDerivAt (fun s => Geometry.radius x (q x s)) 1 0
  scale : ℕ → V3 → ℝ
  smooth : ∀ n, ContDiff ℝ 1 (scale n)
  positive : ∀ n x, 0 < scale n (pt x)
  metric : ∀ n w, ∀ s ∈ Icc 0 ((D.boosted O n).X w).T,
    let x := skyPt w
    let L := D.labels O G n
    let M := E ((D.boosted O n).X w) s
    Mᵀ * M = block (Geometry.pulledAxes L w)
      (q (L.φ x) (s / scale n (pt x)))
  w₀ : Sph → V3
  p₀ : Sph → ℝ
  e : Sph → ℝ → ℝ
  w_cont : Continuous w₀
  p_cont : Continuous p₀
  e_cont : Continuous e.uncurry
  tangent : ∀ x, w₀ x ⬝ᵥ pt x = 0
  pressure : ∀ n x, (D.boosted O n).p (pt x) = scale n (pt x) * p₀ ((D.labels O G n).φ x)
  torsion : ∀ n x b, b ⬝ᵥ pt x = 0 → connection (D.boosted O n) x 0 ⬝ᵥ b =
    w₀ ((D.labels O G n).φ x) ⬝ᵥ fderiv ℝ (D.labels O G n).F (pt x) b +
      backShift (scale n) (pt x) ⬝ᵥ b
  matter : ∀ n x, ∀ s ∈ Icc 0 (time (D.boosted O n) x),
    (D.boosted O n).shiftE (backShift (scale n)) (s,pt x) =
      e ((D.labels O G n).φ x) (s / scale n (pt x))

namespace Common
variable (P : D.Common O G) (h : B.AlignedJets)

def clock : Clock (D.boosted O) where
  v x t := Geometry.radius x (P.q x t)
  continuous := by
    have hp : Continuous (fun p : Sph × ℝ => (p.1,P.q p.1 p.2)) :=
      continuous_fst.prodMk P.regular
    rw [Function.uncurry_def]
    simpa only [Function.comp_def] using Geometry.radius_cont.comp hp
  normalized := P.normalized
  label n := (D.labels O G n).φ
  aligned x := (D.label_convergence O G h).point (n := id) tendsto_id
    (tendsto_const_nhds (x := x))
  jac n x := (D.labels_oriented O G n).measure (pt x)
  positive n := (D.labels_oriented O G n).measure_pos
  measure_limit x := ((D.label_convergence O G h).measure (D.labels_oriented O G)).value
    (n := id) tendsto_id (tendsto_const_nhds (x := x))
  scale n x := P.scale n (pt x)
  expanding := P.positive
  area n x s hs := by
    obtain ⟨w,hw⟩ := represents x
    rw [time_eq _ hw] at hs
    have hx : skyPt w = x := sph_ext hw
    subst x
    exact Geometry.ray_of_pullback _ (D.labels_oriented O G n) w hs _ (P.metric n w s hs)

def gauge : Gauge (P.clock h) where
  label n := (D.labels O G n).F
  labels n := (D.labels O G n).f_eq
  derivative x b hb := by
    have ht := (dotProduct_comm _ _).trans hb
    have hg := Frames.derivative (f := D.labels O G) (f₀ := Diffeo.identity)
      (D.label_convergence O G h).frames (n := id) tendsto_id (tendsto_const_nhds (x := x))
      (tendsto_const_nhds (x := b)) (fun _ => ht) ht
    simpa only [show Diffeo.identity.F = id from rfl,fderiv_id,ContinuousLinearMap.id_apply,id_eq]
      using hg
  measureScale n := (D.labels_oriented O G n).measure
  affineScale := P.scale
  measure_C1 n := (D.labels_oriented O G n).measure_regular
  affine_C1 := P.smooth
  measure_eq _ _ := rfl
  affine_eq _ _ := rfl
  jacobian n := (D.labels_oriented O G n).jacobian_eq
  grad_limit := (D.label_convergence O G h).measure_gradient (D.labels_oriented O G)
  bounded := (D.label_convergence O G h).measure_bounded (D.labels_oriented O G)
  w₀ := P.w₀
  p₀ := P.p₀
  e := P.e
  w_cont := P.w_cont
  p_cont := P.p_cont
  e_cont := P.e_cont
  tangent := P.tangent
  pressure := P.pressure
  torsion := P.torsion
  matter := P.matter

include P h in
/-- The aligned coordinates and the null flow now supply all the
angular control needed in the finite-to-infinite comparison. -/
theorem schwarzschild_iff (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O) :
    A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ↔
      SchwarzschildLimit (D.boosted O) a A.nu :=
  D.schwarzschild_iff hn ha ho (P.gauge h)

end Common
end Exhaustion
end Rest

end NullPenrose.Uniformization.FG
end
