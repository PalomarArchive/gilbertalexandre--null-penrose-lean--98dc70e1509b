module

public import NullPenrose.Uniformization.BondiCoframeFocus
public import NullPenrose.Uniformization.BondiRestCut

/-!
# Complete optical generators from luminosity fields

The rest-frame coframe and its two matter covectors are computed on
the actual angular metric. No fitting fields or asymptotic velocities
are supplied. The contraction of the Ricci tensor enters through the
luminosity radial constraint.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN
open Luminosity Ambient NullPenrose.Potential.Schauder

lemma kappa_eq {X : Luminosity.Fields} {p : Ex} {a r : ℝ} (h : X.Solves p a)
    (x : Sph) (hr : a < r) :
    X.kappa r (pt x) = r / 2 * (quadratic
      (optical (Smooth.deviation X (r,pt x)) (rate (Smooth.deviation X) (r,pt x))) +
        2 * X.j.atPoint r x) := by
  let s := Sobolev.scale p
  rw [Smooth.deviation_eq X p,rate,Smooth.deviation_derivative X p]
  change X.kappa r (pt x) = r / 2 * (quadratic
    (optical (mat (X.g.sky p r - round) x) (mat (X.g.dot.sky p r) x)) + 2 * X.j.atPoint r x)
  rw [optical_mat (h.deriv_covariant hr), quadratic, trace3_comp, Luminosity.Fields.kappa,
    traceSq_eq (X.g.sky_extends p r) (X.g.dot.sky_extends p r).at_one (h.deriv_covariant hr)]
  rfl

theorem rays_of_fields {X : Luminosity.Fields} {p : Ex} {a : ℝ} (C : Cut) (O : Observer)
    (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
    (ha : ∀ x : Sph, a < C.radius (pt x)) :
    Rays O (SkyFamily.affine C O Y h d) (Y.expansion h) (Radiation.fromFields X) where
  chart := C.chart O (S := Y.expansion h) d.toOrders.kappa
  order := by
    have hm : ScaledOrder 1 5 (fun z => fun i j => SkyFamily.perturb X i j z) :=
      ScaledOrder.pi fun i => ScaledOrder.pi fun j => d.metric i j
    exact hm.linear Smooth.matrix
  calibrated := C.calibrated O (S := Y.expansion h) d.toOrders.kappa
  metric := by
    intro t ht x
    have hm : a < (SkyFamily.affine C O Y h d).tilted O t (pt x) :=
      (C.covers O (S := Y.expansion h) d.toOrders.kappa ha).above ht x
    filter_upwards [lt_mem_nhds hm] with r hr
    exact SkyFamily.geometry Y h x hr
  endMetric := by
    intro x
    filter_upwards [eventually_gt_atTop a] with r hr
    exact SkyFamily.geometry Y h x hr
  matter _ hs := SkyFamily.dominant Y h (C.covers O d.toOrders.kappa ha) hs
  radial _ hs x := kappa_eq h x
    ((C.covers O (S := Y.expansion h) d.toOrders.kappa ha).above hs.le x)

def pushOne (O : Observer) (v : ℝ → V3 → V3) (z : Base3) :=
  let x := O.x z.2
  O.f x • O.U x (v z.1 x)

lemma pushOne_project (O : Observer) (v : ℝ → V3 → V3) (ω : RN.Angle) (s : ℝ) :
    Momentum.project (axes ω) (pushOne O v (s,RN.sky ω)) =
      factor O (sourceAt O ω) • Momentum.project (frameAt O ω) (v s (pt (sourceAt O ω))) := by
  ext i
  change (factor O (sourceAt O ω) • O.U (pt (sourceAt O ω)) (v s (pt (sourceAt O ω)))) ⬝ᵥ
    axes ω i = _
  rw [smul_dotProduct,axes_sent O ω i,O.orthogonal (pt_dot_self _)]
  rfl

namespace Rays

variable {O : Observer} {D : Gauge} {S : Expansion} {T : Radiation} (h : Rays O D S T)

def smoothData : D3Smooth where
  u := delay O D
  delay := delay_smooth O D
  X := h.ray
  radius _ := rfl
  W := pushOne O (D.connection O S)
  Jm := pushOne O (D.mixedFlux O T)
  e z := D.incoming O S T z.1 (O.x z.2)
  p y := Bundle.pressure O S D.rays 0 (O.x y)
  columns := (residualData O h.chart h.order).col (delay O D)
  B := residualData O h.chart h.order
  realize ω _ hs := h.ray_represents ω hs
  jet _ _ _ := rfl

lemma pressure_cont (hr : RegularFields S T) : Continuous h.smoothData.p := by
  have hh : ContDiff ℝ 0 (Bundle.pressure O S D.rays 0) := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (D.pressure_section O le_rfl x hr).slice le_rfl
  exact hh.continuous.comp O.x_C2.continuous

lemma projected_connection (ω : RN.Angle) (s : ℝ) :
    h.smoothData.w ω s = factor O (sourceAt O ω) •
      Momentum.project (frameAt O ω) (D.connection O S s (pt (sourceAt O ω))) :=
  pushOne_project _ _ _ _

lemma projected_mixed (ω : RN.Angle) (s : ℝ) :
    h.smoothData.mixed ω s = factor O (sourceAt O ω) •
      Momentum.project (frameAt O ω) (D.mixedFlux O T s (pt (sourceAt O ω))) :=
  pushOne_project _ _ _ _

lemma initial_pressure (ω : RN.Angle) : h.smoothData.p (RN.sky ω) = D.pressure O S 0 (skyPt ω) :=
  rfl

lemma connection_decay (ω : RN.Angle) : Tendsto (h.smoothData.w ω) atTop (𝓝 0) := by
  obtain ⟨w,hw⟩ := D.connection_vector_limit O S (sourceAt O ω)
  have hh : Tendsto (fun t => D.connection O S t (pt (sourceAt O ω))) atTop (𝓝 0) :=
    unscale hw
  rw [show h.smoothData.w ω = fun s => factor O (sourceAt O ω) •
    Momentum.project (frameAt O ω) (D.connection O S s (pt (sourceAt O ω))) from
      funext (h.projected_connection ω)]
  rw [tendsto_pi_nhds]
  intro i
  simpa [Momentum.project] using (tendsto_dot hh
    (tendsto_const_nhds (x := frameAt O ω i))).const_mul (factor O (sourceAt O ω))

lemma connection_continuous (hr : RegularFields S T) (ω : RN.Angle) :
    ContinuousOn (h.smoothData.w ω) (Ici 0) := by
  intro s hs
  let x := pt (sourceAt O ω)
  obtain ⟨F,hF,he⟩ := D.connection_section O hs x hr
  have ht : ContinuousAt (fun t => F (t,x)) s :=
    hF.continuousAt.comp (f := fun t => (t,x)) (continuous_id.prodMk continuous_const).continuousAt
  have hc : ContinuousAt (fun t => factor O (sourceAt O ω) •
      Momentum.project (frameAt O ω) (F (t,x))) s := by
    rw [continuousAt_pi]
    intro i
    exact (tendsto_dot ht tendsto_const_nhds).const_mul _
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hu : Tendsto (fun t => (t,x)) (𝓝[Ici 0] s) (𝓝 (s,x)) :=
      (continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt
    filter_upwards [hu.eventually he,self_mem_nhdsWithin] with t hh ht'
    rw [h.projected_connection]
    exact congrArg (fun v => factor O (sourceAt O ω) • Momentum.project (frameAt O ω) v) (hh ht')
  · rw [h.projected_connection]
    exact congrArg (fun v => factor O (sourceAt O ω) • Momentum.project (frameAt O ω) v)
      (he.self_of_nhds hs)

end Rays

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
