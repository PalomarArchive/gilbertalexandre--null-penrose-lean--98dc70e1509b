module

public import NullPenrose.Uniformization.BondiAboveMetric

/-!
# Locality of the Einstein current

Agreement of metric coefficients on a neighborhood fixes the two
derivatives entering the moving-frame curvature, including at the
initial graph. This uses no equation for the continued fields.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Sachs.Metric

open GeometricPullback

variable {M N : Metric} {C : Cut} {r : ℝ} {x : Sph}

namespace Coincide

variable (h : M.Coincide N (point r x))
include h

lemma qInv (i j : Idx) : M.qInv r x i j = N.qInv r x i j := h.atPoint.qFull i j

lemma move (A : Dir) (B : Label) : M.move A B r x = N.move A B r x := by
  rw [←ambientMove_eq,←ambientMove_eq,h.ambientMove]

lemma delta (A B : Dir) (L : Label) (f : Event → ℝ) :
    Metric.delta A (fun t y => f (M.move B L t y)) r x =
      Metric.delta A (fun t y => f (N.move B L t y)) r x := by
  cases A with
  | none =>
    have hc : Continuous (fun t => point t x) := continuous_id.prodMk continuous_const
    have he : (fun t => f (M.move B L t x)) =ᶠ[𝓝 r] fun t => f (N.move B L t x) := by
      filter_upwards [(hc.tendsto r).eventually h.nearby] with t ht
      exact congrArg f (ht.move B L)
    exact he.deriv_eq
  | some i =>
    have ht : Tendsto (fun v => point r (CK.pole v)) (𝓝 (pt x)) (𝓝 (point r x)) := by
      have hc : ContinuousAt (fun v => point r (CK.pole v)) (pt x) :=
        continuousAt_const.prodMk
          (continuousAt_const.prodMk (AngularFrame.radial_smooth_at x).continuousAt)
      simpa only [ContinuousAt,pole_pt] using hc
    have he : (fun y => f (M.move B L r y)) ∘ CK.pole =ᶠ[𝓝 (pt x)]
        (fun y => f (N.move B L r y)) ∘ CK.pole := by
      filter_upwards [ht.eventually h.nearby] with v hv
      exact congrArg f (hv.move B L)
    exact congrArg (fun d : V3 →L[ℝ] ℝ => d (basis i)) he.fderiv_eq

lemma nabla (A B : Dir) (L : Label) :
    M.nabla A (M.move B L) r x = N.nabla A (N.move B L) r x := by
  have d := h.delta A B L
  simp only [Metric.nabla,d Prod.fst,d (fun v => v.2.1),
    fun l => d (fun v => v.2.2 l),h.move]

lemma bracket (A B : Dir) (L : Label) :
    M.bracket A B L r x = N.bracket A B L r x := by
  cases A <;> cases B <;> simp only [Metric.bracket,h.move]

lemma R (A B : Dir) (L : Label) :
    M.R A B L r x = N.R A B L r x := by
  rw [Metric.R,Metric.R,h.nabla,h.nabla,h.bracket]

lemma ricciLL : M.ricciLL r x = N.ricciLL r x := by
  simp only [Metric.ricciLL,h.R]

lemma ricciLA : M.ricciLA r x = N.ricciLA r x := by
  funext i
  simp only [Metric.ricciLA,h.R]

lemma einsteinLN : M.einsteinLN r x = N.einsteinLN r x := by
  simp only [Metric.einsteinLN,screenRic,h.R,h.qInv]

lemma current : M.current r x = N.current r x := by
  have hl : M.liftForm r x = N.liftForm r x := by
    funext u i
    simp only [liftForm,h.qInv]
  simp only [Metric.current,h.einsteinLN,h.ricciLL,h.atPoint.n,transverseCurrent,hl,h.ricciLA]

lemma connection : M.connection r x = N.connection r x := by
  funext i
  rw [Metric.connection,Metric.connection,h.K,h.atPoint.n]

lemma pressure : M.pressure r x = N.pressure r x := by
  have hi (i j : Idx) : co M.slice r x i j = co N.slice r x i j := by
    have he (u v : Idx) : M.slice.atRadius r u v (pt x) = N.slice.atRadius r u v (pt x) :=
      h.atPoint.angular u v
    simp only [co,adj,he]
  simp only [Metric.pressure,hi,second,h.K,h.atPoint.n]

end Coincide

namespace Agrees

variable (h : M.Agrees N C)
include h

lemma current (hr : C.radius (pt x) ≤ r) : M.current r x = N.current r x :=
  (h r x hr).current

lemma dominant (hd : M.DominantAbove C) : N.DominantAbove C := by
  constructor
  · intro t y ht
    rw [←h.g ht,←h.current ht]
    exact hd.causal t y ht
  intro t y ht
  rw [←h.g ht,←h.current ht,←h.n ht]
  exact hd.future t y ht

end Agrees

end Luminosity.Sachs.Metric

end NullPenrose.Uniformization.Bondi
end
