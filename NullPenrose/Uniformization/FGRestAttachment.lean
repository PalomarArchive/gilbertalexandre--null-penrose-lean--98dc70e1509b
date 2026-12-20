module

public import NullPenrose.Uniformization.FGMaxwellBoost
public import NullPenrose.Uniformization.GlobalElliptic

/-!
# Relabelling an attached affine sheet

Pull the metric and torsion back by the angular differential and carry
the pressure and matter as scalars. This action respects all components
of a finite restriction. Composing the inverse of a requested boundary
boost with the supplied boost therefore gives an attachment to the new
observer without changing any cut or the affine parameter.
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

namespace Rest
open NullPenrose.GeneralCoframeReduction (ofPM)
open Polar

namespace Sheet

variable (P : Sheet) (H : Diffeo)

def pullMetric (x : Sph) (s : ℝ) : Endo :=
  let M := H.frame (pt x)
  (Global.transpose M).comp ((P.q (H.φ x) s).comp M)

lemma pullMetric_eq {x : Sph} (s : ℝ) {u v : V3}
    (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
    P.pullMetric H x s u ⬝ᵥ v =
      P.q (H.φ x) s (fderiv ℝ H.F (pt x) u) ⬝ᵥ fderiv ℝ H.F (pt x) v := by
  simp only [pullMetric,ContinuousLinearMap.comp_apply,Global.transpose_dot,
    H.frame_tangent ((dotProduct_comm _ _).trans hu),
    H.frame_tangent ((dotProduct_comm _ _).trans hv)]

lemma frame_cont : Continuous fun x : Sph => H.frame (pt x) :=
  continuous_iff_continuousAt.mpr fun x =>
    (H.frame_regular x).continuousAt.comp continuous_pt.continuousAt

lemma pullMetric_cont : Continuous (P.pullMetric H).uncurry := by
  have h := (frame_cont H).comp (continuous_fst (Y := ℝ))
  have hq := P.regular.comp ((H.φ.continuous.comp continuous_fst).prodMk continuous_snd)
  exact (Global.transpose.continuous.comp h).clm_comp (hq.clm_comp h)


lemma pullMetric_det (x : Sph) (s : ℝ) :
    Geometry.gramDet x (P.pullMetric H x s) =
      H.jacobian (pt x)^2 * Geometry.gramDet (H.φ x) (P.q (H.φ x) s) := by
  obtain ⟨w,hw⟩ := represents x
  have hx : skyPt w = x := sph_ext hw
  subst x
  rw [← Geometry.pulled_det,Geometry.gramDet,pt_skyPt,det_block (axes_frame w)]
  congr 1
  ext i j
  exact P.pullMetric_eq H s (Screen.tangent (axes_frame w) j) (Screen.tangent (axes_frame w) i)

lemma pullMetric_radius (h : H.Oriented) (x : Sph) (s : ℝ) :
    Geometry.radius x (P.pullMetric H x s) =
      h.measure (pt x) * P.radius (H.φ x) s := by
  rw [Geometry.radius,P.pullMetric_det,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (h x).le,Real.sqrt_mul (h x).le,← h.measure_eq]
  rfl

/-- The same affine sheet in a new limiting sky. The angular map
runs from the new labels to the original labels. Time is unchanged. -/
def pull (h : H.Oriented) : Sheet where
  q := P.pullMetric H
  regular := P.pullMetric_cont H
  initial x := by
    simp_rw [P.pullMetric_radius H h]
    exact (P.initial _).const_mul _
  w x := Global.transpose (H.frame (pt x)) (P.w (H.φ x))
  p x := P.p (H.φ x)
  e x := P.e (H.φ x)
  w_cont := (Global.transpose.continuous.comp (frame_cont H)).clm_apply (P.w_cont.comp H.φ.continuous)
  p_cont := P.p_cont.comp H.φ.continuous
  e_cont := P.e_cont.comp ((H.φ.continuous.comp continuous_fst).prodMk continuous_snd)
  tangent x := by rw [Global.transpose_dot,H.frame_normal,P.tangent]

lemma pull_speed (h : H.Oriented) (x : Sph) :
    (P.pull H h).speed x = h.measure (pt x) * P.speed (H.φ x) := by
  change deriv (fun s => Geometry.radius x (P.pullMetric H x s)) 0 = _
  simp_rw [P.pullMetric_radius H h]
  rw [deriv_const_mul_field]
  rfl


namespace Restriction

variable {P : Sheet} {S : Physical} {F G H : Diffeo} (R : P.Restriction S F)
    (he : ∀ x, H.φ (G.φ x) = F.φ x)

include he in
lemma pull_derivative {x : Sph} {u : V3} (hu : u ⬝ᵥ pt x = 0) :
    H.frame (pt (G.φ x)) (fderiv ℝ G.F (pt x) u) = fderiv ℝ F.F (pt x) u := by
  have ht := (dotProduct_comm _ _).trans hu
  rw [← G.frame_tangent ht,← F.frame_tangent ht,← ContinuousLinearMap.comp_apply,
    ← H.frame_comp,Diffeo.frame_congr (f := H.comp G) (g := F) he]

include he in
lemma pull_axes (w : ℝ × ℝ) (i : Fin 2) :
    H.frame (pt (G.φ (skyPt w))) (Geometry.pulledAxes G w i) = Geometry.pulledAxes F w i :=
  pull_derivative (x := skyPt w) he (Screen.tangent (axes_frame w) i)

/-- Every finite strip is still the actual tensorial restriction of the
relabelled sheet. In particular the affine scale and all transverse
stress contractions are unchanged. -/
def pullback (h : H.Oriented) : (P.pull H h).Restriction S G where
  scale := R.scale
  smooth := R.smooth
  positive := R.positive
  metric w s hs := by
    dsimp only
    rw [R.metric w s hs]
    ext i j
    simp only [pull,block,of_apply,pullMetric,ContinuousLinearMap.comp_apply,
      Global.transpose_dot,pull_axes he,he]
  pressure x := by rw [R.pressure]; simp only [pull,he]
  torsion x b hb := by
    rw [R.torsion x b hb]
    simp only [pull,Global.transpose_dot,pull_derivative he hb,he]
  matter x s hs := by rw [R.matter x s hs]; simp only [pull,he]

end Restriction
end Sheet

/-- Change from one observer’s boundary labels to another’s. -/
def skyChange (O V : Observer) : Diffeo := (celestial O).comp (celestial V).symm

lemma skyChange_oriented (O V : Observer) : (skyChange O V).Oriented :=
  (celestial_oriented O).comp (celestial_oriented V).symm

def reframe (P : Sheet) (O V : Observer) : Sheet :=
  P.pull (skyChange O V) (skyChange_oriented O V)

namespace Exhaustion

variable {A : Data} {B : A.Atlas} {a : ℝ} {D : Exhaustion B a}
  {O : Observer} {G : A.GeneratorFlow 1} {P : Sheet}
  (H : D.OnSheet O G P) (V : Observer)

lemma rawLabels_change (O V : Observer) (G : A.GeneratorFlow 1)
    (D : Exhaustion B a) (n : ℕ) (x : Sph) :
    (skyChange O V).φ ((D.rawLabels V G n).φ x) = (D.rawLabels O G n).φ x := by
  change (celestial O).φ ((celestial V).φ.symm ((celestial V).φ _)) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- Transport the whole attachment to an arbitrary requested observer.
The finite cuts are identical, their sky labels are composed with the
same Lorentz transformation that relates the limiting skies. -/
def OnSheet.reframe : D.OnSheet V G (Rest.reframe P O V) := fun n =>
  (H n).pullback (rawLabels_change O V G D n) (skyChange_oriented O V)

include H in
theorem OnSheet.reframe_area : (Rest.reframe P O V).horizon = a :=
  ((H.reframe V 0).horizon_eq (D.rawLabels_oriented V G 0)).symm.trans (D.area 0)

end Exhaustion
end Rest

end NullPenrose.Uniformization.FG
end
