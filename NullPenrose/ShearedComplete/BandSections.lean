module

public import NullPenrose.ShearedComplete.BandBoundary
public import NullPenrose.ShearedComplete.BandNeighborhood

/-!
# # Angular observations in the physical charts

A coordinate choice at each direction is sufficient. Even if the choices
change discontinuously, the measured scalar densities are independent of
that choice and hence integrable against the round sky probability.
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


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open ZonalCaps

namespace Resolution

open RN.Pulse.Development RN.RadialChart
open RN.Pulse.Development.GaugeData.Leg
open NullPenrose.Characteristic.Goursat NullPenrose.Characteristic.Goursat.Chart
open Stereo
open scoped ContDiff

open Reading

abbrev Atlas := Bool → Slice → Einstein.Value

/-- Select one chart and one event for each sky label. -/
structure Coordinates where
  index : RN.Angle → Bool
  event : RN.Angle → Coord

namespace Coordinates

variable (C : Coordinates)

def Along (V : RN.Angle → ℝ) : Prop :=
  ∀ w, pointAt (C.index w) (C.event w) (V w) (RN.sky w) ∧
    (fromChart (C.event w)).2.2 ∈ cover.common (C.index w) (C.index w)

lemma exists_along (V : RN.Angle → ℝ) : ∃ C : Coordinates, C.Along V := by
  have h (w : RN.Angle) : ∃ i p, pointAt i p (V w) (RN.sky w) ∧
      (fromChart p).2.2 ∈ cover.common i i := by
    obtain ⟨i,p,hv,hu,hx,_,hc⟩ :=
      LongLeg.Data.angular_cover (RN.sky w) (nVec_unit _ _) (V w)
    exact ⟨i,p,⟨hv,hu,hx⟩,hc⟩
  choose i p h using h
  exact ⟨⟨i,p⟩,h⟩

variable (U : Atlas) (w : RN.Angle)

/-- Induced tangent bilinear form per unit round area factor. -/
def metric : M2 :=
  let p := C.event w
  let G := Einstein.metric (U (C.index w)) p
  Matrix.of fun k l => (σ (p 2) (p 3))⁻¹ * ((σ (p 2) (p 3))⁻¹ * G l.succ.succ k.succ.succ)

def area := Real.sqrt (C.metric U w).det

def radius := Real.sqrt (∫ w, C.area U w ∂skyProb)

def electric := exterior (Einstein.potential (U (C.index w))) (C.event w) 0 1

def pressure := incoming 1 0 (Einstein.metric (U (C.index w))) (C.event w)

end Coordinates

namespace Band

variable {ν R V l b d : ℝ} {B : Band ν} {U : Atlas} {C : Coordinates}

lemma Terminal.electric {w : RN.Angle}
    (h : B.Terminal R w (C.event w) (Einstein.metric (U (C.index w)))
      (Einstein.potential (U (C.index w)))) :
    C.electric U w = B.D.p (B.S.T (RN.sky w),RN.sky w) := by
  rw [Coordinates.electric,h.field]
  exact neg_neg _

lemma Terminal.pressure {w : RN.Angle}
    (h : B.Terminal R w (C.event w) (Einstein.metric (U (C.index w)))
      (Einstein.potential (U (C.index w))))
    (hm : B.Measured w (B.S.T (RN.sky w)) (C.index w) (C.event w)
      (Einstein.metric (U (C.index w))) (Einstein.potential (U (C.index w)))) :
    C.pressure U w = B.S.rawPg B.W B.p w.1 w.2 := by
  unfold Coordinates.pressure RN.Pulse.Development.GaugeData.Leg.incoming RN.Pulse.Development.GaugeData.Leg.form
  let G := Einstein.metric (U (C.index w)) (C.event w)
  rw [trace_congr (H := fun k m => B.S.rawPg B.W B.p w.1 w.2 / 2 * G k m) h.incoming,
    RN.Pulse.Development.GaugeData.Leg.trace_smul 1 0 G _ (fun k m => G k m),
    hm.frame.trace_metric]
  ring

lemma Measured.density {w : RN.Angle} {s : ℝ}
    (h : B.Measured w s (C.index w) (C.event w) (Einstein.metric (U (C.index w)))
      (Einstein.potential (U (C.index w))))
    (hx : (RN.RadialChart.chart (pole (C.index w)) (C.event w)).2.2 = RN.sky w) :
    C.area U w = √(skyBlock B.S.q w s).det := by
  have he : C.metric U w = block (chartAxes (C.index w) (C.event w)) (B.S.q (s,RN.sky w)) := by
    ext k m
    dsimp only [Coordinates.metric,Momentum.block,Matrix.of_apply,chartAxes]
    rw [map_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      h.metric _ (angular m) _ (angular k)]
  rw [Coordinates.area,he,← det_block (frame_at _ _ hx)]
  exact congrArg Real.sqrt (det_block (axes_frame w) _)


namespace Carrier

variable (H : B.Carrier R V l b d U)

include H

lemma last (w : RN.Angle) : B.Last R w := by
  obtain ⟨i,p,h,_,hm,hf⟩ :=
    H.full_sky w (s := B.S.T (RN.sky w)) ⟨(B.S.hT _ (nVec_unit _ _)).le,le_rfl⟩
  exact ⟨i,p,_,_,h.2.2,hm,(hf rfl).face⟩

lemma initial_coordinates (h : C.Along (fun w => V - B.S.T (RN.sky w))) :
    C.area U = fun w => √(skyBlock B.S.q w 0).det := by
  funext w
  obtain ⟨hx,hc⟩ := h w
  have hh := H.measured w 0 ⟨le_rfl,(B.S.hT _ (nVec_unit _ _)).le⟩ (C.index w) (C.event w)
    (by rwa [add_zero]) hc
  exact hh.density hx.2.2

lemma initial_radius (h : C.Along (fun w => V - B.S.T (RN.sky w))) :
    Integrable (C.area U) skyProb ∧ C.radius U = B.S.aC := by
  rw [Coordinates.radius,H.initial_coordinates h]
  exact ⟨B.S.area_integrable,rfl⟩

lemma terminal_coordinates (h : C.Along (fun _ => V)) :
    C.electric U = (fun w => B.D.p (B.S.T (RN.sky w),RN.sky w)) ∧
    C.pressure U = (fun w => B.S.rawPg B.W B.p w.1 w.2) := by
  have hm (w : RN.Angle) := H.terminal w _ _ (h w).1 (h w).2
  refine ⟨funext fun w => (hm w).electric,funext fun w => (hm w).pressure ?_⟩
  exact H.measured w (B.S.T (RN.sky w)) ⟨(B.S.hT _ (nVec_unit _ _)).le,le_rfl⟩ _ _
    (by rw [add_sub_cancel_right]; exact (h w).1) (h w).2

end Carrier


lemma pressure_continuous :
    Continuous (fun w : RN.Angle => B.S.rawPg B.W B.p w.1 w.2) := by
  have hx : Continuous RN.sky := continuous_nVec
  have hs := (B.S.time.continuous.comp hx).prodMk hx
  have hgrad := (contDiff_tgrad (B.S.time.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3))).continuous.comp hx
  have hR := B.S.size.continuous.comp hx
  have hn (w : RN.Angle) : B.S.R (RN.sky w) ≠ 0 := (B.S.hR _ (nVec_unit _ _)).ne'
  have hL : Continuous (fun w : RN.Angle => lapS B.S.T w.1 w.2) :=
    continuous_lapS (B.S.time.of_le (by norm_num))
  exact (B.pressure.comp hs).add
    (((hL.add (continuous_const.mul (hgrad.dotProduct (B.connection.continuous.comp hs)))).sub
      ((hgrad.dotProduct hgrad).div hR hn)).div (hR.pow 2) (fun w => pow_ne_zero _ (hn w)))

lemma Carrier.readings_integrable (H : B.Carrier R V l b d U) (h : C.Along (fun _ => V))
    (f : MvPolynomial (Fin 3) ℝ) :
    Integrable (ChargedResolution.test f) skyProb ∧
    Integrable (fun w => C.electric U w * ChargedResolution.test f w) skyProb ∧
    Integrable (fun w => C.pressure U w * ChargedResolution.test f w) skyProb := by
  rw [(H.terminal_coordinates h).1,(H.terminal_coordinates h).2]
  have ht := test_cont (le_refl f.totalDegree)
  have hm : Continuous (fun w : RN.Angle => B.D.p (B.S.T (RN.sky w),RN.sky w)) :=
    B.D.hp.comp ((B.S.time.continuous.comp continuous_nVec).prodMk continuous_nVec)
  exact ⟨integrable_skyProb ht.continuousOn,integrable_skyProb (hm.mul ht).continuousOn,
    integrable_skyProb (B.pressure_continuous.mul ht).continuousOn⟩

end Band

end Resolution


end

end NullPenrose.ShearedFit
