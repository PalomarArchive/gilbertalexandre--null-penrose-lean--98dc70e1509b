module

public import NullPenrose.ShearedComplete.BandData

/-!
# Zero residual stress and the Maxwell constraints for the exact cap family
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


namespace Lens

variable (A : Lens)

def fieldData : RN.Maxwell.Field where
  p := A.P
  b := 0
  t := 0
  hp := A.cont_P
  hb := continuous_const
  ht := contDiff_const
  tangent := by simp

lemma zero_flux : A.S.rawJ A.fieldData.t = 0 := by
  funext z
  simp [ScreenMetric.rawJ,fieldData]

lemma closed_fields : A.S.ClosedFields A.fieldData := by
  intro w s hs
  have hz : ScreenMetric.fieldFlux A.fieldData = 0 := by
    funext z
    simp [ScreenMetric.fieldFlux,fieldData]
  rw [A.zero_flux,hz]
  have hd : jdiv 0 s w.1 w.2 = 0 := by simp [jdiv]
  rw [hd]
  constructor
  · refine (hasDerivAt_const s (A.G (RN.sky w))).congr_of_eventuallyEq ?_
    filter_upwards [le_mem_nhds hs.1] with t ht using A.electric w ht
  simpa [fieldData] using (hasDerivAt_const s (0:ℝ))

lemma remaining (w : RN.Angle) {s : ℝ} (hs : 0 ≤ s) :
    A.S.remaining A.W (fun z => A.P z^2) A.fieldData w s := by
  dsimp only [ScreenMetric.remaining]
  rw [A.current w hs,A.focus w hs]
  simp [ScreenMetric.starTrace,fieldData,project]

def band : Band A.ν where
  S := A.S
  W := A.W
  e z := A.P z^2
  p := A.pressure
  D := A.fieldData
  connection := A.smooth_W
  energy := A.cont_P.pow 2
  pressure := A.smooth_pressure.continuous
  initial _ _ := (A.initial _).ge
  cross := A.cross
  maxwell := A.closed_fields
  matter w _ hs := A.remaining w hs.1


def Samples (Q E : ℝ) (N : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ N →
    smean (fun x => A.G x * MvPolynomial.eval x f) =
      Q * smean (fun x => MvPolynomial.eval x f) ∧
    (∫ w, chDensity A.ν A.R A.u A.G w.1 w.2 * ChargedResolution.test f w ∂skyProb) =
      E * smean (fun x => MvPolynomial.eval x f)

lemma band_readout {Q E : ℝ} {N : ℕ} (h : A.Samples Q E N) :
    A.band.Readout Q E A.R N where
  round _ _ := rfl
  connection x _ := congrFun A.zero_connection x
  shear w := A.shear w
  moments f hf := by
    have hm := (A.readings h).moments f hf
    change _ ∧ (∫ w, A.S.rawPg A.W A.pressure w.1 w.2 * ChargedResolution.test f w ∂skyProb) = _
    simp_rw [A.pressure_end]
    exact hm

end Lens

end Resolution


end

end NullPenrose.ShearedFit
