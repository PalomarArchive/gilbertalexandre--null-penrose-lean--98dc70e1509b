module

public import NullPenrose.Characteristic.MaxwellThreshold

/-!
# Sharp lower connection coefficient in the charged class

The charged class contains the smooth uncharged spacetime
counterexamples. Their Maxwell field and Hodge dual vanish and the
remaining tensor is the full spacetime stress.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

open EM NullPenrose.ChargedPenrose FiniteInequality

def zeroField : TwoForm where
  F _ := 0
  smooth := contDiff_const
  skew _ _ _ := by simp

lemma zeroField_closed (y : Event) : zeroField.ClosedAt y := by
  intro a b c _ _ _
  simp [TwoForm.exterior,TwoForm.derivative,zeroField]

lemma zeroField_source (G : Geometry) : SourceFree zeroField zeroField G.M G.T := by
  refine ⟨fun _ _ => zeroField_closed _,fun _ _ => zeroField_closed _,?_⟩
  intro z hz
  obtain ⟨u,v,ht⟩ := G.standard hz
  refine ⟨_,ht,fun a b _ _ => ?_⟩
  rw [zeroField.minors a b ht ht]
  simp [zeroField]

lemma zeroField_residual {G : Geometry} {ν : ℝ} (h : G.EnergyCondition ν) :
    zeroField.ResidualEnergy G ν := by
  intro z hz
  obtain ⟨u,v,ht,hp⟩ := h z hz
  refine ⟨_,ht,fun a ha => ?_⟩
  rw [TwoForm.residual,Tetrad.einstein_standard]
  simpa [TwoForm.stress,TwoForm.product,Tetrad.trace,Tetrad.contract,zeroField] using hp a ha

lemma zeroField_charge (M : Raw) : initialCharge M zeroField = 0 := by
  simp [initialCharge,electricFlux,magneticFlux,TwoForm.electric,TwoForm.density,TwoForm.axial,
    zeroField,dotProduct,Fin.sum_univ_three]

lemma zeroField_charged {G : Geometry} (S : Sky G) (τ ν : ℝ) :
    S.chargedAt zeroField zeroField τ ν = S.aspect τ ν := by
  funext θ φ
  simp [Sky.chargedAt,Sky.normalField,zeroField]

theorem Segment.charged_optimal {ν τ : ℝ} (hν : 0 ≤ ν) :
    (∀ (A : Segment) (S : Sky A.geometry) (W U : TwoForm),
      SourceFree W U A.geometry.M A.geometry.T → W.ResidualEnergy A.geometry ν →
      let F := S.chargedAt W U τ ν
      Real.sqrt (‖SkyMomentum.dipole F‖ ^ 2 +
          mCharged ν (initialCharge A.geometry.M W) A.geometry.aC ^ 2) ≤ SkyMomentum.energy F) ↔
      1/3 ≤ τ := by
  constructor
  · intro h
    refine (Segment.optimal hν).mp ?_
    intro A he S
    have hh := h A S zeroField zeroField (zeroField_source _) (zeroField_residual he)
    have ha : 0 < A.geometry.aC := S.area ▸ S.normalized.S.aC_pos
    have hm : mCharged ν 0 A.geometry.aC = mν ν A.geometry.aC := by
      simp [mCharged,phiQ,bStar,ChargedPenrose.ae,max_eq_left ha.le,mν]
    dsimp only at hh
    rwa [zeroField_charge,hm,zeroField_charged] at hh
  · exact fun ht A S _ _ hs hm => (A.charged_threshold S hs hm hν ht).bound

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
