module

public import NullPenrose.Uniformization.FGCollarJoined
public import NullPenrose.Uniformization.FGRestReadings

/-!
# The charged AdS theorem in a single chart

The physical measurements and the pullback of each Maxwell field depend
only on the germ of the coordinate map. This permits the intrinsic
isometry formulation of the entire rest-frame statement.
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

variable {A : Data} {S : Source} {O : Observer} {W U : TwoForm}
    {P R : ℝ → Cyl → Event} {q : Base → Endo} {M : Raw}

def Compactification.replace (D : Compactification A W P)
    (he : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph,
      P z =ᶠ[𝓝 (A.atGraph (cut z x))] R z) : Compactification A W R where
  F := D.F
  smooth := D.smooth
  match_cut := by
    filter_upwards [he,D.match_cut] with z hz hm
    intro x
    dsimp only
    intro u v hu hv
    have hh := hm x u v hu hv
    rw [(hz x).self_of_nhds,(hz x).fderiv_eq] at hh
    exact hh

theorem ChargedLimit.replace (h : ChargedLimit A M W U P)
    (he : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph,
      P z (A.atGraph (cut z x)) = R z (A.atGraph (cut z x))) :
    ChargedLimit A M W U R := by
  obtain ⟨F,Z,C,N,r,b,K,hh,hs⟩ := h
  refine ⟨F,Z,C,N,r,b,K,?_,hs⟩
  filter_upwards [he,hh] with z hz hm
  obtain ⟨hF,hj,hC,hr,hN,hZ,hb,hq⟩ := hm
  refine ⟨hF,hj,hC,hr,hN,hZ,hb,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := SmoothSky.of_sphere (hj.1 hx)
  have h₁ : P z (A.atGraph (z,F z x)) = R z (A.atGraph (z,F z x)) := by
    rw [← hy]
    exact hz y
  obtain ⟨h₂,h₃,h₄,h₅⟩ := hq x hx
  exact ⟨h₂,h₃,h₄.trans h₁,h₅⟩

/-- The charged inequality, rest-frame equality criterion, and charge
limits for one local isometry, with no prescribed null vector, labeling
equation, cut depth, or radial orientation. -/
theorem immersed {X : Cyl → Event}
    (m : Matter S W U A.nu) (D : Compactification A W (fun _ => X))
    (E : Compactification A U (fun _ => X)) (hq : Metric S q)
    (h : Immersion A S X) (hw : Immersion.Wall A X O) :
    let Q := measuredCharge q W
    let d := LastCut.chargeD A.L (LastCut.aspect A)
    let e := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖d‖ < e ∧ Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ≤ e ∧
    (∃ (v : V3) (t : ℝ), v ⬝ᵥ v = 1 ∧ inner ℝ (WithLp.toLp 2 v : Fit.E3) d = -‖d‖ ∧
      Real.sinh t = ‖d‖ / mCharged A.nu Q a ∧
      let b := fun x => Real.cosh t * Boost.raw O.v (-O.t) x +
        Real.sinh t * (v ⬝ᵥ Boost.num O.v (-O.t) x)
      ∃ c : V3 → ℝ, ContDiff ℝ 5 c ∧
        (∀ w, c (nVec w.1 w.2) = b (nVec w.1 w.2) *
          deriv (fun s => Real.sqrt (Real.sqrt (level q w s))) 0) ∧
        (e = Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ↔
          ChargedPenrose.ae A.nu Q ≤ a ∧ RestReadings S.M A.nu a Q b c)) ∧
    ChargedLimit A S.M W U (fun _ => X) := by
  obtain ⟨F,T,R,hF,ho,hj,he⟩ := h.joined hw
  have hr : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph, X =ᶠ[𝓝 (A.atGraph (cut z x))] R z :=
    he.mono fun _ hz x => (hz x).symm
  obtain ⟨hi,ha,h₁,h₂,ht,hb,hc,hl⟩ := rest_observed m (D.replace hr) (E.replace hr) hq hF ho hj
  exact ⟨hi,ha,h₁,h₂,ht,hb,hc,hl.replace (he.mono fun _ hz x => (hz x).self_of_nhds)⟩

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
