module

public import NullPenrose.Uniformization.FGAdSLimit


/-!
# AdS inequality in arbitrary observing frames

The Gaussian affine coordinates need no rest-frame information to
determine the sharp lower bound and all charge limits. The radial
classification is stated in the limiting rest frame.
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


open SmoothSky
variable {A : Data} {B : A.Atlas} {z : ℝ}
  {S : Source} {O : Observer} {G : A.GeneratorFlow 5} {K : Source.Cut}


/-- The Gaussian labels only choose an angular coordinate system. The
comparison is independent of the energy and dipole of that system. -/
theorem comparison (hn : A.IsNull) (hS : S.Hypotheses A.nu)
    {f : ℝ → Sample B S O G} (hf : Exhausts f) :
    0 < (S.sheet A.nu).horizon ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    (∀ τ, LastCut.atCoefficient A.L (LastCut.aspect A) (fun z => (f z).observable hS τ)) ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu (S.sheet A.nu).horizon^2) ≤ A.boundaryEnergy := by
  have hc : ∀ᶠ z in 𝓝[>] (0:ℝ), LastCut.StripMatch B z (S.sheet A.nu).horizon
      ((f z).metric hS) ((f z).torsion hS) ((f z).energy hS) ((f z).trapped hS) := by
    filter_upwards [hf] with z hz
    have hh := ((f z).consistent hS).strip
    rw [hz] at hh
    exact hh
  have ha := ((f 0).consistent hS).horizon
  obtain ⟨hi,hv,ht,hp,hl⟩ := LastCut.StripMatch.boundary hn ha hc
  refine ⟨ha,hi,hv,fun τ => ?_,ht,hp⟩
  simp_rw [Sample.observable_eq]
  exact hl τ

namespace AffineChart

variable {P : ℝ → Cyl → Event} {q : Base → Endo} {c : V3 → ℝ}
    {F k : Base → V3} {T : ℝ → V3 → ℝ}

/-- In particular one may attach the Gaussian chart by the identity on
the boundary sphere. Neither the initial speed nor any rest condition is
required for the comparison and the quantitative charge limits. -/
theorem comparison
    (hm : Conditions S.M A.nu) (hq : Metric S q)
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let D := LastCut.chargeD A.L (LastCut.aspect A)
    let E := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖D‖ < E ∧ Real.sqrt (‖D‖^2 + mν A.nu a^2) ≤ E ∧ Limit A S.M P := by
  have hS : S.Hypotheses A.nu := hypotheses S.smooth hm
  have hn := hj.isNull
  obtain ⟨G⟩ := Data.generatorFlow hn 5
  obtain ⟨B,_,hB⟩ := SmoothSky.charts hn
  obtain ⟨f,hf,hp⟩ := hj.samples hF hw G hB
  obtain ⟨ha,hi,hv,hl,ht,hh⟩ := GaussianEnd.comparison hn hS hf
  dsimp only
  rw [LastCut.energy,LastCut.dipole,hq.area.2]
  exact ⟨hq.area.1,ha,hi,hv,ht,hh,full_limit hn hS hf hp hl⟩

/-- The rest-axis and speed conditions enter only the intrinsic equality
criterion. The bound, regularity and limits hold in every boosted sky. -/
theorem comparison_with_rigidity
    (hm : Conditions S.M A.nu) (hq : Metric S q)
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let D := LastCut.chargeD A.L (LastCut.aspect A)
    let E := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖D‖ < E ∧ Real.sqrt (‖D‖^2 + mν A.nu a^2) ≤ E ∧
    (∀ c : V3 → ℝ, ContDiff ℝ 1 c → Speed q c →
      inner ℝ (WithLp.toLp 2 O.v : Fit.E3) D = -‖D‖ →
      Real.sinh O.t = ‖D‖ / mν A.nu a →
      (E = Real.sqrt (‖D‖^2 + mν A.nu a^2) ↔ Radial S.M A.nu a c)) ∧ Limit A S.M P := by
  obtain ⟨hi,ha,h₁,h₂,ht,hb,hl⟩ := comparison hm hq hF hw hj
  refine ⟨hi,ha,h₁,h₂,ht,hb,fun c hc he hd hr => ?_,hl⟩
  exact (boundary hm hq hc he hd hr hF hw hj).2.2.2.2.2.2.1

end AffineChart
end GaussianEnd

end NullPenrose.Uniformization.FG
end
