module

public import NullPenrose.Uniformization.FGAdSObservations


/-!
# AdS at the conformal wall from metric coefficients

Combines the local coordinate transition, null transport, Gaussian
Einstein contraction, measured terminal graph and affine rigidity.
Neither decay rates of the observations nor curvature expansions are
inputs of this formulation.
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


namespace AffineChart


def Limit (A : Data) (M : Raw) (P : ℝ → Cyl → Event) : Prop :=
  ∃ (F Z : ℝ → V3 → V3) (C N : ℝ → V3 → Event) (R b : ℝ → V3 → ℝ) (K : ℝ),
    (∀ᶠ z in 𝓝[>] (0:ℝ), Measurement A M z (P z) (F z) (Z z) (C z) (N z) (R z) (b z) K) ∧
    (∀ᶠ z in 𝓝[>] (0:ℝ), ∀ w, contraction M (C z) (fun x => b z x • ell) w = 2*R z (nVec w.1 w.2)) ∧
    ∀ τ : ℝ, let f := fun z => reading M A.nu (C z) (N z) (R z) (Z z) τ
    (∀ᶠ z in 𝓝[>] (0:ℝ), Integrable (f z) skyProb ∧
      Integrable (fun w => f z w • LastCut.dir w) skyProb) ∧
    (∃ B ≥ 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ w,
      |f z w - 3*A.L/2*LastCut.aspect A w| ≤ B*z) ∧
    Tendsto (fun z => (∫ w, f z w ∂skyProb)/2) (𝓝[>] 0)
      (𝓝 (LastCut.chargeE A.L (LastCut.aspect A))) ∧
    Tendsto (fun z => (1/2:ℝ) • ∫ w, f z w • LastCut.dir w ∂skyProb) (𝓝[>] 0)
      (𝓝 (LastCut.chargeD A.L (LastCut.aspect A)))

variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer} {G : A.GeneratorFlow 5}
    {P : ℝ → Cyl → Event}

lemma full_limit (hn : A.IsNull) (hS : S.Hypotheses A.nu) {f : ℝ → Sample B S O G}
    (hf : Exhausts f) (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z)
    (hl : ∀ τ, LastCut.atCoefficient A.L (LastCut.aspect A) (fun z => (f z).observable hS τ)) :
    Limit A S.M P := by
  obtain ⟨K,_,hk⟩ := B.aligned
  let Y := fun z => (f z).sky hS
  refine ⟨fun z => (f z).chart.G,fun z => (Y z).Z,fun z => (Y z).cut,
    fun z => (Y z).normal,fun z => (Y z).R,fun z => (Y z).lapse,K,?_,
    Eventually.of_forall (fun z w => Meridian.outgoing (Y z) w),?_⟩
  · filter_upwards [hf,hp,hk,self_mem_nhdsWithin] with z hz h he ht
    have hh : 0 < (f z).atZ := by rw [hz]; exact ht
    have hr : ∀ x, |B.scale (f z).atZ x - (1 - (f z).atZ^2/4)| ≤ K*(f z).atZ^3 := by
      rw [hz]
      exact fun x => (he.1 x).2
    have hd : ∀ x, dist ((B.angle (f z).atZ).symm x) x ≤ K*(f z).atZ^3 := by
      rw [hz]
      exact he.2.1
    have ha := measurement (f z) hS hh hr hd
    dsimp only at ha
    rw [h] at ha
    exact (congrArg (fun t => Measurement A S.M t (P z) (f z).chart.G (Y z).Z
      (Y z).cut (Y z).normal (Y z).R (Y z).lapse K) hz).mp ha
  · intro τ
    have he (z : ℝ) : reading S.M A.nu (Y z).cut (Y z).normal (Y z).R (Y z).Z τ =
        (f z).observable hS τ := funext (Meridian.measured (Y z) A.nu τ)
    dsimp only
    simp_rw [he]
    obtain ⟨M,_,hM⟩ := estimate hn hS hf
    refine ⟨(hl τ).1,⟨|LastCut.bound A.L M τ|,abs_nonneg _,?_⟩,(hl τ).2⟩
    filter_upwards [hM,self_mem_nhdsWithin] with z hz hp
    intro w
    exact (hz τ w).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt hp))

/-- Last-cut theorem stated only in terms of the FG coefficients, the
Gaussian metric, their angular and affine coordinates, and the isometries
joining the two. The tangent null vector is normalized by its radial
coordinate. Every geometric measurement is constructed in the conclusion. -/
theorem boundary {q : Base → Endo} {c : V3 → ℝ} {F k : Base → V3} {T : ℝ → V3 → ℝ}
    (hm : Conditions S.M A.nu) (hq : Metric S q) (hc : ContDiff ℝ 1 c) (he : Speed q c)
    (hd : inner ℝ (WithLp.toLp 2 O.v : Fit.E3) (LastCut.chargeD A.L (LastCut.aspect A)) =
      -‖LastCut.chargeD A.L (LastCut.aspect A)‖)
    (ht : Real.sinh O.t = ‖LastCut.chargeD A.L (LastCut.aspect A)‖ / mν A.nu (areaRadius q))
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let D := LastCut.chargeD A.L (LastCut.aspect A)
    let E := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖D‖ < E ∧ Real.sqrt (‖D‖^2 + mν A.nu a^2) ≤ E ∧
    (E = Real.sqrt (‖D‖^2 + mν A.nu a^2) ↔ Radial S.M A.nu a c) ∧ Limit A S.M P := by
  have hS : S.Hypotheses A.nu := hypotheses S.smooth hm
  have hn := hj.isNull
  obtain ⟨G⟩ := Data.generatorFlow hn 5
  obtain ⟨B,hal,hB⟩ := SmoothSky.charts hn
  obtain ⟨f,hf,hp⟩ := hj.samples hF hw G hB
  rw [LastCut.dipole] at hd ht
  rw [hq.area.2] at ht
  have ho : AtRest A (S.sheet A.nu).horizon O := ⟨hd,ht⟩
  obtain ⟨ha,_,hi,hi',hl,hd',hh,heq⟩ := GaussianEnd.boundary hn hS hal ho hf
  dsimp only
  rw [LastCut.energy,LastCut.dipole,← hq.radial_iff hm hc he,hq.area.2]
  exact ⟨hq.area.1,ha,hi,hi',hd',hh,heq,full_limit hn hS hf hp hl⟩

end AffineChart
end GaussianEnd

end NullPenrose.Uniformization.FG
end
