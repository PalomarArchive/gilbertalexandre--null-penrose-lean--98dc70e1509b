module

public import NullPenrose.Uniformization.FGMaxwellConditions

/-!
# Charged last-cut readings in affine coordinates

The aligned cuts, both null normals and the conformal factors are all constructed
from the metric. The observed density includes both Maxwell components evaluated
on the actual normal pair. It converges uniformly with first-order error for
every connection coefficient. Both charges use the same normalized sky measure.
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
variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer}
    {W U : TwoForm} {P : ℝ → Cyl → Event} {q : Base → Endo} {c : V3 → ℝ}

def chargedReading (M : Raw) (W U : TwoForm) (ν : ℝ) (C N : V3 → Event)
    (R : V3 → ℝ) (Z : V3 → V3) (b : V3 → ℝ) (τ : ℝ) (w : AffineChart.Sky) :=
  let x := nVec w.1 w.2
  let e := b x • ell
  reading M ν C N R Z τ w +
    R x ^ 3 * (W.F (C x) e (N x)^2 + U.F (C x) e (N x)^2)

def ChargedLimit (A : Data) (M : Raw) (W U : TwoForm) (P : ℝ → Cyl → Event) : Prop :=
  ∃ (F Z : ℝ → V3 → V3) (C N : ℝ → V3 → Event) (R b : ℝ → V3 → ℝ) (K : ℝ),
    (∀ᶠ z in 𝓝[>] (0:ℝ), Measurement A M z (P z) (F z) (Z z) (C z) (N z) (R z) (b z) K) ∧
    (∀ᶠ z in 𝓝[>] (0:ℝ), ∀ w, AffineChart.contraction M (C z) (fun x => b z x • ell) w = 2*R z (nVec w.1 w.2)) ∧
    ∀ τ : ℝ, let f := fun z => chargedReading M W U A.nu (C z) (N z) (R z) (Z z) (b z) τ
    (∀ᶠ z in 𝓝[>] (0:ℝ), Integrable (f z) skyProb ∧
      Integrable (fun w => f z w • LastCut.dir w) skyProb) ∧
    (∃ B ≥ 0, ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ w,
      |f z w - 3*A.L/2*LastCut.aspect A w| ≤ B*z) ∧
    Tendsto (fun z => (∫ w, f z w ∂skyProb)/2) (𝓝[>] 0)
      (𝓝 (LastCut.chargeE A.L (LastCut.aspect A))) ∧
    Tendsto (fun z => (1/2:ℝ) • ∫ w, f z w • LastCut.dir w ∂skyProb) (𝓝[>] 0)
      (𝓝 (LastCut.chargeD A.L (LastCut.aspect A)))

variable {G : A.GeneratorFlow 5}

lemma charged_limit (hn : A.IsNull) (hS : S.Hypotheses A.nu)
    (D : Compactification A W P) (E : Compactification A U P)
    {f : ℝ → Sample B S O G} (hf : Exhausts f)
    (hp : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z) :
    ChargedLimit A S.M W U P := by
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
    have he (z : ℝ) : chargedReading S.M W U A.nu (Y z).cut (Y z).normal (Y z).R
        (Y z).Z (Y z).lapse τ = observable W U (f z) hS τ := by
      funext w
      exact congrArg (fun r => r + added W U (f z) hS (nVec w.1 w.2))
        (Meridian.measured (Y z) A.nu τ w)
    dsimp only
    simp_rw [he]
    obtain ⟨C,_,hc⟩ := estimate D E hS hf hp
    obtain ⟨M,_,hm⟩ := GaussianEnd.estimate hn hS hf
    obtain ⟨hi,hl⟩ := charge_limit hn D E hS hf hp τ
    refine ⟨hi,⟨|LastCut.bound A.L M τ + C|,abs_nonneg _,?_⟩,hl⟩
    filter_upwards [hc,hm,self_mem_nhdsWithin] with z hz hh ht
    intro w
    have hb := hz.2 (skyPt w)
    rw [pt_skyPt] at hb
    rw [observable,add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add (hh τ w) hb).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (le_of_lt ht)

theorem observed_boundary {F k : Base → V3} {T : ℝ → V3 → ℝ}
    (m : Matter S W U A.nu) (D : Compactification A W P) (E : Compactification A U P)
    (hq : Metric S q) (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let Q := measuredCharge q W
    let d := LastCut.chargeD A.L (LastCut.aspect A)
    let e := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖d‖ < e ∧ Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ≤ e ∧
    (∃ c : V3 → ℝ, ContDiff ℝ 5 c ∧ Speed q c ∧
      (inner ℝ (WithLp.toLp 2 O.v : Fit.E3) d = -‖d‖ →
      Real.sinh O.t = ‖d‖ / mCharged A.nu Q a →
      (e = Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ↔
        ChargedPenrose.ae A.nu Q ≤ a ∧ HorizontalRN S.M A.nu a Q c))) ∧
    ChargedLimit A S.M W U P := by
  have hn := hj.isNull
  obtain ⟨G⟩ := Data.generatorFlow hn 5
  obtain ⟨B,_,hB⟩ := SmoothSky.charts hn
  obtain ⟨f,hf,hp⟩ := hj.samples hF hw G hB
  obtain ⟨hi,ha,h₁,h₂,ht,hb,⟨c,hc,he,hr⟩,_⟩ := charged_boundary m D E hq hF hw hj
  rw [measuredCharge_eq hq]
  exact ⟨hi,ha,h₁,h₂,ht,hb,⟨c,hc,he,fun hd hh =>
    (hr hd hh).trans (and_congr_right' horizontal_iff)⟩,charged_limit hn m.full D E hf hp⟩

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
