module

public import NullPenrose.ShearedComplete.FitEquation
public import NullPenrose.ShearedComplete.D3Matching

/-!
# Regular representatives of matched spherical fields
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


namespace RN


namespace AngularRegularity

open NullPenrose.Potential.Schauder NullPenrose.SphereGreenOperator


variable {S : Complete} {Z : Test uncharged} {ζ : ℂ} {F G : Arg → ℝ}

def Improved (S : Complete) (Z : Test uncharged) (ζ : ℂ) (Y : Test uncharged) : Prop :=
  Y.a = Z.a ∧ (∀ x ∈ S2, Y.b x = Z.b x) ∧ S.Matched Y ζ

lemma improve (hf : S.Matched Z ζ) {B : V3 → V3} (hb : ContDiff ℝ 2 B)
    (he : ∀ x ∈ S2, Z.b x = B x) :
    Improved S Z ζ (replace Z B hb he) :=
  ⟨rfl,fun x hx => (he x hx).symm,same_fit hf he rfl⟩

lemma holder (hf : S.Matched Z ζ)
    (e : Equations Z ζ S.u F G) (r : Coefficients Z 2 S.u F G) :
    ∃ Y, Improved S Z ζ Y ∧ HolderField Y.b := by
  obtain ⟨f,g⟩ := e.formulas r
  obtain ⟨hb,he⟩ := (angular_source Z).holder f g
  exact ⟨_,improve hf hb.1 he,hb⟩

lemma smooth (hf : S.Matched Z ζ)
    (e : Equations Z ζ S.u F G) (r : ∀ n, Coefficients Z n S.u F G) :
    ∃ Y, Improved S Z ζ Y ∧ ContDiff ℝ (⊤ : ℕ∞) Y.b := by
  obtain ⟨hb,he⟩ := (angular_source Z).smooth
    (fun n => (e.formulas (r n)).1) (fun n => (e.formulas (r n)).2)
  exact ⟨_,improve hf (hb.of_le (by norm_num)) he,hb⟩


lemma coefficients_kernel {u : V3 → ℝ} {l m : ℝ} (hu : ContDiff ℝ 2 u)
    (P Q : Kernel uncharged l m) {F G : ℝ → Arg → ℝ} (hP : P.Q = F) (hQ : Q.Q = G) :
    Coefficients Z 2 u (F Z.a) (G Z.a) := by
  subst F G
  rw [Coefficients,show ((2:ℕ) : WithTop ℕ∞) = 2 by norm_num]
  intro x hx
  exact ⟨hu.contDiffAt,P.smooth _ _ (Z.sub_at hx),Q.smooth _ _ (Z.sub_at hx)⟩

end AngularRegularity


namespace Layered

open AngularRegularity

variable (S : Layered) {Z : Test uncharged} {ζ : ℂ}

lemma equations (hf : S.toComplete.Matched Z ζ) :
    Equations Z ζ S.u (Probe.trace.total S.atlas Z.a) (Probe.twist.total S.atlas Z.a) := by
  have he (ω : Angle) := S.beam_moment Z ω
  refine ⟨fun ω => ?_,fun ω => ?_⟩
  · exact (he ω).1.symm.trans (congrArg Complex.re (hf.plus ω))
  exact (he ω).2.symm.trans (congrArg Complex.im (hf.plus ω))

lemma improve_holder (hf : S.toComplete.Matched Z ζ) :
    ∃ Y, Improved S.toComplete Z ζ Y ∧ HolderField Y.b := by
  obtain ⟨m,_,F,G,hF,hG⟩ := Probe.both_admit S.atlas one_pos
  exact AngularRegularity.holder hf (S.equations hf)
    (coefficients_kernel S.delay F G hF hG)

theorem fit_holder : ∃ (Z : Test uncharged) (ζ : ℂ), S.toComplete.Matched Z ζ ∧
    HolderField Z.b := by
  obtain ⟨_,ζ,hf⟩ := S.fit
  obtain ⟨Y,hy,hh⟩ := S.improve_holder hf
  exact ⟨Y,ζ,hy.2.2,hh⟩

end Layered

end RN


end

end NullPenrose.ShearedFit
