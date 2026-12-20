module

public import NullPenrose.Uniformization.FGGaussianExpansion

/-!
# Identification of the two null normals

The outgoing vector fixes the boost of the normal frame. Orthogonality
to the graph, nullity and unit pairing determine the second normal
uniquely in the Gaussian tetrad.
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


namespace Junction

variable (P : Junction S O G K z) (C : Coordinates B z) (h : Good B z)
  (hS : S.Hypotheses A.nu)

/-- The source sky chosen by the original metric and the FG junction. -/
def normalizedSky := P.target C h hS (P.expanding C h)

local notation "Y" => P.normalizedSky C h hS

def scale (p : X) := (Y).lapse (C.F p.2) / P.amount p

lemma cut_eq (x : Sph) :
    P.transition.f (A.atGraph (cut z x)) = (Y).cut (pt (B.angle z x)) := P.center C x

lemma scale_eq (x : Sph) :
    P.scale C h hS (cut z x) = (Y).lapse (pt (B.angle z x)) / P.amount (cut z x) := by
  rw [scale,show (cut z x).2 = pt x from rfl,C.map]

lemma scale_pos (x : Sph) : 0 < P.scale C h hS (cut z x) := by
  rw [P.scale_eq]
  exact div_pos ((Y).lapse_pos _) (P.amount_pos x)

lemma scale_diff (x : Sph) : DifferentiableAt ℝ (P.scale C h hS) (cut z x) := by
  have hf : DifferentiableAt ℝ (C.F ∘ Prod.snd) (cut z x) :=
    (LastCut.chart_diff C.toCoordinates x).comp _ (f := Prod.snd) differentiableAt_snd
  unfold scale
  simp only [div_eq_mul_inv]
  exact (((Y).lapse_C5.differentiable (by norm_num) _).comp _ hf).mul
    ((P.amount_diff x (h.1 x)).inv (P.amount_pos x).ne')

def outgoing := P.scale C h hS • A.ell

def incoming := (P.scale C h hS)⁻¹ • A.inward

lemma outgoing_diff (x : Sph) : DifferentiableAt ℝ (P.outgoing C h hS) (cut z x) :=
  (P.scale_diff C h hS x).smul (h.1 x).diff_ell

lemma incoming_diff (x : Sph) : DifferentiableAt ℝ (P.incoming C h hS) (cut z x) :=
  ((P.scale_diff C h hS x).inv (P.scale_pos C h hS x).ne').smul (h.1 x).diff_inward

lemma outgoing_tan (x : Sph) : Tan (pt x) (P.outgoing C h hS (cut z x)) := by
  have ht : (A.ell (cut z x)).2.2 ⬝ᵥ pt x = 0 := (h.1 x).tan_ell
  simp [Tan,outgoing,smul_dotProduct,ht]

lemma incoming_tan (x : Sph) : Tan (pt x) (P.incoming C h hS (cut z x)) := by
  have ht : (A.inward (cut z x)).2.2 ⬝ᵥ pt x = 0 := (h.1 x).tan_inward
  simp [Tan,incoming,smul_dotProduct,ht]

lemma outgoing_eq (p : X) : P.outgoing C h hS p = P.scale C h hS p • A.ell p := rfl
lemma incoming_eq (p : X) : P.incoming C h hS p = (P.scale C h hS p)⁻¹ • A.inward p := rfl

lemma push_outgoing (x : Sph) :
    P.transition.push A (P.outgoing C h hS) (cut z x) = (Y).outgoing (pt (B.angle z x)) := by
  rw [Change.push,P.outgoing_eq,map_smul,P.push_ell x (h.1 x),P.scale_eq,smul_smul,
    div_mul_cancel₀ _ (P.amount_pos x).ne']
  rfl

lemma push_pair (x : Sph) {a b : Cyl} (ha : Tan (pt x) a) (hb : Tan (pt x) b) :
    S.M.g ((Y).cut (pt (B.angle z x))) (P.transition.D (A.atGraph (cut z x)) a)
      (P.transition.D (A.atGraph (cut z x)) b) =
        A.physical (A.atGraph (cut z x)) a b := by
  rw [← P.cut_eq]
  exact ((P.local_metric x).metric (h.1 x).sphere ha hb).symm

lemma incoming_pair (x : Sph) :
    S.M.g ((Y).cut (pt (B.angle z x)))
      (P.transition.push A (P.incoming C h hS) (cut z x))
      ((Y).outgoing (pt (B.angle z x))) = -1 := by
  rw [← P.push_outgoing C h hS,Change.push,Change.push,P.push_pair C h hS x
    (P.incoming_tan C h hS x) (P.outgoing_tan C h hS x),(h.1 x).symmetric,P.outgoing_eq,
    P.incoming_eq,A.physical_scale,A.physical_scale_left,
    (h.1 x).normalization,inv_mul_cancel_left₀ (P.scale_pos C h hS x).ne']

lemma incoming_null (x : Sph) :
    S.M.g ((Y).cut (pt (B.angle z x)))
      (P.transition.push A (P.incoming C h hS) (cut z x))
      (P.transition.push A (P.incoming C h hS) (cut z x)) = 0 := by
  rw [Change.push,P.push_pair C h hS x (P.incoming_tan C h hS x) (P.incoming_tan C h hS x),
    P.incoming_eq,A.physical_scale,A.physical_scale_left,(h.1 x).null_inward,
    mul_zero,mul_zero]

lemma incoming_orthogonal (x : Sph) {u : V3} (hu : u ⬝ᵥ pt (B.angle z x) = 0) :
    S.M.g ((Y).cut (pt (B.angle z x)))
      (P.transition.push A (P.incoming C h hS) (cut z x))
      ((Y).unitVector (pt (B.angle z x)) u) = 0 := by
  obtain ⟨v,hv,rfl⟩ := C.J_surj x ((dotProduct_comm _ _).trans hu)
  have he : Tan (pt x) (A.E (cut z x) v) := (dotProduct_comm _ _).trans hv
  have hv' : P.transition.D (A.atGraph (cut z x)) (A.E (cut z x) v) =
      (Y).V (pt (B.angle z x)) (C.J x v) := P.target_push C h hS _ hv
  rw [Affine.Sky.unitVector,map_smul,← hv',Change.push,
    P.push_pair C h hS x (P.incoming_tan C h hS x) he,(h.1 x).symmetric,P.incoming_eq,
    A.physical_scale,((h.1 x).normal v).2,mul_zero,smul_zero]

lemma push_incoming (x : Sph) :
    P.transition.push A (P.incoming C h hS) (cut z x) = (Y).normal (pt (B.angle z x)) := by
  obtain ⟨a,b,F⟩ := frame_at (pt_dot_self (B.angle z x))
  have ha : Tan ((Y).cut (pt (B.angle z x))).2.2
      (P.transition.push A (P.incoming C h hS) (cut z x)) := by
    rw [← P.cut_eq]
    exact (P.local_metric x).tangent (h.1 x).sphere (P.incoming_tan C h hS x)
  exact Affine.normal_unique ((Y).cutFrame_valid F) ha (P.incoming_null C h hS x)
    (P.incoming_pair C h hS x) (P.incoming_orthogonal C h hS x F.hux)
    (P.incoming_orthogonal C h hS x F.hvx)

end Junction
end GaussianEnd

end NullPenrose.Uniformization.FG
end
