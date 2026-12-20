module

public import NullPenrose.ShearedComplete.SquaresUnbroken

/-!
# Smooth angular data in ambient representatives

Smoothness of the input coframe gives the required smoothness of
its tangent restriction on each side of the initial graph.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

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


namespace D2


open scoped ContDiff

namespace Piece

lemma screen_smooth {P : Piece} (h : ContDiff ℝ ∞ P.E)
    (x : V3) (hx : x ∈ S2) (s : ℝ) : ContDiffAt ℝ ∞ P.screen (s,x) := by
  have hx' : x ⬝ᵥ x ≠ 0 := ne_of_eq_of_ne hx one_ne_zero
  have hy := (contDiffAt_nrm (k := ⊤) hx').comp (s,x) (contDiffAt_snd (E := ℝ))
  have hp : ContDiff ℝ ∞ P.residue :=
    h.sub (contDiff_fst.smul contDiff_const)
  have hb : ContDiff ℝ ∞ (fun z : Base => tangentPart z.2 (P.residue z)) :=
    smooth_tangentPart contDiff_snd hp
  let F : Base → Base := fun z => (z.1,nrm z.2)
  have hf : ContDiffAt ℝ ∞ F (s,x) := contDiffAt_fst.prodMk hy
  exact (hb.contDiffAt (x := F (s,x))).comp (s,x) hf

end Piece

namespace Datum

variable (S : Datum)

lemma smooth_of_ambient (hT : ContDiff ℝ ∞ S.T) (hG : ContDiff ℝ ∞ S.G)
    (h₁ : ContDiff ℝ ∞ S.inside.E) (h₂ : ContDiff ℝ ∞ S.outside.E)
    (hb : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ t in atTop, ∀ x ∈ S2,
      ‖iteratedFDeriv ℝ k (fun y => S.outside.screen (t,y)) x‖ ≤ C) :
    S.Smooth := by
  have hu : ContDiff ℝ ∞ S.u := (Screen.tr_smooth contDiff_id hG).div_const _
  have hn (x : V3) (hx : x ∈ S2) : ContDiffAt ℝ ∞ nrm x :=
    contDiffAt_nrm (ne_of_eq_of_ne hx one_ne_zero)
  exact ⟨fun x hx => hT.contDiffAt.comp _ (hn x hx),
    fun x hx => hu.contDiffAt.comp _ (hn x hx),fun x hx t _ => Piece.screen_smooth h₁ x hx t,
    fun x hx t _ => Piece.screen_smooth h₂ x hx t,hb⟩

end Datum

end D2

end RN

end

end NullPenrose.ShearedFit
