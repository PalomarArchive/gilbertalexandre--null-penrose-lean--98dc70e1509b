module

public import NullPenrose.ShearedComplete.AtomAtlas

/-!
# Angular growth of the C¹ coframe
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


namespace Atom


namespace Atlas

variable (A : Atlas) {u : V3 → ℝ}

lemma regular (hu : ContDiff ℝ 2 u) (U : Set V3) : Regular U (A.C u) := by
  have hs : ContDiff ℝ 1 (uncurry fun x s => A.C u s x) :=
    (A.smooth hu).comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨hs.continuous.continuousOn,fun s x _ => ?_,?_⟩
  · exact ((A.smooth hu).comp
      (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero x
  rintro ⟨x,s⟩ _
  exact (Tail.angular_smooth (f := fun x s => A.C u s x) (n := 0) (p := x) (t := s)
    (by rw [zero_add]; exact hs.contDiffAt)).continuousAt.continuousWithinAt

lemma past {s : ℝ} (hs : A.band.R ≤ s) : A.C u s = A.base.C u s := by
  ext x v i
  simp [C,A.band.zero s hs]

lemma growth (hu : ContDiff ℝ 2 u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 0 ≤ s → ∀ x ∈ S2, ‖A.C u s x‖ ≤ M*(s+1) := by
  obtain ⟨D,hd,hD⟩ := A.base.growth hu
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := A.band.R) |>.prod isCompact_S2
    ).exists_bound_of_continuousOn (A.smooth hu).continuous.continuousOn
  have hh := hd.trans (le_max_left D B)
  refine ⟨max D B,hh,fun s hs x hx => ?_⟩
  rcases le_total A.band.R s with h|h
  · rw [A.past h]
    exact (hD s hs x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (hB (s,x) ⟨⟨hs,h⟩,hx⟩).trans ((le_max_right _ _).trans
    (le_mul_of_one_le_right hh (le_add_of_nonneg_left hs)))

lemma derivative_bound (hu : ContDiff ℝ 2 u) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 0 ≤ s → ∀ x ∈ S2, ‖fderiv ℝ (A.C u s) x‖ ≤ M := by
  obtain ⟨D,hd,hD⟩ := A.base.derivative_bound hu
  have hc := (A.regular hu S2).derivative
  obtain ⟨B,hB⟩ := (isCompact_S2.prod (isCompact_Icc (a := 0) (b := A.band.R))
    ).exists_bound_of_continuousOn (hc.mono (prod_mono_right (subset_univ _)))
  refine ⟨max D B,hd.trans (le_max_left _ _),fun s hs x hx => ?_⟩
  rcases le_total A.band.R s with h|h
  · rw [A.past h]
    exact (hD s hs x hx).trans (le_max_left _ _)
  exact (hB (x,s) ⟨hx,hs,h⟩).trans (le_max_right _ _)


lemma col_turn (Z : Test uncharged) (ω : Angle) (s : ℝ) :
    L (Momentum.jet (Z.basis ω) (sky ω) (A.C u s)) =
      Turn.vec (Z.angle ω) (A.col u ω s) := by
  let D := fderiv ℝ (A.C u s) (sky ω)
  have hc : ContDiff ℝ 2 (fun p : Base => D p.2) := D.contDiff.comp contDiff_snd
  have hh (U) : Momentum.jet U (sky ω) (A.C u s) = Momentum.jet U (sky ω) D := by
    funext i
    simp only [Momentum.jet,D.fderiv]
    rfl
  rw [col,hh,hh]
  exact Turn.jet_turn (Z.angle ω) (axes_frame ω) hc 0

end Atlas

end Atom

end RN


end

end NullPenrose.ShearedFit
