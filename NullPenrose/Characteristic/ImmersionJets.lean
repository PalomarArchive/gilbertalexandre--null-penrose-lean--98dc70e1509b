module

public import NullPenrose.Characteristic.ImmersionPatch

/-!
# Cancellation of third parametrization derivatives in the ambient curvature pullback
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

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Patch

variable (F : Patch E) (M : Ambient E)

lemma lower (a b c : Event) :
    Coordinates.lower (F.metric M) a b c =
      M.K F.y (F.L a) (F.L b) (F.L c) + M.g F.y (F.H 0 a b) (F.L c) := by
  unfold Coordinates.lower Coordinates.d Ambient.K y L
  rw [F.metric_first, F.metric_first, F.metric_first,
    F.H_symm 0 b a,F.H_symm 0 c a,F.H_symm 0 c b,
    M.symm _ (F.D 0 b) (F.H 0 a c)]
  ring

lemma second (a b c e : Event) :
    Coordinates.dd (F.metric M) a b c e =
      M.dd F.y (F.L a) (F.L b) (F.L c) (F.L e) +
      M.d F.y (F.H 0 a b) (F.L c) (F.L e) +
      M.d F.y (F.L b) (F.H 0 a c) (F.L e) +
      M.d F.y (F.L b) (F.L c) (F.H 0 a e) +
      (M.d F.y (F.L a) (F.H 0 b c) (F.L e) +
        M.g F.y (F.J 0 a b c) (F.L e) +
        M.g F.y (F.H 0 b c) (F.H 0 a e)) +
      (M.d F.y (F.L a) (F.L c) (F.H 0 b e) +
        M.g F.y (F.H 0 a c) (F.H 0 b e) +
        M.g F.y (F.L c) (F.J 0 a b e)) := by
  have hg := F.along_map (M.smooth.of_le (by norm_num)) 0 a
  have hd := F.along_map M.smooth_d 0 a
  have h₁ := ((hd.clm_apply (F.move 0 a b)).clm_apply (F.move 0 a c)).clm_apply (F.move 0 a e)
  have h₂ := (hg.clm_apply (F.move₂ 0 a b c)).clm_apply (F.move 0 a e)
  have h₃ := (hg.clm_apply (F.move 0 a c)).clm_apply (F.move₂ 0 a b e)
  have hf := (F.metric_C2 M c e).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have hh := (derivative hf 0 a).clm_apply (hasDerivAt_const (0:ℝ) b)
  have hh' := hh.congr_deriv (show _ = Coordinates.dd (F.metric M) a b c e by
    simp [Coordinates.dd])
  apply hh'.unique
  refine (((h₁.add h₂).add h₃).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => F.metric_first M _ _ _ _)).congr_deriv ?_
  simp only [affine_zero, add_apply]
  rfl

lemma J_inner (p a b c : Event) : F.J p a b c = F.J p a c b :=
  (F.move₂ p a b c).unique ((F.move₂ p a c b).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => F.H_symm ..))

lemma J_outer (p a b c : Event) : F.J p a b c = F.J p c b a := by
  rw [F.J_inner,F.J_symm p a c,F.J_inner p c a]

lemma principal (a b c e : Event) :
    Coordinates.principal (F.metric M) a b c e =
      M.naive F.y (F.L a) (F.L b) (F.L c) (F.L e) +
      M.K F.y (F.L b) (F.L c) (F.H 0 a e) + M.K F.y (F.L a) (F.L e) (F.H 0 b c) -
      M.K F.y (F.L a) (F.L c) (F.H 0 b e) - M.K F.y (F.L b) (F.L e) (F.H 0 a c) +
      M.g F.y (F.H 0 b c) (F.H 0 a e) - M.g F.y (F.H 0 a c) (F.H 0 b e) := by
  rw [Coordinates.principal,F.second,F.second,F.second,F.second]
  simp only [F.H_symm 0 c b,F.H_symm 0 e a,F.H_symm 0 e b,F.H_symm 0 c a,F.H_symm 0 e c,
    F.H_symm 0 b a]
  unfold Ambient.naive Ambient.K
  rw [F.J_outer 0 a c b,F.J_outer 0 b e a,F.J_inner 0 a c e,F.J_inner 0 b e c,
    M.symm _ (F.H 0 a e) (F.H 0 b c), M.symm _ (F.H 0 b e) (F.H 0 a c),
    M.d_symm _ (F.L a) (F.H 0 b c), M.d_symm _ (F.L b) (F.H 0 a e),
    M.d_symm _ (F.L a) (F.H 0 b e), M.d_symm _ (F.L b) (F.H 0 a c)]
  ring

end Patch

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
