module

public import NullPenrose.Characteristic.CutPenrose

/-!
# Tangential calculus for conformal changes of sky

We differentiate identities on the unit sphere along genuine tangent
curves, so none of the derivative laws depend on an angular extension.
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

namespace Mobius

structure Curve (x a : V3) where
  p : ℝ → V3
  zero : p 0 = x
  deriv : HasDerivAt p a 0
  unit : ∀ t, p t ∈ S2

namespace Curve

variable {x a : V3} (c : Curve x a)

theorem exists_curve (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) : Nonempty (Curve x a) := by
  obtain ⟨p,hp,hd,hu⟩ := Collar.sphere_curve hx ha
  exact ⟨p,hp,hd,hu⟩

lemma along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V3 → F}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (c.p t)) (fderiv ℝ f x a) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 c.deriv c.zero.symm

lemma derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V3 → F}
    {k : WithTop ℕ∞} (hf : ContDiff ℝ k f) (hk : k ≠ 0) :
    HasDerivAt (fun t => f (c.p t)) (fderiv ℝ f x a) 0 :=
  c.along (hf.differentiable hk x)

lemma projection {b : V3} (hb : b ⬝ᵥ x = 0) :
    HasDerivAt (fun t => tproj (c.p t) b) (-(b ⬝ᵥ a) • x) 0 := by
  have h := (hasDerivAt_const (0:ℝ) b).sub
    ((hasDerivAt_dot (hasDerivAt_const (0:ℝ) b) c.deriv).smul c.deriv)
  exact h.congr_deriv (by simp [c.zero,hb])

lemma field {f : V3 → Endo} (hf : DifferentiableAt ℝ f x) (b : V3) :
    HasDerivAt (fun t => f (c.p t) b) (fderiv ℝ f x a b) 0 :=
  ((c.along hf).clm_apply (hasDerivAt_const (0:ℝ) b)).congr_deriv (by simp)

end Curve

lemma diff_on_sphere {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : V3} {f g : V3 → F} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : EqOn f g S2) (hx : x ∈ S2) {a : V3} (ha : a ⬝ᵥ x = 0) :
    fderiv ℝ f x a = fderiv ℝ g x a := by
  obtain ⟨c⟩ := Curve.exists_curve hx ha
  exact (c.along hf).unique ((c.along hg).congr_of_eventuallyEq
    (Eventually.of_forall fun t => he (c.unit t)))

lemma tg_smooth {f : V3 → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) :
    ContDiff ℝ m (tgrad f) :=
  contDiff_tproj contDiff_id (contDiff_pi.mpr fun _ =>
    (hf.fderiv_right h).clm_apply contDiff_const)

lemma ext_tangent {x p q : V3} (hx : x ∈ S2) (hp : p ⬝ᵥ x = 0) (hq : q ⬝ᵥ x = 0)
    (he : ∀ a, a ⬝ᵥ x = 0 → p ⬝ᵥ a = q ⬝ᵥ a) : p = q := by
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hx
  exact tangent_ext F hp hq (he _ F.hux) (he _ F.hvx)

lemma ext_dot {p q : V3} (h : ∀ a, p ⬝ᵥ a = q ⬝ᵥ a) : p = q := by
  ext i
  simpa using h (Pi.single i 1)

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
