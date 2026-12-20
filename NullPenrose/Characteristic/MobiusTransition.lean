module

public import NullPenrose.Characteristic.MobiusInverse

/-!
# Transitions between two terminal skies

Relabeling the same spacelike cut produces a conformal map whose
scale is the ratio of the two pointwise radii.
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

variable {G : Geometry} {A B : Sky G} {f : V3 → V3}

structure Relates (A B : Sky G) (f : V3 → V3) : Prop where
  smooth : ContDiff ℝ 6 f
  maps : MapsTo f S2 S2
  label : ∀ x ∈ S2, A.φ (f x) = B.φ x

namespace Relates

variable (h : Relates A B f)
include h

variable {x a b : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hb : b ⬝ᵥ x = 0)
include hx

lemma cut : A.cut (f x) = B.cut x := by
  change atH (G.T (A.φ (f x)),A.φ (f x)) = atH (G.T (B.φ x),B.φ x)
  rw [h.label _ hx]

include ha

lemma angular : A.angular (f x) (fderiv ℝ f x a) = B.angular x a := by
  have hf := h.smooth.differentiable (by norm_num) x
  have hg := A.smooth.differentiable (by norm_num) (f x)
  have hd := diff_on_sphere (hg.comp x hf) (B.smooth.differentiable (by norm_num) x)
    (fun y hy => h.label y hy) hx ha
  rw [fderiv_comp _ hg hf] at hd
  exact hd

lemma tangent : fderiv ℝ f x a ⬝ᵥ f x = 0 :=
  map_tangent (h.smooth.of_le (by norm_num)) h.maps hx ha

lemma time : A.k (f x) ⬝ᵥ fderiv ℝ f x a = B.k x ⬝ᵥ a := by
  rw [Sky.k,Sky.k,tgrad_dot_tan (h.tangent hx ha),tgrad_dot_tan ha,
    Sky.T,Sky.T,fderiv_comp _ (G.cut.differentiable (by norm_num) _)
      (A.smooth.differentiable (by norm_num) _),
    fderiv_comp _ (G.cut.differentiable (by norm_num) _)
      (B.smooth.differentiable (by norm_num) _),ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,h.label _ hx]
  exact congrArg (fderiv ℝ G.T (B.φ x)) (h.angular hx ha)

lemma vector : A.V (f x) (fderiv ℝ f x a) = B.V x a := by
  rw [Sky.V,Sky.V,h.angular hx ha,h.time hx ha]

include hb in
lemma metric :
    A.R (f x)^2 * (fderiv ℝ f x a ⬝ᵥ fderiv ℝ f x b) =
    B.R x^2 * (a ⬝ᵥ b) := by
  rw [← A.induced (h.maps hx) (h.tangent hx ha) (h.tangent hx hb),
    h.cut hx,h.vector hx ha,h.vector hx hb,B.induced hx ha hb]

end Relates

namespace Transition

def between (A B : Sky G) : V3 → V3 := A.inverse ∘ B.φ

lemma related (A B : Sky G) : Relates A B (between A B) :=
  ⟨A.inverse_C6.comp B.smooth,A.inverse_maps.comp B.sky,fun _ hx => A.right (B.sky hx)⟩

def change (A B : Sky G) : Conformal where
  f := between A B
  k x := B.R x / A.R (between A B x)
  smooth := (related A B).smooth
  scale := B.R_C5.div (A.R_C5.comp ((related A B).smooth.of_le (by norm_num)))
    (fun x => (A.R_pos _).ne')
  pos x := div_pos (B.R_pos x) (A.R_pos _)
  maps := (related A B).maps
  law x hx a b ha hb := by
    have hh := (related A B).metric hx ha hb
    field_simp [(A.R_pos (between A B x)).ne']
    rwa [mul_comm]

lemma bij (A B : Sky G) : BijOn (change A B).f S2 S2 := by
  have h := related A B
  refine ⟨h.maps,fun x hx y hy he => B.bij.injOn hx hy ?_,fun x hx => ?_⟩
  · rw [← h.label _ hx,← h.label _ hy]
    exact congrArg A.φ he
  · obtain ⟨y,hy,he⟩ := B.bij.surjOn (A.sky hx)
    refine ⟨y,hy,?_⟩
    change A.inverse (B.φ y) = x
    rw [he,A.left hx]

lemma compatible (A B : Sky G) : Relates A B (change A B).f := related A B

end Transition

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
