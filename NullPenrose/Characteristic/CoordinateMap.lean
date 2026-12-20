module

public import NullPenrose.Characteristic.CoordinateTrace

/-!
# First and second jets of a coordinate map

A smooth parametrization into the spacetime cylinder has a tangent
first derivative. The normal component of its second derivative is
fixed by the equation of the unit sphere.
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

structure Param where
  f : Event → Event
  smooth : ContDiff ℝ 3 f
  sphere : ∀ᶠ p in 𝓝 0, (f p).2.2 ∈ S2

namespace Param

variable (F : Param)

def D := fderiv ℝ F.f
def H := fderiv ℝ F.D
def J := fderiv ℝ F.H

abbrev L := F.D 0
abbrev y := F.f 0

lemma D_C2 : ContDiff ℝ 2 F.D := F.smooth.fderiv_right (by norm_num)
lemma H_C1 : ContDiff ℝ 1 F.H := F.D_C2.fderiv_right (by norm_num)

lemma path (p a : Event) : HasDerivAt (fun t => F.f (affineLine p a t)) (F.D p a) 0 :=
  derivative (F.smooth.of_le (by norm_num)) p a

lemma move (p a b : Event) : HasDerivAt (fun t => F.D (affineLine p a t) b) (F.H p a b) 0 := by
  have hd := (derivative (F.D_C2.of_le (by norm_num)) p a).clm_apply
    (hasDerivAt_const (0:ℝ) b)
  exact hd.congr_deriv (by simp [H])

lemma move₂ (p a b c : Event) :
    HasDerivAt (fun t => F.H (affineLine p a t) b c) (F.J p a b c) 0 := by
  have hd := ((derivative F.H_C1 p a).clm_apply (hasDerivAt_const (0:ℝ) b)).clm_apply
    (hasDerivAt_const (0:ℝ) c)
  exact hd.congr_deriv (by simp [J])

lemma H_symm (p a b : Event) : F.H p a b = F.H p b a :=
  F.smooth.contDiffAt.isSymmSndFDerivAt (by norm_num) a b

lemma J_symm (p a b c : Event) : F.J p a b c = F.J p b a c := by
  have hh := F.D_C2.contDiffAt.isSymmSndFDerivAt (x := p) (by norm_num) a b
  exact congrArg (fun L : Event →L[ℝ] Event => L c) hh

lemma near {p : Event} (hp : ∀ᶠ q in 𝓝 p, (F.f q).2.2 ∈ S2) (a : Event) :
    Tan (F.f p).2.2 (F.D p a) := by
  have he : (fun t => (F.f (affineLine p a t)).2.2 ⬝ᵥ (F.f (affineLine p a t)).2.2) =ᶠ[𝓝 0]
      (fun _ => (1:ℝ)) := by
    have ht : Tendsto (affineLine p a) (𝓝 0) (𝓝 p) := by
      simpa [ContinuousAt,affine_zero] using (affine_deriv p a).continuousAt
    exact ht.eventually hp
  have hd := (F.path p a).snd.snd
  have hh := (hasDerivAt_dot hd hd).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq he)
  rw [affine_zero,dotProduct_comm (F.f p).2.2] at hh
  change _ ⬝ᵥ _ = 0
  linarith only [hh]

lemma tan (a : Event) : Tan F.y.2.2 (F.L a) := F.near F.sphere a

lemma H_normal (a b : Event) : (F.H 0 a b).2.2 ⬝ᵥ F.y.2.2 = -inner (F.L a) (F.L b) := by
  have he : (fun t => (F.D (affineLine 0 a t) b).2.2 ⬝ᵥ (F.f (affineLine 0 a t)).2.2)
      =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    have ht : Tendsto (affineLine 0 a) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt,affine_zero] using (affine_deriv 0 a).continuousAt
    filter_upwards [ht.eventually F.sphere.eventually_nhds] with t h
    exact F.near h b
  have hh := (hasDerivAt_dot (F.move 0 a b).snd.snd (F.path 0 a).snd.snd).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
  rw [affine_zero,dotProduct_comm (F.D 0 b).2.2] at hh
  exact eq_neg_of_add_eq_zero_left hh

def metric (M : Raw) : Coefficients := fun a b p => M.g (F.f p) (F.D p a) (F.D p b)

lemma metric_C2 (M : Raw) (a b : Event) : ContDiff ℝ 2 (F.metric M a b) :=
  ((M.smooth.comp (F.smooth.of_le (by norm_num))).clm_apply
    (F.D_C2.clm_apply contDiff_const)).clm_apply (F.D_C2.clm_apply contDiff_const)

lemma along_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Event → E} (hg : ContDiff ℝ 1 g) (p a : Event) :
    HasDerivAt (fun t => g (F.f (affineLine p a t))) (fderiv ℝ g (F.f p) (F.D p a)) 0 :=
  (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (F.path p a) (by rw [affine_zero])

lemma metric_first (M : Raw) (p a b c : Event) :
    fderiv ℝ (F.metric M b c) p a =
      M.d (F.f p) (F.D p a) (F.D p b) (F.D p c) +
      M.g (F.f p) (F.H p a b) (F.D p c) + M.g (F.f p) (F.D p b) (F.H p a c) := by
  have hg := F.along_map (M.smooth.of_le (by norm_num)) p a
  have hm := (hg.clm_apply (F.move p a b)).clm_apply (F.move p a c)
  exact (derivative ((F.metric_C2 M b c).of_le (by norm_num)) p a).unique
    (hm.congr_deriv (by rw [affine_zero, add_apply]; rfl))

end Param

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
