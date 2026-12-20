module

public import NullPenrose.Uniformization.SachsCylinderGauss
public import NullPenrose.Uniformization.SachsConstraints

/-!
# Angular frame directions and radial derivatives on a luminosity sheet
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Jet

open Sachs.Metric (Dir)
open scoped ContDiff

def dir : Dir → Direction
  | none => fun _ => (1,0)
  | some i => fun z => (0,Sobolev.Hessian.dir i z.2)

lemma dir_cont (A : Dir) {n : WithTop ℕ∞} (hn : n ≤ ∞) : ContDiff ℝ n (dir A) := by
  cases A with
  | none => exact contDiff_const
  | some i => exact contDiff_const.prodMk (((Sobolev.Hessian.dir_cont i).of_le hn).comp contDiff_snd)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Base → E}

lemma radial (r : ℝ) (x : V3) (hf : DifferentiableAt ℝ f (r,x)) :
    HasDerivAt (fun t => f (t,x)) (d (dir none) f (r,x)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))

lemma angular (i : Idx) (r : ℝ) (x : V3) (hf : DifferentiableAt ℝ f (r,x)) :
    d (dir (some i)) f (r,x) =
      fderiv ℝ (fun y => f (r,y)) x (project x (basis i)) := by
  have h : HasFDerivAt (fun y : V3 => (r,y))
      ((0 : V3 →L[ℝ] ℝ).prod (1 : V3 →L[ℝ] V3)) x :=
    (hasFDerivAt_const r _).prodMk (hasFDerivAt_id x)
  erw [(hf.hasFDerivAt.comp x h).fderiv]
  rfl

lemma trace (i : Idx) (r : ℝ) (x : Sph) (hf : DifferentiableAt ℝ f (r,pt x)) :
    d (dir (some i)) f (r,pt x) = AngularFrame.D i (fun y => f (r,pt y)) x := by
  have h : DifferentiableAt ℝ (fun y : V3 => (r,y)) (pt x) := by fun_prop
  rw [angular i r (pt x) hf]
  exact (AngularFrame.D_trace i x (hf.comp _ h)).symm

lemma delta (A : Dir) (r : ℝ) (x : Sph) {u : Base → ℝ}
    (hu : DifferentiableAt ℝ u (r,pt x)) :
    d (dir A) u (r,pt x) = Sachs.Metric.delta A (fun t y => u (t,pt y)) r x := by
  cases A with
  | none => exact (radial r (pt x) hu).deriv.symm
  | some i => exact trace i r x hu

lemma congr {a r : ℝ} (A : Dir) (hr : a < r) (x : Sph)
    (hf : DifferentiableAt ℝ f (r,pt x)) (hg : DifferentiableAt ℝ g (r,pt x))
    (he : ∀ t > a, ∀ y : Sph, f (t,pt y) = g (t,pt y)) :
    d (dir A) f (r,pt x) = d (dir A) g (r,pt x) := by
  cases A with
  | none =>
    refine (radial r (pt x) hf).unique ((radial r (pt x) hg).congr_of_eventuallyEq ?_)
    exact (lt_mem_nhds hr).mono (fun t ht => he t ht x)
  | some i =>
    rw [trace i r x hf,trace i r x hg,funext (he r hr)]

lemma dir_rate (A : Direction) (i : Idx) (z : Base) :
    d A (dir (some i)) z = (0,fderiv ℝ (Sobolev.Hessian.dir i) z.2 (A z).2) := by
  have h := ((Sobolev.Hessian.dir_cont i).differentiable (by simp) z.2).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ))
  have g := (hasFDerivAt_const (0:ℝ) z (𝕜 := ℝ)).prodMk h
  unfold d
  erw [g.fderiv]
  rfl

lemma bracket_none (A : Dir) : bracket (dir none) (dir A) = 0 := by
  funext z
  cases A with
  | none => exact sub_self _
  | some i =>
    simp only [bracket,Pi.sub_apply,dir_rate]
    simp [d,dir]

lemma none_bracket (A : Dir) : bracket (dir A) (dir none) = 0 := by
  rw [show bracket (dir A) (dir none) = -bracket (dir none) (dir A) from
    (neg_sub ..).symm,bracket_none,neg_zero]

lemma bracket_some (i j : Idx) (z : Base) :
    bracket (dir (some i)) (dir (some j)) z =
      z.2 i • dir (some j) z - z.2 j • dir (some i) z := by
  simp only [bracket,Pi.sub_apply,dir_rate]
  simp only [dir,Prod.smul_mk,smul_zero,Prod.mk_sub_mk]
  rw [Sobolev.Hessian.bracket]

lemma normal_rate {a r : ℝ} (A : Dir) (hr : a < r) (x : Sph) {Y V : Vector}
    (hY : ContDiff ℝ 1 Y) (hV : ContDiff ℝ 1 V)
    (he : ∀ t > a, ∀ y : Sph, Tan (Y (t,pt y)).2.2 (V (t,pt y))) :
    (d (dir A) V (r,pt x)).2.2 ⬝ᵥ (Y (r,pt x)).2.2 =
      -Gaussian.inner (d (dir A) Y (r,pt x)) (V (r,pt x)) := by
  let z := (r,pt x)
  have h := (contDiff_dot hV.snd.snd hY.snd.snd).differentiable one_ne_zero z
  have hd := congr A hr x h (differentiableAt_const (0:ℝ)) he
  have ht := hasDerivAt_dot (diff (dir A) z (hV.differentiable one_ne_zero z)).snd.snd
    (diff (dir A) z (hY.differentiable one_ne_zero z)).snd.snd
  have hp := ht.unique (diff (dir A) z h)
  rw [hd] at hp
  simp only [Function.comp_apply,line_zero] at hp
  rw [Gaussian.inner,dotProduct_comm (d (dir A) Y (r,pt x)).2.2]
  exact eq_neg_of_add_eq_zero_left (hp.trans (by simp [d]))

end Cylinder.Jet

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
