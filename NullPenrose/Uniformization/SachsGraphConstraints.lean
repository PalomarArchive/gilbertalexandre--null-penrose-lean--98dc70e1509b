module

public import NullPenrose.Uniformization.SachsGraphGauss

/-!
# Luminosity constraints evaluated against angular vectors

Identify the raised normal-connection vector, its square and its
round divergence in the ambient projector representation. The two
constraint equations then become scalar identities suited to
differentiation along the affine leaves.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

open Sobolev.ContinuousGradient

def w (X : Fields) (r : ℝ) (y : V3) := Smooth.connection X (r,y)

def wDot (X : Fields) (r : ℝ) (y : V3) : V3 := fun i => (X.w.dot i).atRadius r y

def W (X : Fields) (r : ℝ) (y : V3) := inv X r y (w X r y)

def current (X : Fields) (r : ℝ) (y : V3) : V3 := fun i => (X.J i).atRadius r y

def pressure (X : Fields) (r : ℝ) (y : V3) := r^2 * X.pressure.atRadius r y

lemma w_smooth (X : Fields) {n : ℕ∞} : ContDiff ℝ n (fun z : Base3 => w X z.1 z.2) :=
  contDiff_pi.mpr fun i => (X.w i).smooth.of_le (by simp)

lemma W_smooth (X : Fields) {n : ℕ∞} : ContDiff ℝ n (fun z : Base3 => W X z.1 z.2) :=
  (inv_smooth X).clm_apply (w_smooth X)

lemma W_slice (X : Fields) (r : ℝ) {n : ℕ∞} : ContDiff ℝ n (W X r) :=
  (W_smooth X).comp (f := fun y => (r,y)) (contDiff_const.prodMk contDiff_id)

lemma w_radial (X : Fields) (r : ℝ) (y : V3) :
    HasDerivAt (fun t => w X t y) (wDot X r y) r :=
  hasDerivAt_pi.mpr fun i => Sobolev.slice_hasDeriv (X.w i).smooth r y

lemma divergence_congr {U V : V3 → V3} {x : Sph}
    (he : ∀ z : Sph, U (pt z) = V (pt z))
    (hu : DifferentiableAt ℝ U (pt x)) (hv : DifferentiableAt ℝ V (pt x)) :
    Rest.divergence U (pt x) = Rest.divergence V (pt x) :=
  tangentialTrace_congr fun _ hb => tangent_congr he hu hv hb

lemma divergence_entries {A : Fin 3 → V3 → ℝ} (h : ∀ i, ContDiff ℝ 1 (A i)) (x : Sph) :
    Sobolev.roundDiv A x = Rest.divergence (fun y i => A i y) (pt x) := by
  let M : V3 → V3 := fun y i => A i y
  have hd := (show ContDiff ℝ 1 M from contDiff_pi.mpr h).differentiable one_ne_zero (pt x)
  rw [Sobolev.roundDiv,Rest.divergence,tangentialTrace,trace3_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : A i = (CK.coord i) ∘ M := rfl
  rw [Sobolev.tangentD,he,fderiv_comp _ (CK.coord i).differentiableAt hd,(CK.coord i).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  rfl

/-- The radial equations at one point of the physical sheet. -/
structure Equations (X : Fields) (r : ℝ) (x : Sph) : Prop where
  connection : ∀ i,
    2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x)
  luminosity :
    X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x

variable {X : Fields} {p : Ex} {a r : ℝ} {x : Sph}
    (Y : Smooth.Orders X) (h : X.Kinematics p a) (hr : a < r)

include h hr

lemma w_tangent (x : Sph) : w X r (pt x) ⬝ᵥ pt x = 0 :=
  dot_flip (h.tangent r hr x)

lemma connection_eq (x : Sph) (heq : Equations X r x) :
    wDot X r (pt x) + (2 / r) • w X r (pt x) =
      -(fun j => X.divShear r j (pt x)) + tgrad (X.kappa r) (pt x) + current X r (pt x) := by
  have hp := h.positive.trans hr
  ext i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.add_apply,Pi.neg_apply,
    ← coordinate_dot (tgrad (X.kappa r) (pt x)) i,← tangent_pair]
  change (X.w.dot i).atPoint r x + 2 / r * (X.w i).atPoint r x =
    -X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) + (X.J i).atPoint r x
  apply mul_left_cancel₀ (sq_pos_of_pos hp).ne' (a := r^2)
  rw [← heq.connection i]
  field_simp
  ring

omit h hr in
lemma pressure_radial (x : Sph) (heq : Equations X r x) :
    HasDerivAt (fun t => pressure X t (pt x))
      (-X.curvature r x + X.div r x + X.square X.w r x + r^2 * X.e.atPoint r x -
        X.kappa r (pt x) * pressure X r (pt x)) r := by
  have he : (fun t => pressure X t (pt x)) = (fun t => X.z.atPoint t x - t) := by
    funext t
    change t^2 * X.pressure.atPoint t x = t^2 * X.pressure.atPoint t x + t - t
    ring
  rw [he]
  refine ((Sobolev.slice_hasDeriv X.z.smooth r (pt x)).fun_sub (hasDerivAt_id' r)).congr_deriv ?_
  have hz : X.z.atPoint r x = pressure X r (pt x) + r := rfl
  change X.z.dot.atPoint r x - 1 = _
  have hl := heq.luminosity
  rw [hz] at hl
  linarith only [hl]

include Y

lemma W_tangent (x : Sph) : W X r (pt x) ⬝ᵥ pt x = 0 :=
  (h.geometry Y x hr).dual_tangent (w_tangent h hr x)

lemma W_lower (x : Sph) : metric X r (pt x) (W X r (pt x)) = w X r (pt x) :=
  (h.geometry Y x hr).inverse (w_tangent h hr x)

lemma W_up (x : Sph) :
    W X r (pt x) = (fun i => up (X.g.atRadius r) (X.w.atRadius r) i (pt x)) := by
  obtain ⟨u,v,F⟩ := exists_dyad Y h hr x
  have hd := F.raised (h.geometry Y x hr) rfl (w_tangent h hr x)
  ext i
  rw [W,inv,hd]
  change _ = ∑ j, Ambient.inverse (pert X r) i j (pt x) * w X r (pt x) j
  simp only [inv_components Y h hr F,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  change _ = u i * (u ⬝ᵥ w X r (pt x)) + v i * (v ⬝ᵥ w X r (pt x)) +
    pt x i * (pt x ⬝ᵥ w X r (pt x))
  rw [dot_flip (w_tangent h hr x),dotProduct_comm u,dotProduct_comm v]
  ring

lemma W_square (x : Sph) : X.square X.w r x = w X r (pt x) ⬝ᵥ W X r (pt x) := by
  rw [W_up Y h hr]
  rfl

lemma W_div (x : Sph) : Rest.divergence (W X r) (pt x) = X.div r x := by
  let s := Sobolev.scale p
  have hu := up_cont (X.g.sky_extends p r) (h.w_tangent hr)
  rw [Fields.div,Ambient.divergence_eq (classical_sobolev p) (X.g.sky_extends p r)
    (h.covariant hr) (h.unit_area hr) (h.w_tangent hr),divergence_entries hu]
  exact divergence_congr (W_up Y h hr) ((W_slice X r (n := 1)).differentiable one_ne_zero _)
    ((contDiff_pi.mpr hu).differentiable one_ne_zero _)

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
