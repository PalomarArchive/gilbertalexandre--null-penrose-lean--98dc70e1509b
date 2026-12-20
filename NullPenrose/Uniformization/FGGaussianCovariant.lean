module

public import NullPenrose.Uniformization.FGGaussianKoszul

/-!
# Covariant differentiation of a transported vector

The normal derivative of a sphere-tangent field is fixed by tangency.
It cancels the spherical Hessian correction, so the normal form and
second fundamental form transform by the ordinary Jacobian.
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


namespace Change
open Gaussian.Normal (N)

variable {A : Data} {P : Change} {M : Raw} {p : X} {W : X → Cyl}

def push (P : Change) (A : Data) (W : X → Cyl) (p : X) := P.D (A.atGraph p) (W p)

lemma push_diff (P : Change) (h : RegularPoint A p) (hw : DifferentiableAt ℝ W p) :
    DifferentiableAt ℝ (P.push A W) p :=
  ((P.D_C1.differentiable one_ne_zero _).comp _ h.graph).clm_apply hw

lemma push_deriv (P : Change) (h : RegularPoint A p) (hw : DifferentiableAt ℝ W p)
    {v : V3} (hv : p.2 ⬝ᵥ v = 0) :
    fderiv ℝ (P.push A W) p (0,v) =
      P.H (A.atGraph p) (A.E p v) (W p) + P.D (A.atGraph p) (fderiv ℝ W p (0,v)) := by
  have hg := ((P.D_C1.differentiable one_ne_zero _).hasFDerivAt.comp p h.graph.hasFDerivAt)
    |>.clm_apply hw.hasFDerivAt
  have he := congrArg (fun d => d (0,v)) hg.fderiv
  simpa only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,h.graph_velocity _ hv,Function.comp_apply,H,push,add_comm]
    using! he

variable {z : ℝ} {x : Sph}

lemma field_radial (hw : DifferentiableAt ℝ W (cut z x))
    (ht : ∀ y : Sph, Tan (pt y) (W (cut z y))) {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    (fderiv ℝ W (cut z x) (0,v)).2.2 ⬝ᵥ pt x = -(v ⬝ᵥ (W (cut z x)).2.2) := by
  obtain ⟨f,hf,hd,hs⟩ := sphere_deriv (pt_dot_self x) ((dotProduct_comm _ _).trans hv)
  have hg := hw.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const _ z).prodMk hd) (by rw [hf]; rfl)
  have he : (fun t => (W (z,f t)).2.2 ⬝ᵥ f t) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [hs] with t hh
    obtain ⟨y,hy⟩ := SmoothSky.of_sphere hh
    rw [← hy]
    exact ht y
  have hc := (hasDerivAt_dot hg.snd.snd hd).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
  rw [Function.comp_apply,hf,dotProduct_comm (W _).2.2] at hc
  exact eq_neg_of_add_eq_zero_left hc

lemma push_proj (P : Change) (h : RegularPoint A (cut z x)) (hw : DifferentiableAt ℝ W (cut z x))
    (ht : ∀ y : Sph, Tan (pt y) (W (cut z y))) {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    let p := cut z x
    P.D (A.atGraph p) (proj (pt x) (fderiv ℝ W p (0,v))) +
      P.corrected (A.atGraph p) (A.E p v) (W p) =
      fderiv ℝ (P.push A W) p (0,v) := by
  let p := cut z x
  let c := A.atGraph p
  let b := fderiv ℝ W p (0,v)
  have he : Gaussian.inner c b = -Gaussian.inner (A.E p v) (W p) :=
    (dotProduct_comm _ _).trans (field_radial hw ht hv)
  change P.D c (proj c.2.2 b) + P.corrected c _ _ = _
  rw [projected,he,map_sub,map_smul,corrected,P.push_deriv h hw hv]
  dsimp only [b,c,p]
  rw [neg_smul]
  abel

namespace Isometry

lemma pairing (e : P.Isometry A M (A.atGraph (cut z x))) (h : RegularPoint A (cut z x))
    (hw : DifferentiableAt ℝ W (cut z x)) (ht : ∀ y : Sph, Tan (pt y) (W (cut z y)))
    {v : V3} (hv : pt x ⬝ᵥ v = 0) {Y : Cyl} (hy : Tan (pt x) Y) :
    let p := cut z x
    let c := A.atGraph p
    A.pairing W p v Y =
      M.g (P.f c) (fderiv ℝ (P.push A W) p (0,v)) (P.D c Y) +
      M.K (P.f c) (P.D c (A.E p v)) (P.push A W p) (P.D c Y) := by
  have he : Tan (pt x) (A.E (cut z x) v) := (dotProduct_comm _ _).trans hv
  have hq := P.push_proj h hw ht hv
  dsimp only [Data.pairing]
  rw [h.symmetric _ Y,← project_pair h hy,show (cut z x).2 = pt x from rfl,e.metric h.sphere hy
    (Collar.proj_tan (pt_dot_self x) _),e.koszul h he (ht x) hy,← hq,
    map_add,add_apply,M.symm _ (P.D _ Y),push]
  ring

end Isometry
end Change
end GaussianEnd

end NullPenrose.Uniformization.FG
end
