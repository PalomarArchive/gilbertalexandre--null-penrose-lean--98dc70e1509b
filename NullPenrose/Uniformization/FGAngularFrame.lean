module

public import NullPenrose.Uniformization.FGConformalChart
public import NullPenrose.Uniformization.SkyVolume

/-!
# Tangent maps in a fixed ambient frame

Extend a sphere differential by sending the outward normal to the outward
normal. The resulting linear maps compose, the inverse differential is
their ordinary inverse, and their determinant is the oriented angular
Jacobian. All three statements use only tangent derivatives on the sky.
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
open NullPenrose.SphereGreenOperator
open NullPenrose.Uniformization.Bondi.AngularMeasure

namespace AngularFlow

lemma derivative_on_sphere {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : V3 → E} {x : Sph} (hf : DifferentiableAt ℝ f (pt x))
    (hg : DifferentiableAt ℝ g (pt x)) (he : ∀ y : Sph, f (pt y) = g (pt y))
    {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    fderiv ℝ f (pt x) v = fderiv ℝ g (pt x) v := by
  have hr := ((radial_smooth (v := pt x) (Schauder.sph_ne_zero x)).differentiableAt
    one_ne_zero).hasFDerivAt
  rw [fderiv_radial_pt] at hr
  have hf' : HasFDerivAt f (fderiv ℝ f (pt x)) (radial (pt x)) := by
    rw [radial_pt]
    exact hf.hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g (pt x)) (radial (pt x)) := by
    rw [radial_pt]
    exact hg.hasFDerivAt
  have h := hf'.comp (pt x) hr
  rw [show f ∘ radial = g ∘ radial from funext (fun p => he (pole p))] at h
  have hc := congrArg (fun L : V3 →L[ℝ] E => L v) (h.unique (hg'.comp (pt x) hr))
  simpa [project_eq hv] using hc

/-- A sphere diffeomorphism with twice differentiable ambient extensions
in both directions. No value outside the sphere affects the angular lift. -/
structure Diffeo where
  φ : Sph ≃ₜ Sph
  F : V3 → V3
  G : V3 → V3
  fC : ∀ x : Sph, ContDiffAt ℝ 2 F (pt x)
  gC : ∀ x : Sph, ContDiffAt ℝ 2 G (pt x)
  f_eq : ∀ x, F (pt x) = pt (φ x)
  g_eq : ∀ x, G (pt x) = pt (φ.symm x)

namespace Diffeo

def identity : Diffeo := ⟨Homeomorph.refl _,id,id,fun _ => contDiffAt_id,
  fun _ => contDiffAt_id,fun _ => rfl,fun _ => rfl⟩

def symm (f : Diffeo) : Diffeo :=
  ⟨f.φ.symm,f.G,f.F,f.gC,f.fC,f.g_eq,f.f_eq⟩

def comp (f g : Diffeo) : Diffeo where
  φ := g.φ.trans f.φ
  F := f.F ∘ g.F
  G := g.G ∘ f.G
  fC x := (show ContDiffAt ℝ 2 f.F (g.F (pt x)) by rw [g.f_eq]; exact f.fC _).comp _ (g.fC x)
  gC x := (show ContDiffAt ℝ 2 g.G (f.G (pt x)) by rw [f.g_eq]; exact g.gC _).comp _ (f.gC x)
  f_eq x := by rw [Function.comp_apply,g.f_eq,f.f_eq]; rfl
  g_eq x := by rw [Function.comp_apply,f.g_eq,g.g_eq]; rfl

variable (f g : Diffeo)

lemma diff (x : Sph) : DifferentiableAt ℝ f.F (pt x) :=
  (f.fC x).differentiableAt (by norm_num)

lemma tangent (x : Sph) (v : V3) (hv : pt x ⬝ᵥ v = 0) :
    pt (f.φ x) ⬝ᵥ fderiv ℝ f.F (pt x) v = 0 :=
  sphere_derivative f.φ f.diff f.f_eq x v hv

def lower : V3 →L[ℝ] (V3 →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := dotLV
    map_add' := by
      intro u v
      ext w
      exact add_dotProduct u v w
    map_smul' := by
      intro a v
      ext w
      exact smul_dotProduct a v w
  }

lemma smooth_project : ContDiff ℝ ∞ project :=
  contDiff_const.sub (lower.contDiff.smulRight contDiff_id)

/-- The differential on the tangent plane, together with the specified
action on the unit normal. Its determinant is the oriented sky Jacobian. -/
def frame (u : V3) : End3 :=
  (fderiv ℝ f.F u).comp (project u) + (dotLV u).smulRight (f.F u)

lemma frame_apply (u v : V3) : f.frame u v =
    fderiv ℝ f.F u (project u v) + (u ⬝ᵥ v) • f.F u := rfl

lemma frame_tangent {x : Sph} {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    f.frame (pt x) v = fderiv ℝ f.F (pt x) v := by
  rw [frame_apply,project_eq hv,hv,zero_smul,add_zero]

lemma frame_normal (x : Sph) : f.frame (pt x) (pt x) = pt (f.φ x) := by
  rw [frame_apply,project_self,map_zero,pt_dot_self,one_smul,zero_add,f.f_eq]

lemma frame_regular (x : Sph) : ContDiffAt ℝ 1 f.frame (pt x) := by
  have hf := (f.fC x).fderiv_right (m := 1) (by norm_num)
  have hp := (smooth_project.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt (x := pt x)
  exact (hf.clm_comp hp).add (lower.contDiff.contDiffAt.smulRight
    ((f.fC x).of_le (by norm_num)))

lemma frame_congr {f g : Diffeo} (h : ∀ x, f.φ x = g.φ x) (x : Sph) :
    f.frame (pt x) = g.frame (pt x) := by
  have he : ∀ y : Sph, f.F (pt y) = g.F (pt y) := by
    intro y
    rw [f.f_eq,g.f_eq,h]
  ext v i
  rw [frame_apply,frame_apply,derivative_on_sphere (f.diff x) (g.diff x) he
    (project_tan x v),he x]

lemma frame_comp (x : Sph) :
    (f.comp g).frame (pt x) = (f.frame (pt (g.φ x))).comp (g.frame (pt x)) := by
  have hd : DifferentiableAt ℝ f.F (g.F (pt x)) := by rw [g.f_eq]; exact f.diff _
  apply ContinuousLinearMap.ext
  intro v
  rw [frame_apply,show (f.comp g).F = f.F ∘ g.F from rfl,
    fderiv_comp (pt x) hd (g.diff x),ContinuousLinearMap.comp_apply,Function.comp_apply,
    g.f_eq,ContinuousLinearMap.comp_apply,frame_apply g,g.f_eq,map_add,map_smul,
    frame_tangent f (g.tangent x _ (project_tan x v)),frame_normal,f.f_eq]

@[simp] lemma frame_identity (u : V3) : identity.frame u = ContinuousLinearMap.id ℝ V3 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [frame_apply,show identity.F = id from rfl,fderiv_id]
  simp [project_apply]

lemma frame_cancel (x : Sph) :
    (f.symm.frame (pt (f.φ x))).comp (f.frame (pt x)) = ContinuousLinearMap.id ℝ V3 := by
  rw [← frame_comp,frame_congr (g := identity) (fun y => f.φ.symm_apply_apply y),frame_identity]

lemma frame_invertible (x : Sph) : (f.frame (pt x)).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse _ (f.frame_cancel x)
  simpa only [symm, Homeomorph.symm_symm, Homeomorph.symm_apply_apply] using
    f.symm.frame_cancel (f.φ x)

lemma frame_inverse (x : Sph) :
    f.symm.frame (pt x) = (f.frame (pt (f.φ.symm x))).inverse := by
  symm
  apply ContinuousLinearMap.inverse_eq
  · exact f.symm.frame_cancel x
  · simpa only [Homeomorph.apply_symm_apply] using f.frame_cancel (f.φ.symm x)

lemma det_smooth : ContDiff ℝ ∞ (fun M : End3 => M.det) := by
  simp_rw [fun M : End3 => determinant_frame M (frameS 0 0),triple_apply]
  fun_prop

def jacobian (p : V3) : ℝ := (f.frame p).det

lemma jacobian_regular (x : Sph) : ContDiffAt ℝ 1 f.jacobian (pt x) :=
  (det_smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.comp _
    (f.frame_regular x)

lemma jacobian_apply (x : Sph) {u v : V3} (h : Frame u v (pt x)) :
    f.jacobian (pt x) = triple (fderiv ℝ f.F (pt x) u) (fderiv ℝ f.F (pt x) v) (f.F (pt x)) := by
  rw [jacobian,determinant_frame _ h,frame_normal,f_eq,frame_tangent _
    ((dotProduct_comm _ _).trans h.hux),frame_tangent _ ((dotProduct_comm _ _).trans h.hvx)]

@[simp] lemma jacobian_identity (u : V3) : identity.jacobian u = 1 := by
  rw [jacobian,frame_identity]
  exact LinearMap.det_id

end Diffeo

end AngularFlow

end NullPenrose.Uniformization.FG
end
