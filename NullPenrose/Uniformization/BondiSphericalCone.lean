module

public import NullPenrose.Uniformization.BondiSphericalCover

/-!
# Local inversion of the homogeneous extension

Extend a spherical map along rays, preserving the radius. At a unit
vector the derivative in the radial direction is the value of the
map. The determinant of the ambient derivative is thus the oriented
tangent Jacobian.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter Topology Function Set
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Sky

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder CK

namespace Spherical

def radius (p : V3) := ‖lift p‖

def cone (F : V3 → V3) (p : V3) := radius p • F (radial p)

lemma radius_pt (x : Sph) : radius (pt x) = 1 := by
  rw [radius,lift_pt,norm_sph]

lemma cone_pt (F : V3 → V3) (x : Sph) : cone F (pt x) = F (pt x) := by
  rw [cone,radius_pt,radial_pt,one_smul]

lemma radius_smooth {n : ℕ∞} {p : V3} (hp : lift p ≠ 0) :
    ContDiffAt ℝ n radius p :=
  lift.contDiff.contDiffAt.norm ℝ hp

lemma radial_regular {n : ℕ∞} {p : V3} (hp : lift p ≠ 0) :
    ContDiffAt ℝ n radial p :=
  (ofLpL.contDiff.contDiffAt.comp p ((contDiffAt_nrmE hp).comp p
    lift.contDiff.contDiffAt)).congr_of_eventuallyEq (radial_near hp)

lemma radius_deriv (x : Sph) (u : V3) :
    fderiv ℝ radius (pt x) u = pt x ⬝ᵥ u := by
  have h₁ : DifferentiableAt ℝ radius (pt x) :=
    (radius_smooth (n := 1) (shell_ne (shell_pt x))).differentiableAt (by simp)
  have h₂ := (radial_smooth (shell_ne (shell_pt x))).differentiableAt one_ne_zero
  have he : (fun p : V3 => radius p • radial p) = id := funext length_radial
  have hi := congrArg (fun F => fderiv ℝ F (pt x) u) he
  rw [fderiv_fun_smul h₁ h₂,fderiv_id,ContinuousLinearMap.id_apply,add_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,fderiv_radial_pt,radius_pt,
    one_smul,radial_pt] at hi
  have hv := congrArg (fun b => pt x ⬝ᵥ b) hi
  simpa only [dotProduct_add,project_tan,dotProduct_smul,smul_eq_mul,pt_dot_self,
    mul_one,zero_add,add_zero] using hv

variable {F : V3 → V3} {n : ℕ∞}
    (hF : ∀ x : Sph, ContDiffAt ℝ n F (pt x))
    (hn : (n : WithTop ℕ∞) ≠ 0) (hp : Positive F)

include hF

lemma cone_smooth (x : Sph) : ContDiffAt ℝ n (cone F) (pt x) :=
  (radius_smooth (shell_ne (shell_pt x))).smul
    ((hF (pole (pt x))).comp (pt x) (f := radial) (radial_regular (shell_ne (shell_pt x))))

include hn

lemma cone_deriv (x : Sph) (u : V3) :
    fderiv ℝ (cone F) (pt x) u =
      fderiv ℝ F (pt x) (project (pt x) u) + (pt x ⬝ᵥ u) • F (pt x) := by
  have h₁ := (radius_smooth (n := n) (shell_ne (shell_pt x))).differentiableAt hn
  have h₂ := (radial_smooth (shell_ne (shell_pt x))).differentiableAt one_ne_zero
  have h₃ : DifferentiableAt ℝ F (radial (pt x)) := by
    rw [radial_pt]
    exact (hF x).differentiableAt hn
  rw [show cone F = (fun p => radius p • (F ∘ radial) p) from rfl,
    fderiv_fun_smul h₁ (h₃.comp _ h₂),fderiv_comp _ h₃ h₂]
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,fderiv_radial_pt,radius_pt,one_smul,
    Function.comp_apply,radial_pt,radius_deriv]

include hp

lemma cone_det (x : Sph) : 0 < (fderiv ℝ (cone F) (pt x)).det := by
  obtain ⟨u,v,h⟩ := frame_at (pt_dot_self x)
  have hu : pt x ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h.hux
  have hv : pt x ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans h.hvx
  rw [Bondi.AngularMeasure.determinant_frame _ h]
  simp only [cone_deriv hF hn,project_eq hu,project_eq hv,hu,hv,pt_dot_self,project_self,
    map_zero,zero_smul,one_smul,add_zero,zero_add]
  exact hp x u v h

lemma cone_invertible (x : Sph) :
    ∃ e : V3 ≃L[ℝ] V3, HasFDerivAt (cone F) (e : V3 →L[ℝ] V3) (pt x) := by
  let A := fderiv ℝ (cone F) (pt x)
  have hi : A.toLinearMap.ker = ⊥ := by
    by_contra h
    exact (cone_det hF hn hp x).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  have hu : Injective A := LinearMap.ker_eq_bot.mp hi
  have hs := LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hu)
  exact ⟨ContinuousLinearEquiv.ofBijective A hi hs,
    ((cone_smooth hF x).differentiableAt hn).hasFDerivAt⟩

lemma cone_local (x : Sph) :
    ∃ e : OpenPartialHomeomorph V3 V3, pt x ∈ e.source ∧ cone F = e := by
  obtain ⟨e,he⟩ := cone_invertible hF hn hp x
  have h := cone_smooth hF x
  exact ⟨h.toOpenPartialHomeomorph _ he hn,h.mem_toOpenPartialHomeomorph_source he hn,rfl⟩

end Spherical

end NullPenrose.Uniformization.Sky
