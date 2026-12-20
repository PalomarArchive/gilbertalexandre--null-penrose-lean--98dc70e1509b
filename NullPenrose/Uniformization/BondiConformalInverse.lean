module

public import NullPenrose.Uniformization.BondiConformalSky
public import NullPenrose.Uniformization.BondiSphericalMap

/-!
# Smooth inverse of a conformal sky map

The homogeneous extension preserves the radius. Its kernel is
therefore tangential, where conformality makes the differential
injective. Local inversion supplies a smooth inverse on the sphere
regardless of the orientation of the comparison coordinates.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace NullPenrose.Uniformization.Global

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace ComplexConjugate
open Complex
open CK.Chart (point point_unit)

namespace ConformalSky.Similarity

open Sky.Spherical

variable {F : V3 → V3} (h : Similarity F)

include h

lemma regular_cone (k : ℕ) (x : Sph) : ContDiffAt ℝ k (cone F) (pt x) := by
  let G := ambient (fun y => F (pt y))
  have he : cone F = cone G := by
    funext y
    change radius y • F (pt (CK.pole y)) = radius y • G (pt (CK.pole y))
    rw [show G (pt (CK.pole y)) = F (pt (CK.pole y)) from ambient_pt _ _]
  rw [he]
  exact cone_smooth (n := k) (fun y => (h.representative k).contDiffAt) x

lemma kernel (x : Sph) (u : V3) (hu : fderiv ℝ (cone F) (pt x) u = 0) : u = 0 := by
  have hc := (h.regular_cone 1 x).differentiableAt (by simp)
  have he : radius ∘ cone F = radius :=
    funext (radius_cone (fun y => h.unit _ (pt_dot_self y)))
  have hd : DifferentiableAt ℝ radius (cone F (pt x)) := by
    rw [cone_pt]
    obtain ⟨y,hy⟩ := Sky.point_of_unit (h.unit _ (pt_dot_self x))
    rw [← hy]
    exact (radius_smooth (n := 1) (shell_ne (shell_pt y))).differentiableAt (by simp)
  have ht := congrArg (fun G => fderiv ℝ G (pt x) u) he
  rw [fderiv_comp _ hd hc,ContinuousLinearMap.comp_apply,hu,map_zero,radius_deriv] at ht
  rw [cone_deriv (n := 1) (fun y => h.regular _ (pt_dot_self y)) (by simp),
    project_eq ht.symm,← ht,zero_smul,add_zero] at hu
  obtain ⟨c,hc',hh⟩ := h.metric _ (pt_dot_self x)
  have h₀ : u ⬝ᵥ pt x = 0 := (dotProduct_comm _ _).trans ht.symm
  have h₁ := hh u u h₀ h₀
  rw [hu,map_zero,dotProduct_zero] at h₁
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left hc'.ne')

lemma invertible (x : Sph) :
    ∃ e : V3 ≃L[ℝ] V3, HasFDerivAt (cone F) (e : V3 →L[ℝ] V3) (pt x) := by
  let L := fderiv ℝ (cone F) (pt x)
  have hk : L.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr (h.kernel x)
  have hi : Injective L := LinearMap.ker_eq_bot.mp hk
  have hs := LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hi)
  exact ⟨ContinuousLinearEquiv.ofBijective L hk hs,
    ((h.regular_cone 1 x).differentiableAt (by simp)).hasFDerivAt⟩

variable (hb : BijOn F S2 S2)
include hb

lemma injective_cone : Injective (cone F) := by
  have hr := radius_cone (fun y => h.unit _ (pt_dot_self y))
  intro u v he
  have hh := congrArg radius he
  rw [hr,hr] at hh
  rw [cone,cone,hh] at he
  have hu : radius u • CK.radial u = radius v • CK.radial v := by
    rw [hh]
    by_cases hv : radius v = 0
    · simp [hv]
    have hm : CK.radial u = CK.radial v :=
      hb.injOn (pt_dot_self (CK.pole u)) (pt_dot_self (CK.pole v))
        (smul_right_injective V3 hv he)
    rw [hm]
  simpa only [radius,Sky.length_radial] using hu

lemma inverse_at (k : ℕ) (hk : 1 ≤ k) (y : Sph) :
    ContDiffAt ℝ k (invFun (cone F)) (pt y) := by
  obtain ⟨p,hp,hq⟩ := hb.surjOn (show pt y ∈ S2 from pt_dot_self y)
  obtain ⟨x,rfl⟩ := Sky.point_of_unit hp
  have he : cone F (pt x) = pt y := (cone_pt _ _).trans hq
  obtain ⟨e,hd⟩ := h.invertible x
  have hc := h.regular_cone k x
  have hn : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hk
  rw [← he]
  refine (hc.to_localInverse hd hn).congr_of_eventuallyEq ?_
  have hi := leftInverse_invFun (h.injective_cone hb)
  filter_upwards [(hc.hasStrictFDerivAt hd hn).eventually_right_inverse] with z hz
  exact (congrArg (invFun (cone F)) hz.symm).trans (hi _)

lemma inverse_smooth {k : ℕ} (hk : 1 ≤ k) : ContDiff ℝ k (inverseExtension F) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ shell
  · exact (Sky.taper_smooth k).contDiffAt.smul
      ((h.inverse_at hb k hk (CK.pole y)).comp y (f := CK.radial)
        (radial_regular (n := k) (shell_ne hy)))
  refine (contDiffAt_const (c := (0:V3))).congr_of_eventuallyEq ?_
  filter_upwards [Sky.taper_off hy] with z hz
  rw [inverseExtension,hz,zero_smul]

lemma inverse_left : LeftInvOn (inverseExtension F) F S2 := by
  intro p hp
  obtain ⟨x,rfl⟩ := Sky.point_of_unit hp
  obtain ⟨y,hy⟩ := Sky.point_of_unit (h.unit _ (pt_dot_self x))
  have hi := leftInverse_invFun (h.injective_cone hb) (pt x)
  rw [cone_pt,← hy] at hi
  rw [← hy,inverseExtension,Sky.taper_pt,one_smul,radial_pt,hi]

lemma inverse_bijective : BijOn (inverseExtension F) S2 S2 := by
  have hl := h.inverse_left hb
  refine ⟨?_,?_,hl.surjOn hb.mapsTo⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := hb.surjOn hu
    rwa [hl hx]
  intro u hu v hv he
  obtain ⟨x,hx,rfl⟩ := hb.surjOn hu
  obtain ⟨y,hy,rfl⟩ := hb.surjOn hv
  rw [hl hx,hl hy] at he
  exact congrArg F he

end ConformalSky.Similarity

end NullPenrose.Uniformization.Global
end
