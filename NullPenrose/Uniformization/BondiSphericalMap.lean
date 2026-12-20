module

public import NullPenrose.Uniformization.BondiSphericalRestriction

/-!
# Global spherical diffeomorphisms from a positive tangent Jacobian

The homogeneous extension is injective once its spherical restriction
is a homeomorphism. Its inverse is smooth near each unit vector.
Composing with radial normalization and an annular cutoff provides a
global ambient inverse extension of the required differentiability.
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

def inverseExtension (F : V3 → V3) (y : V3) :=
  taper y • invFun (cone F) (radial y)

variable {F : V3 → V3} {n : ℕ∞}
    (hu : ∀ x : Sph, F (pt x) ⬝ᵥ F (pt x) = 1)
    (hF : ∀ x : Sph, ContDiffAt ℝ n F (pt x))
    (hn : (n : WithTop ℕ∞) ≠ 0) (hp : Positive F)

include hu hF hn hp

lemma inverse_on_sky (y : Sph) : ContDiffAt ℝ n (invFun (cone F)) (pt y) := by
  let x := (skyHomeomorph hu hF hn hp).symm y
  have he : cone F (pt x) = pt y := by
    rw [cone_pt,← homeomorph_pt hu hF hn hp]
    exact congrArg pt ((skyHomeomorph hu hF hn hp).apply_symm_apply y)
  obtain ⟨e,h⟩ := cone_invertible hF hn hp x
  have hc := cone_smooth hF x
  rw [← he]
  refine (hc.to_localInverse h hn).congr_of_eventuallyEq ?_
  have hi := leftInverse_invFun (cone_injective hu hF hn hp)
  filter_upwards [(hc.hasStrictFDerivAt h hn).eventually_right_inverse] with z hz
  exact (congrArg (invFun (cone F)) hz.symm).trans (hi _)

lemma inverse_smooth : ContDiff ℝ n (inverseExtension F) := by
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  by_cases hy : y ∈ shell
  · exact (taper_smooth n).contDiffAt.smul ((inverse_on_sky hu hF hn hp (pole y)).comp
      y (f := radial) (radial_regular (shell_ne hy)))
  refine (contDiffAt_const (c := (0:V3))).congr_of_eventuallyEq ?_
  filter_upwards [taper_off hy] with z hz
  rw [inverseExtension,hz,zero_smul]

lemma inverse_pt (y : Sph) :
    pt ((skyHomeomorph hu hF hn hp).symm y) = inverseExtension F (pt y) := by
  rw [inverseExtension,taper_pt,one_smul,radial_pt]
  have he : cone F (pt ((skyHomeomorph hu hF hn hp).symm y)) = pt y := by
    rw [cone_pt,← homeomorph_pt hu hF hn hp,Homeomorph.apply_symm_apply]
  exact ((leftInverse_invFun (cone_injective hu hF hn hp) _).symm.trans
    (congrArg (invFun (cone F)) he))

end Spherical

open Spherical

theorem positive_diffeo_of_positive_order {F : V3 → V3} {n : ℕ∞}
    (hn : (n : WithTop ℕ∞) ≠ 0)
    (hF : ∀ x : Sph, ContDiffAt ℝ n F (pt x))
    (hu : ∀ x : Sph, F (pt x) ⬝ᵥ F (pt x) = 1) (hp : Positive F) :
    PositiveDiffeo F n :=
  ⟨hF,hp,skyHomeomorph hu hF hn hp,inverseExtension F,
    inverse_smooth hu hF hn hp,homeomorph_pt hu hF hn hp,inverse_pt hu hF hn hp⟩

theorem positive_diffeo_of_positive {F : V3 → V3}
    (hF : ∀ x : Sph, ContDiffAt ℝ 1 F (pt x))
    (hu : ∀ x : Sph, F (pt x) ⬝ᵥ F (pt x) = 1) (hp : Positive F) :
    PositiveDiffeo F :=
  positive_diffeo_of_positive_order (n := 1) (by simp) hF hu hp

end NullPenrose.Uniformization.Sky
