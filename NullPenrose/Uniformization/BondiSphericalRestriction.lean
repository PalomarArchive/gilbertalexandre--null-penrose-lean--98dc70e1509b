module

public import NullPenrose.Uniformization.BondiSphericalCone

/-!
# Restriction of a radius-preserving local diffeomorphism

Neighborhood images under the homogeneous extension meet the unit
sphere in images of spherical neighborhoods. Together with local
injectivity this gives a local homeomorphism of the two-sphere.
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

variable {F : V3 → V3} {n : ℕ∞} (hu : ∀ x : Sph, F (pt x) ⬝ᵥ F (pt x) = 1)
    (hF : ∀ x : Sph, ContDiffAt ℝ n F (pt x))
    (hn : (n : WithTop ℕ∞) ≠ 0) (hp : Positive F)

def skyMap (hu : ∀ x : Sph, F (pt x) ⬝ᵥ F (pt x) = 1) (x : Sph) :=
  (point_of_unit (hu x)).choose

lemma skyMap_pt (x : Sph) : pt (skyMap hu x) = F (pt x) :=
  (point_of_unit (hu x)).choose_spec

include hu

lemma radius_cone (p : V3) : radius (cone F p) = radius p := by
  have he : F (radial p) = pt (skyMap hu (pole p)) := (skyMap_pt hu _).symm
  rw [cone,he,radius,map_smul,norm_smul,lift_pt,norm_sph,mul_one,
    Real.norm_of_nonneg (show 0 ≤ radius p from norm_nonneg _)]

include hF

lemma continuous_skyMap : Continuous (skyMap hu) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc := lift.continuous.continuousAt.comp
    ((hF x).continuousAt.comp continuous_pt.continuousAt)
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_
  have he : Subtype.val ∘ skyMap hu = lift ∘ F ∘ pt := by
    funext y
    change (skyMap hu y : Fit.E3) = lift (F (pt y))
    rw [← skyMap_pt hu,lift_pt]
  rw [he]
  exact hc

include hn hp

lemma open_skyMap : IsOpenMap (skyMap hu) := by
  refine IsOpenMap.of_nhds_le ?_
  intro x U hU
  change (skyMap hu ⁻¹' U) ∈ 𝓝 x at hU
  have ht : pole ⁻¹' (skyMap hu ⁻¹' U) ∈ 𝓝 (pt x) :=
    (pole_cont (shell_ne (shell_pt x))).preimage_mem_nhds (by rwa [pole_pt])
  obtain ⟨e,hx,he⟩ := cone_local hF hn hp x
  have hi := e.image_mem_nhds hx ht
  rw [← he,cone_pt,← skyMap_pt hu] at hi
  refine mem_of_superset (continuous_pt.continuousAt.preimage_mem_nhds hi) ?_
  rintro y ⟨v,hv,he⟩
  have hm : radius v = 1 := by rw [← radius_cone hu,he,radius_pt]
  have hk : skyMap hu (pole v) = y := by
    apply sph_ext
    rw [skyMap_pt,← show radial v = pt (pole v) from rfl]
    rw [cone,hm,one_smul] at he
    exact he
  exact hk ▸ (show skyMap hu (pole v) ∈ U from hv)

theorem local_skyMap : IsLocalHomeomorph (skyMap hu) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  obtain ⟨e,hx,he⟩ := cone_local hF hn hp x
  let U := pt ⁻¹' e.source
  have ho : IsOpen U := e.open_source.preimage continuous_pt
  refine ⟨U,ho.mem_nhds hx,IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_skyMap hu hF).comp continuous_subtype_val) ?_
    ((open_skyMap hu hF hn hp).domRestrict ho)⟩
  intro a b hab
  refine Subtype.ext (sph_ext (e.injOn a.property b.property ?_))
  rw [← he,cone_pt,cone_pt,← skyMap_pt hu,← skyMap_pt hu]
  exact congrArg pt hab

def skyHomeomorph (hF : ∀ x : Sph, ContDiffAt ℝ n F (pt x))
    (hn : (n : WithTop ℕ∞) ≠ 0) (hp : Positive F) : Sph ≃ₜ Sph :=
  (Equiv.ofBijective (skyMap hu) (bijective (local_skyMap hu hF hn hp))).toHomeomorphOfContinuousOpen
    (continuous_skyMap hu hF) (open_skyMap hu hF hn hp)

lemma homeomorph_pt (x : Sph) : pt (skyHomeomorph hu hF hn hp x) = F (pt x) :=
  skyMap_pt hu x

lemma cone_injective : Injective (cone F) := by
  intro u v h
  have he := congrArg radius h
  rw [radius_cone hu,radius_cone hu] at he
  rw [cone,cone,he] at h
  have hi : radius u • radial u = radius v • radial v := by
    rw [he]
    by_cases hv : radius v = 0
    · simp [hv]
    have hl : F (radial u) = F (radial v) := smul_right_injective V3 hv h
    have hh := (skyHomeomorph hu hF hn hp).injective
      (show skyHomeomorph hu hF hn hp (pole u) = skyHomeomorph hu hF hn hp (pole v) by
        apply sph_ext
        rw [homeomorph_pt,homeomorph_pt]
        exact hl)
    rw [radial,radial,hh]
  simpa only [radius,length_radial] using hi

end Spherical

end NullPenrose.Uniformization.Sky
