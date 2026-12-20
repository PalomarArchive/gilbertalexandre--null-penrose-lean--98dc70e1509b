module

public import NullPenrose.Uniformization.FGGeodesicGauss

/-!
# Smooth inverse of the projected light rays

The map from affine parameter and initial labels to defining function
and angular position has identity derivative at every boundary point.
Compactness gives a common inverse on a two-sided neighborhood of the
boundary sphere.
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

open Matrix

namespace Geodesic

abbrev projected : Cyl →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ ℝ X).prod
    ((ContinuousLinearMap.snd ℝ ℝ V3).comp (ContinuousLinearMap.snd ℝ ℝ X))

abbrev time : Cyl →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ V3).comp (ContinuousLinearMap.snd ℝ ℝ X)

namespace Rays
variable {A : Data} {σ : ℝ} (G : Rays A σ)

def plan (p : X) := projected (G.point p)

lemma plan_zero (y : V3) : G.plan (0,y) = (0,y) := by
  rw [plan,G.point_zero]
  rfl

lemma plan_smooth (x : Sph) : ContDiffAt ℝ ∞ G.plan (wall x) :=
  projected.contDiff.contDiffAt.comp (wall x) (G.point_smooth x)

lemma plan_derivative (p : X) :
    HasFDerivAt G.plan (projected.comp (fderiv ℝ G.point p)) p :=
  projected.hasFDerivAt.comp p (G.point_diff _).hasFDerivAt

lemma plan_wall (x : Sph) : HasFDerivAt G.plan (ContinuousLinearMap.id ℝ X) (wall x) := by
  refine (G.plan_derivative (wall x)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro b
  rw [ContinuousLinearMap.comp_apply,G.point_wall_derivative]
  rfl

structure Coordinates where
  inv : X → X
  fixed : ∀ x, inv (wall x) = wall x
  smooth : ∀ x, ContDiffAt ℝ ∞ inv (wall x)
  left : ∀ x, ∀ᶠ p in 𝓝 (wall x), inv (G.plan p) = p
  right : ∀ x, ∀ᶠ p in 𝓝 (wall x), G.plan (inv p) = p

theorem coordinates : Nonempty G.Coordinates := by
  have hc : Continuous wall := continuous_const.prodMk continuous_pt
  obtain ⟨f,h⟩ := Flow.inverse_near (isCompact_range hc) (p := G.plan)
    (by rintro _ ⟨x,rfl⟩; exact G.plan_smooth x)
    (by rintro _ ⟨x,rfl⟩; exact G.plan_zero _)
    (by rintro _ ⟨x,rfl⟩; exact G.plan_wall x)
  have hh (x : Sph) := h (wall x) ⟨x,rfl⟩
  exact ⟨f,fun x => (hh x).1,fun x => (hh x).2.1,
    fun x => (hh x).2.2.1,fun x => (hh x).2.2.2⟩

namespace Coordinates

variable {G} (C : G.Coordinates)

lemma tends (x : Sph) : Tendsto C.inv (𝓝 (wall x)) (𝓝 (wall x)) :=
  by simpa only [C.fixed] using (C.smooth x).continuousAt.tendsto

lemma diff (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), DifferentiableAt ℝ C.inv p := by
  filter_upwards [((C.smooth x).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually
    (by simp)] with p hp
  exact hp.differentiableAt (by norm_num)

lemma plan_inv (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b, projected (G.variation (C.inv p) (fderiv ℝ C.inv p b)) = b := by
  filter_upwards [C.diff x,(C.right x).eventually_nhds] with p h hq b
  have he : G.plan ∘ C.inv =ᶠ[𝓝 p] id := hq
  have hd := ((G.plan_derivative _).comp p h.hasFDerivAt).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun hd b

lemma inv_plan (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b,
      fderiv ℝ C.inv p (projected (G.variation (C.inv p) b)) = b := by
  filter_upwards [C.diff x,C.right x,(C.tends x).eventually (C.left x).eventually_nhds]
    with p h hq hl b
  have he : C.inv ∘ G.plan =ᶠ[𝓝 (C.inv p)] id := hl
  have hh : HasFDerivAt C.inv (fderiv ℝ C.inv p) (G.plan (C.inv p)) := by
    rw [hq]
    exact h.hasFDerivAt
  have hd := (hh.comp (C.inv p) (G.plan_derivative _)).unique
    ((hasFDerivAt_id (C.inv p)).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun hd b

lemma inv_derivative (x : Sph) (b : X) : fderiv ℝ C.inv (wall x) b = b := by
  have h := (C.inv_plan x).self_of_nhds b
  rw [C.fixed x,variation,G.point_wall_derivative] at h
  exact h

lemma radius (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), radiusSq (C.inv p) = radiusSq p := by
  filter_upwards [C.right x,(C.tends x).eventually (G.radial_position x)] with p h hr
  have hh := congrArg radiusSq h
  exact hr.symm.trans hh

lemma tangent (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b, (C.inv p).2 ⬝ᵥ (fderiv ℝ C.inv p b).2 = p.2 ⬝ᵥ b.2 := by
  filter_upwards [C.right x,C.plan_inv x,(C.tends x).eventually (G.radial_variation x)]
    with p h hd hr b
  apply (hr _).symm.trans
  have hh := congrArg₂ (fun p b : X => p.2 ⬝ᵥ b.2) h (hd b)
  exact hh

end Coordinates
end Rays
end Geodesic

end NullPenrose.Uniformization.FG
end
