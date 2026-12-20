module

public import NullPenrose.Uniformization.FGGeodesicInverse

/-!
# The graph swept out by boundary null normals

The graph agrees with the congruence to first order on a common open
neighborhood. Its tangent hyperplanes contain the null velocity and are
orthogonal to it by the Gauss lemma.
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

namespace Rays.Coordinates

variable {A : Data} {σ : ℝ} {G : Rays A σ} (C : G.Coordinates)

def arrival : Scalar := time ∘ G.point ∘ C.inv

lemma regular : Regular C.arrival := by
  intro x
  have h := G.point_smooth x
  have h' : ContDiffAt ℝ ∞ G.point (C.inv (wall x)) := by rwa [C.fixed]
  exact time.contDiff.contDiffAt.comp (wall x) (h'.comp (wall x) (C.smooth x))

lemma initial (x : Sph) : C.arrival (wall x) = A.t₀ := by
  rw [arrival,Function.comp_apply,Function.comp_apply,C.fixed]
  change time (G.point (0,pt x)) = _
  rw [G.point_zero]
  rfl

def data : Data := { A with φ := C.arrival, graph := C.regular, arrival := C.initial }

lemma graph_eq (x : Sph) :
    C.data.atGraph =ᶠ[𝓝 (wall x)] G.point ∘ C.inv := by
  filter_upwards [C.right x] with p hp
  exact Prod.ext (congrArg Prod.fst hp).symm (Prod.ext rfl (congrArg Prod.snd hp).symm)

lemma initial_derivative (x : Sph) (b : X) : fderiv ℝ C.arrival (wall x) b = σ * b.1 := by
  have hc := (C.smooth x).differentiableAt (by simp)
  have hh := (G.point_diff (C.inv (wall x))).hasFDerivAt.comp (wall x) hc.hasFDerivAt
  have hd := (time.hasFDerivAt.comp (wall x) hh).fderiv
  rw [arrival,hd]
  change time (fderiv ℝ G.point (C.inv (wall x)) (fderiv ℝ C.inv (wall x) b)) = _
  rw [C.inv_derivative,C.fixed,G.point_wall_derivative]
  rfl

lemma arrival_rate (x : Sph) : dz C.data.φ (wall x) = σ := by
  change fderiv ℝ C.arrival (wall x) ((1,0) : X) = _
  rw [C.initial_derivative]
  exact mul_one _

lemma graph_derivative (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b,
      fderiv ℝ C.data.atGraph p b = G.variation (C.inv p) (fderiv ℝ C.inv p b) := by
  filter_upwards [C.diff x,(C.graph_eq x).eventuallyEq_nhds] with p hp he b
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun
    ((G.point_diff (C.inv p)).hasFDerivAt.comp p hp.hasFDerivAt).fderiv b

def direction (p : X) := projected (G.speed (C.inv p))

lemma direction_wall (x : Sph) : C.direction (wall x) = (1,0) := by
  rw [direction,C.fixed]
  change projected (G.speed (0,pt x)) = _
  rw [G.speed_zero]
  rfl

lemma increasing (x : Sph) : ∀ᶠ p in 𝓝 (wall x), 0 < (C.direction p).1 := by
  have hc : ContinuousAt C.direction (wall x) :=
    projected.continuous.continuousAt.comp
      ((G.speed_diff _).continuousAt.comp (C.smooth x).continuousAt)
  have hp : 0 < (C.direction (wall x)).1 := by rw [C.direction_wall]; exact one_pos
  exact hc.fst.eventually (lt_mem_nhds hp)

lemma direction_back (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), fderiv ℝ C.inv p (C.direction p) = (1,0) := by
  filter_upwards [C.inv_plan x,(C.tends x).eventually (G.point_prime x)] with p hp he
  have h := hp (1,0)
  rwa [variation,he] at h

lemma direction_tangent (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), p.2 ⬝ᵥ (C.direction p).2 = 0 := by
  filter_upwards [C.tangent x,C.direction_back x] with p hp hd
  rw [← hp,hd]
  exact dotProduct_zero _

lemma graph_velocity (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), fderiv ℝ C.data.atGraph p (C.direction p) = G.speed (C.inv p) := by
  filter_upwards [C.graph_derivative x,C.direction_back x,
    (C.tends x).eventually (G.point_prime x)] with p hp hd he
  rw [hp,hd,variation,he]

lemma orthogonal (hσ : σ^2 = 1) (x : Sph) :
    ∀ᶠ p in 𝓝 (wall x), ∀ b : X, p.2 ⬝ᵥ b.2 = 0 →
      form A (C.data.atGraph p) (fderiv ℝ C.data.atGraph p b)
        (fderiv ℝ C.data.atGraph p (C.direction p)) = 0 := by
  filter_upwards [C.graph_eq x,C.graph_derivative x,C.graph_velocity x,C.tangent x,
    (C.tends x).eventually (G.gauss hσ x)] with p he hd hv ht hg b hb
  rw [he,Function.comp_apply,hv,hd]
  exact hg _ ((ht b).trans hb)

theorem null (hσ : σ^2 = 1) : C.data.IsNull := by
  apply C.data.null_iff_physical.mpr
  have h : ∀ᶠ p in collar, ∀ v w, C.data.metric (C.data.atGraph p) v w =
      form A (C.data.atGraph p) v w :=
    forall_sky fun z x v w => (on_sphere A z _ x v w).symm
  filter_upwards [collar_of_near C.increasing,collar_of_near C.direction_tangent,
    collar_of_near (C.orthogonal hσ),h] with p hp ht ho he
  refine ⟨C.direction p,fun hz => hp.ne' (congrArg Prod.fst hz),ht,fun v hv => ?_⟩
  rw [Data.physical,he,ho v hv,mul_zero]

end Rays.Coordinates
end Geodesic

end NullPenrose.Uniformization.FG
end
