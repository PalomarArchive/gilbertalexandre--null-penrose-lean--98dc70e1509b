module

public import NullPenrose.Restart.StereoManifold

/-!
# Coordinate bases of the spacetime tangent bundle

Each frame is the differential of the inverse chart and the coordinate
change on vectors is the Jacobian already used to compare metrics.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN Matrix
open Pulse.Development
open scoped Manifold ContDiff Matrix.Norms.Operator
open Bundle Set Filter Topology
open NullPenrose.Curvature (jacMat pullMetric)

namespace World

variable {x y : World} {i j : Bool} {p : Coord}

/-- The coordinate basis at a point, as a linear map from the model
vector space into the intrinsic tangent space. -/
def frame (i : Bool) (x : World) : Coord →L[ℝ] TangentSpace Model x :=
  fderiv ℝ (Φ i (index x)) (chart i x)

theorem jac_at (hx : x ∈ (chart i).source) (hy : x ∈ (chart j).source) :
    chart i x ∈ Stereo.Global.domain i j := by
  rw [← domain,(chart i).left_inv hx]
  exact hy

theorem chart_change (hx : x ∈ (chart i).source) : Φ i j (chart i x) = chart j x := by
  rw [← transition,(chart i).left_inv hx]

theorem frame_apply (hx : x ∈ (chart i).source) (v : Coord) :
    frame i x v = (jacMat (Φ i (index x)) (chart i x) *ᵥ v : Coord) := by
  exact (Stereo.Global.jacobian (jac_at hx (at_index x)) v).symm

theorem frame_eq_trivialization (hx : x ∈ (chartAt Coord y).source) :
    frame (index y) x = (trivializationAt Coord (TangentSpace Model) y).symmL ℝ x := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx,tangentBundleCore_coordChange_achart]
  change _ = fderivWithin ℝ (Φ (index y) (index x)) (range id) (chart (index y) x)
  rw [range_id,fderivWithin_univ]
  rfl

theorem frame_derivative (i : Bool) (p : Coord) :
    frame i ((chart i).symm p) =
      mfderiv Model Model (chart i).symm p := by
  have hd := mdifferentiableAt_atlas_symm (I := Model) (chart_mem i) (show p ∈ (chart i).target from mem_univ _)
  rw [MDifferentiableAt.mfderiv_abuse hd]
  change fderiv ℝ (Φ i (index ((chart i).symm p))) (chart i ((chart i).symm p)) =
    fderivWithin ℝ (Φ i (index ((chart i).symm p))) (range id) p
  rw [preimage,range_id,fderivWithin_univ]

theorem smooth_chart (hx : x ∈ (chart i).source) :
    ContMDiffAt Model Model ∞ (chart i) x :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem i)) hx

theorem smooth_event (i : Bool) : ContMDiff Model Model ∞ (chart i).symm :=
  fun _ => contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (chart_mem i)) (mem_univ _)

theorem unit_jac (hx : x ∈ (chart i).source) (hy : x ∈ (chart j).source) :
    IsUnit (jacMat (Φ i j) (chart i x)) := by
  have h := jac_at hx hy
  simpa only [to_from] using Stereo.Global.jac_unit (q := fromChart (chart i x))
    (show (fromChart (chart i x)).2.2 ∈ Stereo.Global.overlap i j from h)

theorem frame_bijective (hx : x ∈ (chart i).source) : Function.Bijective (frame i x) := by
  have hi : Function.Injective (frame i x) := by
    intro v u he
    rw [frame_apply hx,frame_apply hx] at he
    exact mulVec_injective_of_isUnit (unit_jac hx (at_index x)) he
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := ((frame i x).toLinearMap : Coord →ₗ[ℝ] Coord))).mp hi⟩

theorem frame_base (x : World) (v : Coord) : frame (index x) x v = v := by
  change fderiv ℝ (Φ (index x) (index x)) (chart (index x) x) v = v
  rw [Stereo.Global.self_Φ,fderiv_id]
  rfl

end World
end NullPenrose.Characteristic.Goursat.Chart.Stereo
