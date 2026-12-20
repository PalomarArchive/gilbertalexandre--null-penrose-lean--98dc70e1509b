module

public import NullPenrose.Restart.StereoTensorSmooth

/-!
# Coordinate components of intrinsic tensors

The matrix assigned by a local PDE solution is recovered by evaluating
the assembled covariant tensor on differentials of the inverse charts.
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

open RadialChart (Mat Index)
open Einstein

variable {w : Bool → Slice → Value} {U : TopologicalSpace.Opens World} {ν : ℝ}


def vector (i : Bool) (p : Coord) (k : Index) : TangentSpace Model ((chart i).symm p) :=
  frame i ((chart i).symm p) (Pi.single k 1)

theorem vector_eq (i : Bool) (p : Coord) (k : Index) :
    vector i p k = mfderiv Model Model (chart i).symm p (Pi.single k 1 : Coord) := by
  rw [vector,frame_derivative]
  rfl

def matrix (g : Tensor) (i : Bool) (p : Coord) : Mat :=
  Matrix.of fun k l => g ((chart i).symm p) (vector i p k) (vector i p l)

def components (a : OneForm) (i : Bool) (p : Coord) : Coord :=
  fun k => a ((chart i).symm p) (vector i p k)

theorem matrix_at {g : Bool → Coord → Mat}
    (hg : ∀ j, p ∈ Stereo.Global.domain i j → g i p = pullMetric (Φ i j) (g j) p) :
    matrix (assemble g) i p = g i p := by
  have hx := chart_source i p
  have ht := jac_at hx (at_index _)
  have he : g i (chart i ((chart i).symm p)) =
      pullMetric (Φ i (index ((chart i).symm p))) (g (index ((chart i).symm p)))
        (chart i ((chart i).symm p)) := by
    rw [preimage] at ht ⊢
    exact hg _ ht
  ext k l
  rw [matrix,Matrix.of_apply,vector,vector,assemble_in_frame hx he,bilinear_apply,
    preimage,pair_single]

theorem components_at {a : Bool → Coord → Coord}
    (ha : ∀ j, p ∈ Stereo.Global.domain i j → a i p = Rechart.pullOne (Φ i j) (a j) p) :
    components (assembleOne a) i p = a i p := by
  have hx := chart_source i p
  have ht := jac_at hx (at_index _)
  have he : a i (chart i ((chart i).symm p)) =
      Rechart.pullOne (Φ i (index ((chart i).symm p))) (a (index ((chart i).symm p)))
        (chart i ((chart i).symm p)) := by
    rw [preimage] at ht ⊢
    exact ha _ ht
  funext k
  rw [components,vector,assembleOne_in_frame hx he,preimage]
  change a i p ⬝ᵥ Pi.single k 1 = a i p k
  rw [dotProduct_single,mul_one]

theorem smooth_assembled {g : Bool → Coord → Mat}
    (hx : x ∈ U)
    (hg : Gauge.SmoothAt (g (index x)) (chart (index x) x))
    (ht : ∀ i j, ∀ p : Coord, (chart i).symm p ∈ U → p ∈ Stereo.Global.domain i j →
      g i p = pullMetric (Φ i j) (g j) p) : smoothTensor (assemble g) x := by
  apply tensor_of_local hg
  filter_upwards [U.isOpen.eventually_mem hx,
    (chart (index x)).open_source.eventually_mem (at_index x)] with y hy hs
  apply assemble_in_frame hs
  apply ht
  · rwa [(chart (index x)).left_inv hs]
  exact jac_at hs (at_index _)

theorem smooth_assembledOne {a : Bool → Coord → Coord}
    (hx : x ∈ U)
    (ha : ContDiffAt ℝ ∞ (a (index x)) (chart (index x) x))
    (ht : ∀ i j, ∀ p : Coord, (chart i).symm p ∈ U → p ∈ Stereo.Global.domain i j →
      a i p = Rechart.pullOne (Φ i j) (a j) p) : smoothOne (assembleOne a) x := by
  apply one_of_local ha
  filter_upwards [U.isOpen.eventually_mem hx,
    (chart (index x)).open_source.eventually_mem (at_index x)] with y hy hs
  apply assembleOne_in_frame hs
  apply ht
  · rwa [(chart (index x)).left_inv hs]
  exact jac_at hs (at_index _)

end World
end NullPenrose.Characteristic.Goursat.Chart.Stereo
