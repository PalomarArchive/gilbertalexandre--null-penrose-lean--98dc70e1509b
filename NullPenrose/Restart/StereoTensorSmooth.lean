module

public import NullPenrose.Restart.StereoTensorModel

/-!
# Smooth tensor fields on the product spacetime

Smoothness means manifold smoothness of the section of the appropriate
bundle of continuous linear maps. Its local representative is obtained
by evaluating on the two moving coordinate vectors.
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

open RadialChart (Mat Index pair)

abbrev smoothOne (a : OneForm) (x : World) : Prop :=
  ContMDiffAt Model (Model.prod 𝓘(ℝ,Covector)) ∞
    (fun y => TotalSpace.mk' Covector y (a y)) x

abbrev smoothTensor (g : Tensor) (x : World) : Prop :=
  ContMDiffAt Model (Model.prod 𝓘(ℝ,Bilinear)) ∞
    (fun y => TotalSpace.mk' Bilinear y (g y)) x

theorem one_local (a : OneForm) (h : y ∈ (chartAt Coord x).source) (v : Coord) :
    ((trivializationAt Covector (fun z : World => TangentSpace Model z →L[ℝ] ℝ) x)
      ⟨y,a y⟩).2 v = a y (frame (index x) y v) := by
  rw [frame_eq_trivialization h]
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates]

theorem tensor_local (g : Tensor) (h : y ∈ (chartAt Coord x).source) (v u : Coord) :
    ((trivializationAt Bilinear
      (fun z : World => TangentSpace Model z →L[ℝ] TangentSpace Model z →L[ℝ] ℝ) x)
        ⟨y,g y⟩).2 v u = g y (frame (index x) y v) (frame (index x) y u) := by
  rw [frame_eq_trivialization h]
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates]
  rw [Trivialization.linearMapAt_apply]
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,h]

theorem one_of_local {a : OneForm} {A : Coord → Coord}
    (ha : ContDiffAt ℝ ∞ A (chart (index x) x))
    (he : ∀ᶠ y in 𝓝 x, ∀ v : Coord,
      a y (frame (index x) y v) = dual (A (chart (index x) y)) v) : smoothOne a x := by
  rw [smoothOne,contMDiffAt_section_iff]
  apply ((dual_smooth ha).contMDiffAt.comp x (smooth_chart (at_index x))).congr_of_eventuallyEq
  filter_upwards [he,(chart (index x)).open_source.eventually_mem (at_index x)] with y hy hc
  ext v
  exact (one_local a (x := x) hc v).trans (hy v)

theorem tensor_of_local {g : Tensor} {A : Coord → Mat}
    (ha : Gauge.SmoothAt A (chart (index x) x))
    (he : ∀ᶠ y in 𝓝 x, ∀ v u : Coord,
      g y (frame (index x) y v) (frame (index x) y u) =
        bilinear (A (chart (index x) y)) v u) : smoothTensor g x := by
  rw [smoothTensor,contMDiffAt_section_iff]
  apply ((bilinear_smooth ha).contMDiffAt.comp x (smooth_chart (at_index x))).congr_of_eventuallyEq
  filter_upwards [he,(chart (index x)).open_source.eventually_mem (at_index x)] with y hy hc
  ext v u
  exact (tensor_local g (x := x) hc v u).trans (hy v u)

end World
end NullPenrose.Characteristic.Goursat.Chart.Stereo
