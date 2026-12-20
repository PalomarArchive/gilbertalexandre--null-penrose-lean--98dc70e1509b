module

public import NullPenrose.Restart.StereoTangent

/-!
# Assembling tensors from local matrices

Covectors and bilinear forms are defined in the preferred chart of
each point. On overlaps their pullback identities recover the original
components in either moving coordinate frame.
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

abbrev Covector := Coord →L[ℝ] ℝ
abbrev Bilinear := Coord →L[ℝ] Covector

def dual (a : Coord) : Covector :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => a ⬝ᵥ v
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }

def dualMap : Coord →L[ℝ] Covector :=
  LinearMap.toContinuousLinearMap
    { toFun := dual
      map_add' := by intro a b; ext v; exact add_dotProduct a b v
      map_smul' := by intro r a; ext v; exact smul_dotProduct r a v }

def bilinear (A : Mat) : Bilinear :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => dual (v ᵥ* A)
      map_add' := by
        intro a b
        change dualMap _ = dualMap _ + dualMap _
        rw [add_vecMul,map_add]
      map_smul' := by
        intro r a
        change dualMap _ = r • dualMap _
        rw [smul_vecMul,map_smul] }

theorem bilinear_apply (A : Mat) (v u : Coord) :
    bilinear A v u = RadialChart.pair A v u := (dotProduct_mulVec v A u).symm

def bilinearMap : Mat →L[ℝ] Bilinear :=
  LinearMap.toContinuousLinearMap
    { toFun := bilinear
      map_add' := by
        intro a b
        ext v u
        change bilinear (a + b) v u = bilinear a v u + bilinear b v u
        rw [bilinear_apply,bilinear_apply,bilinear_apply]
        simp only [RadialChart.pair,add_mulVec,dotProduct_add]
      map_smul' := by
        intro r a
        ext v u
        change bilinear (r • a) v u = r • bilinear a v u
        simp only [bilinear_apply,RadialChart.pair,smul_mulVec,dotProduct_smul] }

theorem bilinear_smooth {g : Coord → Mat} (hg : Gauge.SmoothAt g p) :
    ContDiffAt ℝ ∞ (fun z => bilinear (g z)) p := by
  let e : (Index → Coord) →ₗ[ℝ] Mat := {
    toFun := fun a => Matrix.of a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hd : ContDiffAt ℝ ∞ (fun z i j => g z i j) p :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hg i)
  exact bilinearMap.contDiff.contDiffAt.comp p (e.toContinuousLinearMap.contDiff.contDiffAt.comp p hd)

theorem dual_smooth {a : Coord → Coord} (ha : ContDiffAt ℝ ∞ a p) :
    ContDiffAt ℝ ∞ (fun z => dual (a z)) p :=
  dualMap.contDiff.contDiffAt.comp p ha

theorem bilinear_pull (A J : Mat) (v u : Coord) :
    bilinear (Rechart.pull J A) v u = bilinear A (J *ᵥ v) (J *ᵥ u) := by
  simp only [bilinear_apply,RadialChart.pair,Rechart.pull,← mulVec_mulVec]
  rw [dotProduct_mulVec,vecMul_transpose]

theorem dual_pull (a : Coord) (J : Mat) (v : Coord) :
    dual (Jᵀ *ᵥ a) v = dual a (J *ᵥ v) := by
  change Jᵀ *ᵥ a ⬝ᵥ v = a ⬝ᵥ J *ᵥ v
  rw [dotProduct_mulVec a,mulVec_transpose]

abbrev OneForm := (x : World) → TangentSpace Model x →L[ℝ] ℝ
abbrev Tensor := (x : World) → TangentSpace Model x →L[ℝ] TangentSpace Model x →L[ℝ] ℝ

def assembleOne (a : Bool → Coord → Coord) : OneForm :=
  fun x => dual (a (index x) (chart (index x) x))

def assemble (g : Bool → Coord → Mat) : Tensor :=
  fun x => bilinear (g (index x) (chart (index x) x))

theorem assembleOne_in_frame {a : Bool → Coord → Coord} (hx : x ∈ (chart i).source)
    (ha : a i (chart i x) = Rechart.pullOne (Φ i (index x)) (a (index x)) (chart i x))
    (v : Coord) : assembleOne a x (frame i x v) = dual (a i (chart i x)) v := by
  rw [ha,Rechart.pullOne,chart_change hx,dual_pull,frame_apply hx]
  rfl

theorem assemble_in_frame {g : Bool → Coord → Mat} (hx : x ∈ (chart i).source)
    (hg : g i (chart i x) = pullMetric (Φ i (index x)) (g (index x)) (chart i x))
    (v u : Coord) : assemble g x (frame i x v) (frame i x u) = bilinear (g i (chart i x)) v u := by
  rw [hg,show pullMetric _ _ _ = Rechart.pull (jacMat (Φ i (index x)) (chart i x))
      (g (index x) (Φ i (index x) (chart i x))) from rfl,
    chart_change hx,bilinear_pull,frame_apply hx,frame_apply hx]
  rfl

end World
end NullPenrose.Characteristic.Goursat.Chart.Stereo
