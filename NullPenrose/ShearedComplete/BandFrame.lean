module

public import NullPenrose.ShearedComplete.BandMeasurement

/-!
# # Orthonormal columns of the stereographic observation chart

The sign in the second coordinate makes both charts positively oriented.
For the optical measurements a bilinear form is determined by its values
on those two columns.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open ZonalCaps

namespace Resolution

open RN.Pulse.Development RN.RadialChart
open RN.Pulse.Development.GaugeData.Leg
open NullPenrose.Characteristic.Goursat NullPenrose.Characteristic.Goursat.Chart
open Stereo
open scoped ContDiff

namespace Reading

variable (i : Bool) (p : Coord)

def chartAxes (k : Fin 2) := (σ (p 2) (p 3))⁻¹ • skyColumn i p k.succ.succ

lemma first_axis : chartAxes i p 0 =
    let c := σ (p 2) (p 3)
    ![1 - p 2 ^ 2 * c, -pole i * (p 2 * p 3 * c), -pole i * (p 2 * c)] := by
  have hc := scale_pos (p 2) (p 3)
  change ((σ (p 2) (p 3))⁻¹ • skyColumn i p 2) = _
  ext k
  fin_cases k <;> simp [skyColumn,push,variation] <;> field_simp
  ring

lemma second_axis : chartAxes i p 1 =
    let c := σ (p 2) (p 3)
    ![-(p 2 * p 3 * c),pole i * (1 - p 3 ^ 2 * c),-pole i * (p 3 * c)] := by
  have hc := scale_pos (p 2) (p 3)
  change ((σ (p 2) (p 3))⁻¹ • skyColumn i p 3) = _
  ext k
  fin_cases k <;> simp [skyColumn,push,variation] <;> field_simp
  ring

lemma chart_frame :
    Frame (chartAxes i p 0) (chartAxes i p 1) (RN.RadialChart.chart (pole i) p).2.2 := by
  have hc := scale_pos (p 2) (p 3)
  have hd (k l : Fin 2) :
      chartAxes i p k ⬝ᵥ chartAxes i p l = (1:M2) k l := by
    rw [chartAxes,chartAxes,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      skyColumn,skyColumn,push_dot (pole_sq i)]
    fin_cases k <;> fin_cases l <;> simp <;> field_simp
  refine ⟨(hd 0 0).trans (by simp),(hd 1 1).trans (by simp),
    (hd 0 1).trans (by simp),?_⟩
  rw [first_axis,second_axis]
  ext k
  fin_cases k <;> simp [crossProduct,RN.RadialChart.chart,stereo]
  · linear_combination p 2 * σ (p 2) (p 3) * pole_sq i
  · ring
  linear_combination -pole i * scale_identity (p 2) (p 3)


lemma angular (k : Fin 2) : k.succ.succ ∈ screen 1 0 := by
  fin_cases k <;> decide

lemma frame_at {x : V3} (hx : (RN.RadialChart.chart (pole i) p).2.2 = x) :
    Frame (chartAxes i p 0) (chartAxes i p 1) x := hx ▸ chart_frame i p

lemma column_projection {v x : V3} (hx : (RN.RadialChart.chart (pole i) p).2.2 = x)
    (ht : v ⬝ᵥ x = 0) (hv : ∀ k ∈ screen 1 0, v ⬝ᵥ skyColumn i p k = 0) : v = 0 := by
  have he (k : Fin 2) : v ⬝ᵥ chartAxes i p k = 0 := by
    rw [chartAxes,dotProduct_smul,hv _ (angular k),smul_zero]
  rw [(frame_at i p hx).decomp v,he,he,ht]
  simp

lemma frame_scalar {r : ℝ} {M : Endo}
    (h : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
      M (skyColumn i p k) ⬝ᵥ skyColumn i p l = r * (skyColumn i p k ⬝ᵥ skyColumn i p l)) :
    block (chartAxes i p) M = r • (1:M2) := by
  ext l k
  change M (chartAxes i p k) ⬝ᵥ chartAxes i p l = r * (1:M2) l k
  rw [← Tensor.unit (chart_frame i p),chartAxes,chartAxes,map_smul,
    smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,h _ (angular k) _ (angular l)]
  simp only [smul_eq_mul]
  ring

lemma sky_scalar {w : RN.Angle} {r : ℝ} {M : Endo}
    (hx : (RN.RadialChart.chart (pole i) p).2.2 = RN.sky w)
    (h : ∀ k ∈ screen 1 0, ∀ l ∈ screen 1 0,
      M (skyColumn i p k) ⬝ᵥ skyColumn i p l = r * (skyColumn i p k ⬝ᵥ skyColumn i p l)) :
    block (axes w) M = r • (1:M2) := by
  have h₁ : block (chartAxes i p) M =
      block (chartAxes i p) (r • ContinuousLinearMap.id ℝ V3) := by
    rw [frame_scalar i p h,block_smul,block_identity (chart_frame i p)]
  have he := Angular.tangent_ext (frame_at i p hx) h₁
  have h₂ := congrArg (block (axes w)) he
  dsimp only [RN.sky] at h₂
  rw [block_tangentPart (axes_frame w),block_tangentPart (axes_frame w),block_smul,
    block_identity (axes_frame w)] at h₂
  exact h₂


lemma scalar_action {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    {r : ℝ} {M : Endo} (hm : block U M = r • (1:M2)) {u : V3} (hu : u ⬝ᵥ x = 0) :
    tproj x (M u) = r • u := by
  have he : block U M = block U (r • ContinuousLinearMap.id ℝ V3) := by
    rw [hm,block_smul,block_identity F]
  have h := DFunLike.congr_fun (Angular.tangent_ext F he) u
  rw [tangentPart_apply,tangentPart_apply,show tproj x u = u by simp [tproj,hu]] at h
  simpa [tproj,smul_dotProduct,hu] using h

lemma scalar_pair {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    {r : ℝ} {M : Endo} (hm : block U M = r • (1:M2)) {u v : V3}
    (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    M u ⬝ᵥ v = r * (u ⬝ᵥ v) := by
  rw [← tproj_dot_tan hv,scalar_action F hm hu,smul_dotProduct,smul_eq_mul]

lemma adj_action {U : Fin 2 → V3} {x : V3} (F : Frame (U 0) (U 1) x)
    {r : ℝ} {M : Endo} (hm : block U M = r • (1:M2)) {u : V3} (hu : u ⬝ᵥ x = 0) :
    Tensor.adjugate x M u = r • u := by
  have he := scalar_action F ((block_adjugate F M).trans
    ((congrArg adj hm).trans (adj_scalar r))) hu
  rwa [tproj,adj_tangent F.hxx,zero_smul,sub_zero] at he

lemma column_tangent {x : V3} (hx : (RN.RadialChart.chart (pole i) p).2.2 = x)
    (k : Index) : skyColumn i p k ⬝ᵥ x = 0 := by
  rw [← hx,dotProduct_comm]
  exact spherical_tangent (pole_sq i) _ _

lemma column_dot (k : Index) (hk : k ∈ screen 1 0) (l : Index) (hl : l ∈ screen 1 0) :
    skyColumn i p k ⬝ᵥ skyColumn i p l =
      metricTable 0 (σ (p 2) (p 3)^2) k l := by
  rw [skyColumn,skyColumn,push_dot (pole_sq i)]
  rw [show screen 1 0 = {2,3} by decide] at hk hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk hl
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> simp [metricTable]

end Reading

end Resolution


end

end NullPenrose.ShearedFit
