module

public import NullPenrose.Restart.CornerActualLegPhysical

/-!
# Differentiation and cancellation in the global collar charts
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein

/-- Source and target angular indices may be chosen independently. -/
def expression (Y : OpenPartialHomeomorph Site Site) (i j : Bool) : Spacetime → Spacetime :=
  coordinates j ∘ Y ∘ event i

variable {Y : OpenPartialHomeomorph Site Site} {i j k : Bool} {p : Spacetime} {x : Site}

theorem expression_apply (Y : OpenPartialHomeomorph Site Site) (hi : x ∈ valid i) (j : Bool) :
    expression Y i j (coordinates i x) = coordinates j (Y x) := by
  rw [expression,Function.comp_apply,Function.comp_apply,event_coordinates hi]

theorem event_expression (hj : Y (event i p) ∈ valid j) :
    event j (expression Y i j p) = Y (event i p) :=
  event_coordinates hj

theorem expression_smooth (h : Smooth Y) (hx : event i p ∈ Y.source)
    (hj : Y (event i p) ∈ valid j) : ContDiffAt ℝ ∞ (expression Y i j) p := by
  have hh := h _ hx _ j (event_mem i _) hj
  rw [coordinates_event] at hh
  exact hh

theorem expression_left (hx : event i p ∈ Y.source) (hj : Y (event i p) ∈ valid j) :
    expression Y.symm j i ∘ expression Y i j =ᶠ[𝓝 p] id := by
  have h₁ := (event_continuous i).continuousAt (x := p)
  have h₂ := (Y.continuousAt hx).comp h₁
  filter_upwards [h₁.eventually (Y.open_source.eventually_mem hx),
    h₂.eventually ((valid_open j).eventually_mem hj)] with q hq ht
  change coordinates i (Y.symm (event j (expression Y i j q))) = q
  rw [event_expression ht,Y.left_inv hq,coordinates_event]

theorem expression_unit (h : Smooth Y) (h' : Smooth Y.symm)
    (hx : event i p ∈ Y.source) (hj : Y (event i p) ∈ valid j) :
    IsUnit (jacMat (expression Y i j) p) := by
  have hd := (expression_smooth h hx hj).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (expression Y.symm j i) (expression Y i j p) := by
    apply ContDiffAt.differentiableAt (n := ∞) _ (by simp)
    refine expression_smooth h' ?_ ?_
    · rw [event_expression hj]
      exact Y.map_source hx
    rw [event_expression hj,Y.left_inv hx]
    exact event_mem _ _
  have he := (expression_left hx hj).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hd' hd,fderiv_id] at he
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hv
  rw [differential hd,differential hd] at hv
  have heq := congrArg (fderiv ℝ (expression Y.symm j i) (expression Y i j p)) hv
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,he] at heq
  exact heq

theorem expression_change (hx : event i p ∈ Y.source) (hj : Y (event i p) ∈ valid j)
    (k : Bool) :
    expression Y i k =ᶠ[𝓝 p] Stereo.Φ j k ∘ expression Y i j := by
  have ht := (Y.continuousAt hx).comp ((event_continuous i).continuousAt (x := p))
  exact (ht.eventually ((valid_open j).eventually_mem hj)).mono fun _ hq =>
    (change_coordinates hq k).symm

theorem change_expression (Y : OpenPartialHomeomorph Site Site)
    (hp : p ∈ Stereo.Global.domain i j) (k : Bool) :
    expression Y i k =ᶠ[𝓝 p] expression Y j k ∘ Stereo.Φ i j := by
  filter_upwards [(Stereo.Global.domain_open i j).eventually_mem hp] with q hq
  simp only [expression,Function.comp_apply,event_change hq]

theorem jacobian_comp {f g l : Spacetime → Spacetime}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g (f p))
    (he : l =ᶠ[𝓝 p] g ∘ f) :
    jacMat l p = jacMat g (f p) * jacMat f p := by
  have hl := (hg.comp p hf).congr_of_eventuallyEq he
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec,differential hl,differential hf,differential hg,
    he.fderiv_eq,fderiv_comp _ hg hf]
  rfl

theorem metric_comp {f g l : Spacetime → Spacetime}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g (f p))
    (he : l =ᶠ[𝓝 p] g ∘ f) (M : Spacetime → Mat) :
    pullMetric l M p = Rechart.pull (jacMat f p) (pullMetric g M (f p)) := by
  simp only [pullMetric,Rechart.pull,jacobian_comp hf hg he,he.self_of_nhds,
    Function.comp_apply,transpose_mul,Matrix.mul_assoc]

theorem one_comp {f g l : Spacetime → Spacetime}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g (f p))
    (he : l =ᶠ[𝓝 p] g ∘ f) (A : Spacetime → Spacetime) :
    Rechart.pullOne l A p = (jacMat f p)ᵀ *ᵥ Rechart.pullOne g A (f p) := by
  simp only [Rechart.pullOne,jacobian_comp hf hg he,he.self_of_nhds,
    Function.comp_apply,transpose_mul,← mulVec_mulVec]


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
