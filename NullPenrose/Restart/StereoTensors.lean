module

public import NullPenrose.Restart.StereoChartFields

/-!
# The intrinsic Einstein–Maxwell solution

The assembled metric is a smooth Lorentzian tensor with a Minkowski
frame at every point. The smooth alternating field is the exterior
derivative of a global smooth potential on the open region. Its actual
components satisfy both source-free laws and the Einstein equation.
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

/-- Signature as a linear equivalence on the actual tangent space. -/
def signature (g : Tensor) (x : World) : Prop :=
  ∃ T : TangentSpace Model x ≃L[ℝ] Coord, ∀ v u,
    g x v u = RadialChart.pair RadialChart.minkowski (T v) (T u)

theorem signature_of_diagonal (A : Mat) (h : Lorentzian A) :
    ∃ T : Coord ≃L[ℝ] Coord, ∀ v u,
      bilinear A v u = RadialChart.pair RadialChart.minkowski (T v) (T u) := by
  obtain ⟨C,hd,rfl⟩ := h
  have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr hd)
  have hi : Function.Injective (Matrix.toLin' C) := mulVec_injective_of_isUnit hu
  have hs := (LinearMap.injective_iff_surjective (f := Matrix.toLin' C)).mp hi
  refine ⟨(LinearEquiv.ofBijective (Matrix.toLin' C) ⟨hi,hs⟩).toContinuousLinearEquiv,?_⟩
  intro v u
  exact (bilinear_pull RadialChart.minkowski C v u).trans (bilinear_apply _ _ _)

theorem Charts.signature (h : Charts U ν w) (hx : x ∈ U) :
    World.signature (Charts.metric w) x := by
  have hp : (chart (index x)).symm (chart (index x) x) ∈ U := by
    rwa [(chart _).left_inv (at_index x)]
  obtain ⟨T,ht⟩ := signature_of_diagonal _ (h.chart_signature (index x) hp)
  exact ⟨T,ht⟩

theorem same_equations {G F F' : Coord → Mat}
    (h : EinsteinMaxwellAt G F ν p) (he : F' =ᶠ[𝓝 p] F) :
    EinsteinMaxwellAt G F' ν p := by
  have hv := he.self_of_nhds
  have hd : pdM F' p = pdM F p := by
    funext k
    ext l m
    have hu := (hasDerivAt_update p k (p k)).continuousAt.tendsto
    rw [Function.update_eq_self] at hu
    have hv' : (fun t => F' (Function.update p k t) l m) =ᶠ[𝓝 (p k)]
        (fun t => F (Function.update p k t) l m) :=
      (hu.eventually he).mono fun _ hz => congrArg (fun q : Mat => q l m) hz
    exact hv'.deriv_eq
  refine ⟨h.nonsingular,h.symmetric,by rw [hv,h.alternating],?_,?_,by rw [hv,h.einstein]⟩
  · intro i j k
    change pdM F' p i j k + pdM F' p j k i + pdM F' p k i j = 0
    rw [hd]
    exact h.magnetic i j k
  rw [jet_current,hd,hv,← jet_current,h.electric]

theorem Charts.field_germ (h : Charts U ν w) (i : Bool) (hp : (chart i).symm p ∈ U) :
    matrix (Charts.field w) i =ᶠ[𝓝 p] exterior (components (Charts.potential w) i) := by
  rw [h.potential_components]
  have ht := (chart i).symm.continuousAt (show p ∈ (chart i).target from mem_univ _)
  exact (ht.eventually (U.isOpen.eventually_mem hp)).mono fun _ hz => h.field_components i hz

theorem Charts.equations (h : Charts U ν w) (i : Bool) (hp : (chart i).symm p ∈ U) :
    EinsteinMaxwellAt (matrix (Charts.metric w) i) (matrix (Charts.field w) i) ν p := by
  have he := h.field_germ i hp
  rw [h.potential_components] at he
  rw [h.metric_components]
  exact same_equations (h.chart_equations i hp) he

theorem transpose (A : Mat) (v u : Coord) :
    bilinear A v u = bilinear Aᵀ u v := by
  simp only [bilinear_apply,RadialChart.pair,mulVec_transpose]
  rw [dotProduct_mulVec v,dotProduct_comm u]

theorem Charts.symmetric (h : Charts U ν w) (hx : x ∈ U)
    (v u : TangentSpace Model x) :
    Charts.metric w x v u = Charts.metric w x u v := by
  have hp : (chart (index x)).symm (chart (index x) x) ∈ U := by
    rwa [(chart _).left_inv (at_index x)]
  have he := (h.chart_equations _ hp).symmetric
  have ht := transpose (Einstein.metric (w (index x)) (chart (index x) x)) v u
  rw [he] at ht
  exact ht

theorem Charts.alternating (h : Charts U ν w) (hx : x ∈ U)
    (v u : TangentSpace Model x) :
    Charts.field w x v u = - Charts.field w x u v := by
  have hp : (chart (index x)).symm (chart (index x) x) ∈ U := by
    rwa [(chart _).left_inv (at_index x)]
  have he := (h.chart_equations _ hp).alternating
  have ht := transpose (exterior (Einstein.potential (w (index x))) (chart (index x) x)) v u
  rw [he] at ht
  refine ht.trans ?_
  change bilinearMap (-_) u v = -bilinearMap _ u v
  rw [map_neg]
  rfl

/-- An intrinsic Einstein–Maxwell solution on an open spacetime region.
The equations are evaluated in the coordinate frames obtained by
differentiating the inverse charts. -/
structure Solution (U : TopologicalSpace.Opens World) (ν : ℝ) where
  metric : Tensor
  potential : OneForm
  field : Tensor
  smooth_metric : ∀ x ∈ U, smoothTensor metric x
  smooth_potential : ∀ x ∈ U, smoothOne potential x
  smooth_field : ∀ x ∈ U, smoothTensor field x
  lorentzian : ∀ x ∈ U, signature metric x
  symmetric : ∀ x ∈ U, ∀ v u, metric x v u = metric x u v
  alternating : ∀ x ∈ U, ∀ v u, field x v u = - field x u v
  exact_field : ∀ i p, (chart i).symm p ∈ U →
    matrix field i =ᶠ[𝓝 p] exterior (components potential i)
  equations : ∀ i p, (chart i).symm p ∈ U →
    EinsteinMaxwellAt (matrix metric i) (matrix field i) ν p

def Charts.intrinsic (h : Charts U ν w) : Solution U ν where
  metric := Charts.metric w
  potential := Charts.potential w
  field := Charts.field w
  smooth_metric _ := h.smooth_metric
  smooth_potential _ := h.smooth_potential
  smooth_field _ := h.smooth_field
  lorentzian _ := h.signature
  symmetric _ := h.symmetric
  alternating _ := h.alternating
  exact_field i _ := h.field_germ i
  equations i _ := h.equations i

theorem Charts.intrinsic_components (h : Charts U ν w) (i : Bool) :
    matrix h.intrinsic.metric i = Einstein.metric (w i) ∧
      components h.intrinsic.potential i = Einstein.potential (w i) ∧
      ∀ p, (chart i).symm p ∈ U →
        matrix h.intrinsic.field i p = exterior (Einstein.potential (w i)) p :=
  ⟨h.metric_components i,h.potential_components i,fun _ => h.field_components i⟩

end World
end NullPenrose.Characteristic.Goursat.Chart.Stereo
