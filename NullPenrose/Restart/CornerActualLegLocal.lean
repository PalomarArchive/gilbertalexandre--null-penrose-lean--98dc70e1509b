module

public import NullPenrose.Restart.CornerActualLegBranches

/-!
# Regularity of the transition as a map of product cylinders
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

def Regular (f : Site → Site) (x : Site) : Prop :=
  ∃ i : Bool, ∃ e : OpenPartialHomeomorph Spacetime Spacetime,
    x ∈ valid i ∧ coordinates i x ∈ e.source ∧
    f =ᶠ[𝓝 x] event i ∘ e ∘ coordinates i ∧
    ContDiffAt ℝ ∞ (e : Spacetime → Spacetime) (coordinates i x) ∧
    ContDiffAt ℝ ∞ (e.symm : Spacetime → Spacetime) (e (coordinates i x))

theorem jacobian_invertible {f : Spacetime → Spacetime} {p : Spacetime}
    (hd : DifferentiableAt ℝ f p) (hu : IsUnit (jacMat f p)) :
    (fderiv ℝ f p).IsInvertible := by
  have hb : Bijective (fderiv ℝ f p) := by
    change Bijective (fun v => fderiv ℝ f p v)
    simp_rw [← differential hd]
    exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap hb).toContinuousLinearEquiv,rfl⟩

theorem regular_of_branch {f : Site → Site} {x : Site} {i : Bool} {g : Spacetime → Spacetime}
    (hx : x ∈ valid i) (he : f =ᶠ[𝓝 x] event i ∘ g ∘ coordinates i)
    (hs : ContDiffAt ℝ ∞ g (coordinates i x))
    (hd : (fderiv ℝ g (coordinates i x)).IsInvertible) : Regular f x := by
  obtain ⟨A,hA⟩ := hd
  have hg : HasFDerivAt g (A : Spacetime →L[ℝ] Spacetime) (coordinates i x) := by
    rw [hA]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  exact ⟨i,hs.toOpenPartialHomeomorph g hg (by simp),hx,
    hs.mem_toOpenPartialHomeomorph_source hg (by simp),he,hs,hs.to_localInverse hg (by simp)⟩

variable {ν a b : ℝ} {O J : Set ℝ} {D : Set Plane}
    {G : Stereo.MetricFamily} {A : Stereo.PotentialFamily}
    {χ : Bool → Spacetime → Spacetime} {w : Bool → Slice → Value}
    {l u : Stereo.Sphere → ℝ} {i j : Bool} {x : Site} {p : Spacetime}

variable (h : Normalized w (reversed w b l u) ν a O J D G A χ)
include h

theorem regular_near (hx : x ∈ cut O) : ∀ᶠ y in 𝓝 x, Regular (transition χ) y := by
  let i := selected x.2.2
  have hi : legal D i x := legal_of_core h (chosen x)
  have hp := strip_coordinates hx hi
  have hs := h.smooth i _ hp
  have hd := jacobian_invertible (hs.differentiableAt (by simp)) (h.unit i _ hp)
  have ht := (coordinates_continuous hi.1).tendsto
  have hu := (hs.fderiv_right (m := 1) (by simp)).continuousAt.tendsto
  filter_upwards [(valid_open i).eventually_mem hi.1,
    eventually_eventually_nhds.mpr (transition_branch h hx hi),ht.eventually (h.regular i _ hp),
    ht.eventually (hu.eventually hd.eventually_nhds)] with y hy he hs hd
  exact regular_of_branch hy he hs hd

omit h

namespace Regular

variable {f : Site → Site} (hf : Regular f x)
include hf

theorem local_chart : ∃ e : OpenPartialHomeomorph Site Site, x ∈ e.source ∧ f =ᶠ[𝓝 x] e := by
  obtain ⟨i,e,hx,hp,he,_⟩ := hf
  exact ⟨((chart i).trans e).trans (chart i).symm,⟨⟨hx,hp⟩,mem_univ _⟩,he⟩

theorem continuousAt : ContinuousAt f x := by
  obtain ⟨e,hx,he⟩ := hf.local_chart
  exact (e.continuousAt hx).congr_of_eventuallyEq he

theorem locally_injective : ∃ U ∈ 𝓝 x, InjOn f U := by
  obtain ⟨e,hx,he⟩ := hf.local_chart
  refine ⟨e.source ∩ {y | f y = e y}, inter_mem (e.open_source.mem_nhds hx) he,?_⟩
  intro y hy z hz heq
  exact e.injOn hy.1 hz.1 ((show f y = e y from hy.2).symm.trans
    (heq.trans (show f z = e z from hz.2)))

theorem maps : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e,hx,he⟩ := hf.local_chart
  rw [Filter.map_congr he,he.eq_of_nhds,e.map_nhds_eq hx]

end Regular

theorem Regular.inverse {E : OpenPartialHomeomorph Site Site} (hx : x ∈ E.source)
    (hf : Regular E x) : Regular E.symm (E x) := by
  obtain ⟨i,e,hi,hp,he,hs,ht⟩ := hf
  have hm : E x = event i (e (coordinates i x)) := he.self_of_nhds
  have hc : coordinates i (E x) = e (coordinates i x) := by
    rw [hm,coordinates_event]
  refine ⟨i,e.symm,by rw [hm]; exact event_mem _ _,by rw [hc]; exact e.map_source hp,
    ?_,by rw [hc]; exact ht,by rw [hc,e.left_inv hp]; exact hs⟩
  have hT := E.tendsto_symm hx
  filter_upwards [E.open_target.eventually_mem (E.map_source hx),
    hT.eventually he,hT.eventually ((valid_open i).eventually_mem hi),
    hT.eventually ((coordinates_continuous hi).eventually (e.open_source.eventually_mem hp))]
    with y hy ha hb hp
  have hx' : y = event i (e (coordinates i (E.symm y))) := (E.right_inv hy).symm.trans ha
  have hy' : coordinates i y = e (coordinates i (E.symm y)) := by
    rw [hx',coordinates_event]
    simp only [← hx']
  simp only [Function.comp_apply,hy',e.left_inv hp,event_coordinates hb]

theorem coordinate_event (i j : Bool) : coordinates j ∘ event i = Stereo.Φ i j := rfl

/-- Smooth in every combination of source and target stereographic charts. -/
theorem Regular.smooth {f : Site → Site} (hf : Regular f x)
    (hi : x ∈ valid i) (hj : f x ∈ valid j) :
    ContDiffAt ℝ ∞ (coordinates j ∘ f ∘ event i) (coordinates i x) := by
  obtain ⟨k,e,hk,hp,he,hs,_⟩ := hf
  have hd : e (coordinates k x) ∈ Stereo.Global.domain k j := by
    change event k (e (coordinates k x)) ∈ valid j
    rw [he.self_of_nhds] at hj
    exact hj
  have ht := (event_continuous i).continuousAt.tendsto (x := coordinates i x)
  rw [event_coordinates hi] at ht
  have hu : coordinates j ∘ f ∘ event i =ᶠ[𝓝 (coordinates i x)] Stereo.Φ k j ∘ e ∘ Stereo.Φ i k :=
    (ht.eventually he).mono fun _ hy => congrArg (coordinates j) hy
  apply ContDiffAt.congr_of_eventuallyEq _ hu
  have he' : ContDiffAt ℝ ∞ (Stereo.Φ k j ∘ e) (Stereo.Φ i k (coordinates i x)) := by
    rw [change_coordinates hi]
    exact (Stereo.Global.smooth hd).comp _ hs
  exact he'.comp _ (Stereo.Global.smooth (in_domain hi hk))


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
