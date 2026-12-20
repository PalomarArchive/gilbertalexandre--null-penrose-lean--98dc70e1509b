module

public import NullPenrose.Restart.ShortLegTwoSided
public import NullPenrose.Restart.ShortLegPhysicalData

/-!
# The prescribed radial hypersurface in Einstein–Maxwell theory

The chart domains include a common open margin in radius and in
transverse time. Every point of the closed radial cylinder has the
prescribed optical and electromagnetic readings.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open Filter Topology Set Metric
open scoped ContDiff

open RadialChart Matrix Function
open GaugeData.Leg
open NullPenrose.Characteristic.Goursat.Chart
open Stereo

variable {i j : Bool} {p : Coord}

open NullPenrose.Characteristic.Goursat
open Einstein
open Transverse (slab)
open Stereo.Global
open scoped Matrix.Norms.Operator

open NullPenrose.Curvature (jacMat pullMetric)


namespace LongLeg

/-- A spacetime atlas with a common open neighborhood of the prescribed
closed radial interval, and prescribed geometric data on its central
null hypersurface. -/
structure Neighborhood (r₀ R r₁ ν d : ℝ) (G M : Direction → ℝ)
    (w : Bool → Slice → Value) : Prop where
  positive : 0 < d
  coherent : Coherent w
  physical : ∀ i, ∀ q : Slice, q.1 ∈ Ioo (-d) d → q.2.1 ∈ Ioo (r₀ - d) (r₁ + d) →
    ContDiffAt ℝ ∞ (w i) q ∧ Stereo.Global.Physical ν (w i) q
  readings : ∀ i, ∀ p ∈ LegStrip 1 0 (Ioo (r₀ - d) (r₁ + d)) (Stereo.cover.common i i),
    Readings R ν G M i (Einstein.metric (w i)) (Einstein.potential (w i)) p

variable {r₀ R r₁ ν d : ℝ} {G M : Direction → ℝ} {w : Bool → Slice → Value}

theorem Neighborhood.sphere (h : Neighborhood r₀ R r₁ ν d G M w)
    (x : Direction) (hx : x ⬝ᵥ x = 1) (r : ℝ) (hr : r ∈ Icc r₀ r₁) :
    ∃ i p, chart (pole i) p = (r,0,x) ∧
      Readings R ν G M i (Einstein.metric (w i)) (Einstein.potential (w i)) p ∧
      (r = R → exterior (Einstein.potential (w i)) p = electricTable (G x / R ^ 2)) := by
  obtain ⟨i,p,hv,hu,ht,_,hi⟩ := Data.angular_cover x hx r
  have hp : p 0 ∈ Ioo (r₀ - d) (r₁ + d) :=
    ⟨by linarith [hr.1,h.positive],by linarith [hr.2,h.positive]⟩
  have he := h.readings i p ⟨hu,hp,hi⟩
  refine ⟨i,p,Prod.ext hv (Prod.ext hu ht),he,fun hR => ?_⟩
  rw [he.observing (hv.trans hR),ht]

open Radius

/-- Corollary (E1) on a genuine two-sided neighborhood. Both auxiliary
cuts, the second leg and its transverse field are constructed from the
two prescribed functions. -/
theorem corollary_E1 (h₀ : 0 < r₀) (hR : r₀ < R) (h₁ : R < r₁)
    (ν : ℝ) (hG : OnSphere G) (hM : OnSphere M) :
    ∃ d w, Neighborhood r₀ R r₁ ν d G M w := by
  let D := datum (half_pos h₀) R ν hG hM
  obtain ⟨b,hb,u,hc,hp,he⟩ := D.two_sided (l := r₀ / 4) (V := r₁) (by linarith) (by linarith)
  let d := min b (r₀ / 4)
  have hd : 0 < d := lt_min hb (by linarith)
  have hdb : d ≤ b := min_le_left _ _
  have hd₀ : d ≤ r₀ / 4 := min_le_right _ _
  have hv (r : ℝ) (hr : r ∈ Ioo (r₀ - d) (r₁ + d)) :
      r - r₀ / 2 ∈ Ioo (r₀ / 4) r₁ :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  refine ⟨d,fun i => recenter (r₀ / 2) (u i),hd,natural hc _,?_,?_⟩
  · intro i q hu ht
    exact solution (hp i (shift (r₀ / 2) q)
      (Ioo_subset_Ioo (neg_le_neg hdb) hdb hu) (hv _ ht))
  intro i p hz
  have ht := hv _ hz.2.1
  apply readings (hA := half_pos h₀) (hG := hG) (hM := hM)
    (lt_trans (by linarith : 0 < r₀ / 4) ht.1)
  apply he i
  refine ⟨by simp [Radius.radial,hz.1],by simpa [Radius.radial] using ht,?_⟩
  rw [Radius.radial_time]
  exact hz.2.2

end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
