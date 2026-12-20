module

public import NullPenrose.Restart.CornerActualLegNatural

/-!
# The upper window from physical data on the lower slab
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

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

/-- The properties needed of the solved first quadrant. Only the original
component gauge, affine and Maxwell normalizations are required along
its long leg. -/
structure OldSlab (ν W H : ℝ) (w : Bool → Slice → Value) : Prop where
  positive : 0 < W
  depth : 0 < H
  smooth : ∀ i, ContDiff ℝ ∞ (w i)
  coherent : Stereo.Global.Coherent w
  physical : ∀ i q, q.1 ∈ Icc 0 W → q.2.1 ∈ Icc 0 H → Stereo.Global.Physical ν (w i) q
  block : ∀ i p, p 0 ∈ Ioo 0 H → p 1 = 0 → NullBlock 1 0 (metric (w i) p)
  affine : ∀ i p, p 0 ∈ Ioo 0 H → p 1 = 0 → pdM (metric (w i)) p 1 0 0 = 0
  axial : ∀ i p, p 0 ∈ Ioo 0 H → p 1 = 0 → potential (w i) p 0 = 0

structure Factor (l : Stereo.Sphere → ℝ) : Prop where
  positive : ∀ y, 0 < l y
  smooth : ∀ i, ContDiff ℝ ∞ (localFactor l i)

/-- Equalities of the old chart data with the physical second form
and connection in their lower normalization. -/
def Readings (w : Bool → Slice → Value) (a : ℝ) (l u : Stereo.Sphere → ℝ) : Prop :=
  ∀ i x, ∃ B ρ, Reading (metric (w i) ((reversed w a l u i).point (0,x)))
    (pdM (metric (w i)) ((reversed w a l u i).point (0,x)))
    a (localFactor l i) (localFactor u i) x B ρ

def Fits (a H : ℝ) (I : Set ℝ) (l u : Stereo.Sphere → ℝ) : Prop :=
  ∀ t ∈ I, ∀ y, (a - t * u y) / l y ∈ Ioo 0 H

variable {ν W H a : ℝ} {I : Set ℝ} {w : Bool → Slice → Value}
    {l u : Stereo.Sphere → ℝ} {p : Spacetime} {i : Bool} {z : Parameters}

theorem Factor.positive_local (h : Factor l) (i : Bool) (x : Plane) : 0 < localFactor l i x :=
  h.positive (Stereo.point i x)

theorem Fits.inside (hf : Fits a H I l u) (i : Bool) (ht : z.1 ∈ I) :
    (reversed w a l u i).point z 0 ∈ Ioo 0 H := by
  change height (oldCut a (localFactor l i)) (ratio (localFactor u i) (localFactor l i)) z ∈ _
  rw [reversed_parameter]
  exact hf _ ht (Stereo.point i z.2)

namespace OldSlab

variable (h : OldSlab ν W H w)
include h

theorem regular (hp : p 0 ∈ Ioo 0 H) (hs : p 1 = 0) :
    Gauge.Regular (metric (w i)) p :=
  Gauge.regular_at (fun j k => (metric_smooth (h.smooth i) j k).contDiffAt)
    (Eventually.of_forall fun _ => metric_symm _) (h.block i p hp hs).unit

theorem jet (hp : p 0 ∈ Ioo 0 H) (hs : p 1 = 0) :
    BlockJet 1 0 (metric (w i) p) (pdM (metric (w i)) p) := by
  apply block_jet (h.regular hp hs) hs
  exact ((continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem hp)).mono
    fun q hq => h.block _ q hq

theorem directed (hl : Factor l) (hu : Factor u) (hf : Fits a H I l u)
    (i : Bool) (ht : z.1 ∈ I) : (reversed w a l u i).Directed (metric (w i)) z := by
  have hp := hf.inside (w := w) i ht
  have hr := h.regular (i := i) hp rfl
  have hG := h.block i _ hp rfl
  have hb := oldCut_smooth a (hl.positive_local i z.2) (hl.smooth i).contDiffAt
  have hk := ratio_smooth (hl.positive_local i z.2) (hl.smooth i).contDiffAt
    (hu.smooth i).contDiffAt
  have hc := ratio_positive (hl.positive_local i z.2) (hu.positive_local i z.2)
  exact ⟨Graph.smooth (z := z) hb hk hc
    (fun j k => (metric_smooth (h.smooth i) j k).contDiffAt) hG.unit,
    hr,adapted (z := z) hb hk hc hG,Graph.affine (z := z) hb hk hr
    (h.jet hp rfl) (h.affine i _ hp rfl)⟩

theorem of_torsion (hl : Factor l) (hu : Factor u) (ho : IsOpen I) (h0 : 0 ∈ I)
    (hf : Fits a H I l u) (htor : ∀ i x v, (reversed w a l u i).torsion (metric (w i)) x v = 0) :
    Window ν W H I w (reversed w a l u) := by
  refine ⟨h.positive,h.depth,ho,h0,h.smooth,h.coherent,h.physical,
    fun i _ ht => h.directed hl hu hf i ht,
    fun i _ ht => hf.inside (w := w) i ht,fun _ _ => rfl,reversed_angle,
    fun i z ht => ?_,fun i z ht => ?_,htor,fun i j t x ht hx =>
      reversed_changes h.coherent (fun k y => h.directed hl hu hf k (z := (t,y)) ht) hx⟩
  · exact normal_negative (z := z) (ratio_positive (hl.positive_local i z.2)
      (hu.positive_local i z.2)) (h.block i _ (hf.inside (w := w) i ht) rfl)
  · rw [dotProduct_comm]
    exact potential_zero (z := z) (oldCut_smooth a (hl.positive_local i z.2)
      (hl.smooth i).contDiffAt) (ratio_smooth (hl.positive_local i z.2)
      (hl.smooth i).contDiffAt (hu.smooth i).contDiffAt) (h.axial i _ (hf.inside (w := w) i ht) rfl)

theorem torsion_zero (hl : Factor l) (hu : Factor u) (h0 : 0 ∈ I)
    (hf : Fits a H I l u) (i : Bool) (x : Plane) {B : Mat} {ρ : Plane → ℝ}
    (hR : Reading (metric (w i) ((reversed w a l u i).point (0,x)))
      (pdM (metric (w i)) ((reversed w a l u i).point (0,x)))
      a (localFactor l i) (localFactor u i) x B ρ) (v : Plane) :
    (reversed w a l u i).torsion (metric (w i)) x v = 0 := by
  have hp := hf.inside (w := w) (z := (0,x)) i h0
  exact hR.torsion_zero (hl.positive_local i x) (hu.positive_local i x)
    (hl.smooth i).contDiffAt (hu.smooth i).contDiffAt
    (h.regular hp rfl) (h.jet hp rfl) (h.affine i _ hp rfl) v

theorem window (hl : Factor l) (hu : Factor u) (ho : IsOpen I) (h0 : 0 ∈ I)
    (hf : Fits a H I l u) (hr : Readings w a l u) :
    Window ν W H I w (reversed w a l u) := by
  apply h.of_torsion hl hu ho h0 hf
  intro i x v
  obtain ⟨_,_,hR⟩ := hr i x
  exact h.torsion_zero hl hu h0 hf i x hR v

end OldSlab


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
