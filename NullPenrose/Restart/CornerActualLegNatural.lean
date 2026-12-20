module

public import NullPenrose.Restart.CornerActualLegBoost
public import NullPenrose.Characteristic.QuasilinearUpperWindow

/-!
# The reversed graph frame agrees on global stereographic overlaps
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

variable {i j : Bool} {x : Plane} {t : ℝ}

theorem normal_change {L L' : LegJet Spacetime} {g g' : Spacetime → Mat}
    (h : L.Directed g (t,x)) (h' : L'.Directed g' (t,angleChange i j x))
    (ha : x ∈ Stereo.Global.overlap i j)
    (hp : L.point (t,x) ∈ Stereo.Global.domain i j)
    (hg : g (L.point (t,x)) = pullMetric (Stereo.Φ i j) g' (L.point (t,x)))
    (he : ∀ᶠ y in 𝓝 x, ∀ s, L'.point (s,angleChange i j y) = Stereo.Φ i j (L.point (s,y))) :
    L'.normal (t,angleChange i j x) =
      fderiv ℝ (Stereo.Φ i j) (L.point (t,x)) (L.normal (t,x)) := by
  have hd := (Stereo.Global.smooth hp).differentiableAt (by simp)
  have hv : L'.tangent (t,angleChange i j x) =
      fderiv ℝ (Stereo.Φ i j) (L.point (t,x)) (L.tangent (t,x)) := by
    have ht := hd.hasFDerivAt.comp_hasDerivAt
      (f := fun s => L.point (s,x)) t (LegJet.along h.smooth.point)
    exact (LegJet.along h'.smooth.point).unique (ht.congr_of_eventuallyEq
      (Eventually.of_forall he.self_of_nhds))
  have hs := h'.adapted
  have hu := Normal.dual_unit hs.symm hs.unit hs.null hs.orthogonal hs.opposite hs.immersion
  apply Normal.unique hs.symm hu hs.null hs.orthogonal hs.opposite
  rw [he.self_of_nhds t,hv]
  have ho := h.adapted.opposite
  refine ⟨?_,?_,fun v => ?_⟩
  · rw [pair_pull hd hg,ho.null]
  · rw [pair_pull hd hg,ho.normalized]
  · obtain ⟨w,rfl⟩ := angleChange_deriv ha v
    rw [screenMap_natural (h.smooth.point.differentiableAt (by simp))
      (h'.smooth.point.differentiableAt (by simp))
      ((angleChange_smooth ha).differentiableAt (by simp)) hd (he.mono fun _ hy => hy t),
      pair_pull hd hg,ho.orthogonal]

/-- Pulling back the two boost factors independently keeps their ratio
and the upper level compatible on both stereographic charts. -/
def localFactor (l : Stereo.Sphere → ℝ) (i : Bool) : Plane → ℝ :=
  l ∘ Stereo.point i

def reversed (w : Bool → Slice → Value) (a : ℝ) (l u : Stereo.Sphere → ℝ)
    (i : Bool) : LegJet Spacetime :=
  leg (metric (w i)) (oldCut a (localFactor l i)) (ratio (localFactor u i) (localFactor l i))

variable {w : Bool → Slice → Value} {a : ℝ} {l u : Stereo.Sphere → ℝ}

theorem reversed_angle (i : Bool) (z : Parameters) :
    (fromChart ((reversed w a l u i).point z)).2.2 = z.2 := by
  simp only [reversed,leg,point,from_to]

theorem point_change (ha : x ∈ Stereo.Global.overlap i j) :
    (reversed w a l u j).point (t,angleChange i j x) =
      Stereo.Φ i j ((reversed w a l u i).point (t,x)) := by
  simp only [reversed,leg,point,Stereo.change_mk]
  have hm : Stereo.point j (angleChange i j x) = Stereo.point i x :=
    Stereo.point_angular j ha
  simp only [height,oldCut,ratio,localFactor,Function.comp_apply,hm]
  rfl

theorem reversed_changes (hw : Stereo.Global.Coherent w)
    (hs : ∀ i x, (reversed w a l u i).Directed (metric (w i)) (t,x))
    (ha : x ∈ Stereo.Global.overlap i j) :
    (reversed w a l u j).point (t,angleChange i j x) =
      Stereo.Φ i j ((reversed w a l u i).point (t,x)) ∧
    (reversed w a l u j).normal (t,angleChange i j x) =
      fderiv ℝ (Stereo.Φ i j) ((reversed w a l u i).point (t,x))
        ((reversed w a l u i).normal (t,x)) := by
  have hp : (reversed w a l u i).point (t,x) ∈ Stereo.Global.domain i j := by
    change (fromChart _).2.2 ∈ Stereo.Global.overlap i j
    rw [reversed_angle]
    exact ha
  exact ⟨point_change ha,normal_change (hs i x) (hs j _) ha hp (hw.pair hp).1
    (((Stereo.Global.overlap_open i j).eventually_mem ha).mono fun _ hy _ => point_change hy)⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
