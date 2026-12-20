module

public import NullPenrose.Characteristic.QuasilinearUpperOverlap
public import NullPenrose.Characteristic.QuasilinearUpperPhysicalData

/-!
# Compatibility of the coordinates on the angular overlap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat Event)
open scoped Matrix.Norms.Operator

variable {ν W H : ℝ} {I : Set ℝ} {w : Bool → Slice → Value}
    {L R : Bool → LegJet Spacetime} {i j : Bool} {x : Plane} {q : Slice}
    {z : Parameters} {p : Spacetime} {s t : ℝ}

theorem recover_regular {E : Event} (h : E ∈ usable i) :
    ContDiffAt ℝ ∞ (recover i) E :=
  ((RadialChart.coords_smooth (pole i)).contDiffAt
    ((RadialChart.patch_open _).mem_nhds h.2)).comp _ (project_smooth h.1)

theorem recover_domain {E : Event} (h : E ∈ usable i) (h' : E ∈ usable j) :
    recover i E ∈ Global.domain i j := by
  change RadialChart.chart (pole i) (recover i E) ∈ RadialChart.patch (pole j)
  rw [recover,Function.comp_apply,RadialChart.chart_coords (pole_sq i) (project_unit h.1) h.2]
  exact h'.2

theorem transforms.lift (h : transforms i j L t x)
    (hp : (L i).point (t,x) ∈ Global.domain i j) :
    ((L j).map (embed j)).point (t,angleChange i j x) =
      ((L i).map (embed i)).point (t,x) ∧
    ((L j).map (embed j)).normal (t,angleChange i j x) =
      ((L i).map (embed i)).normal (t,x) := by
  simp only [LegJet.map,Function.comp_apply,h.1,h.2]
  exact ⟨GaugeExtension.same_event hp,GaugeExtension.d_event hp _⟩

theorem LegJet.mixed_congr {A B : LegJet Event} {y : Plane}
    (ha : A.Smooth (0,x)) (hb : B.Smooth (0,y))
    (he : ∀ᶠ t in 𝓝 (0:ℝ), A.normal (t,x) = B.normal (t,y)) :
    A.mixed x = B.mixed y :=
  (along ha.normal).unique ((along hb.normal).congr_of_eventuallyEq he)

abbrev coords (L R : Bool → LegJet Spacetime) (i : Bool) := coordinate i (L i) (R i)
abbrev space (L R : Bool → LegJet Spacetime) (i : Bool) := ambient i (L i) (R i)
abbrev chart (L R : Bool → LegJet Spacetime) (i : Bool) := change (coords L R i)

variable {d : ℝ}

namespace Short

variable (h : Short w L R d)
include h

theorem zero : (0:ℝ) ∈ Ioo (-d) d := ⟨neg_lt_zero.mpr h.positive,h.positive⟩

theorem represents (i : Bool) (hz : z.1 ∈ Ioo (-d) d) (hx : z.2 ∈ disk) :
    Represents (coords L R i) .v (R i) z :=
  represents_short i ((isOpen_ball.eventually_mem hx).mono (h.compatible i))
    (h.directed i _ _ hz hx).smooth

variable (hw : Window ν W H I w L)
include hw

theorem long (i : Bool) (hz : z.1 ∈ I) (hx : z.2 ∈ disk) :
    Represents (coords L R i) .u (L i) z :=
  represents_long i ((isOpen_ball.eventually_mem hx).mono (h.compatible i))
    (hw.directed i z hz).smooth

theorem smooth (i : Bool) (hu : q.1 ∈ Ioo (-d) d) (hv : q.2.1 ∈ I) (hx : q.2.2 ∈ disk) :
    ContDiffAt ℝ ∞ (space L R i) q :=
  ambient_smooth i (hw.directed i _ hv).smooth (h.directed i _ _ hu hx).smooth
    (h.compatible i _ hx).left (h.compatible i _ hx).right

theorem same_space (hu : q.1 ∈ Ioo (-d) d) (hv : q.2.1 ∈ I) (hx : q.2.2 ∈ disk)
    (ha : q.2.2 ∈ Global.overlap i j) (hy : angleChange i j q.2.2 ∈ disk) :
    space L R j (cover.change i j q) = space L R i q := by
  rcases q with ⟨u,v,x⟩
  change x ∈ disk at hx
  change x ∈ Global.overlap i j at ha
  change angleChange i j x ∈ disk at hy
  have hl (t : ℝ) (ht : t ∈ I) :=
    transforms.lift (L := L) (i := i) (j := j) (t := t) (x := x)
      (hw.changes _ _ t _ ht ha) (hw.domain i ha t)
  have hr (t : ℝ) (ht : t ∈ Ioo (-d) d) :=
    (h.changes i j t x ht hx ha hy).lift (h.domain i j t x ht hx ha hy)
  have hm := LegJet.mixed_congr
    ((h.compatible j _ hy).left.map (embed_smooth j).contDiffAt)
    ((h.compatible i _ hx).left.map (embed_smooth i).contDiffAt)
    ((hw.opened.eventually_mem hw.zero).mono fun t ht => (hl t ht).2)
  change space L R j (u,v,angleChange i j x) = space L R i (u,v,x)
  simp only [space,ambient,LegJet.blend,(hl v hv).1,(hl v hv).2,(hl 0 hw.zero).1,
    (hl 0 hw.zero).2,(hr u hu).1,(hr u hu).2,(hr 0 h.zero).2,hm]

theorem transform (hu : q.1 ∈ Ioo (-d) d) (hv : q.2.1 ∈ I) (hx : q.2.2 ∈ disk)
    (ha : q.2.2 ∈ Global.overlap i j) (hy : angleChange i j q.2.2 ∈ disk)
    (hi : space L R i q ∈ usable i) (hj : space L R j (cover.change i j q) ∈ usable j) :
    coords L R i q ∈ Global.domain i j ∧
      Φ i j (coords L R i q) = coords L R j (cover.change i j q) := by
  have he := h.same_space hw hu hv hx ha hy
  rw [he] at hj
  refine ⟨recover_domain hi hj,?_⟩
  change Φ i j (recover i (space L R i q)) = recover j (space L R j (cover.change i j q))
  rw [he,recover_change j hi]

end Short

end NullPenrose.Characteristic.Goursat.Crossing.Upper
