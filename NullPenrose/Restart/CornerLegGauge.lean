module

public import NullPenrose.Restart.CornerLegWindow
public import NullPenrose.Restart.CornerDevelopment
public import NullPenrose.Characteristic.LegPropagation

/-!
# The gauge errors vanish on the joined characteristic targets
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Einstein

open scoped Matrix.Norms.Operator

open Stereo (axisSection)
open GaugeData.Leg (NullBlock Comparison)
open Leg (Parameters)

variable {B : GaugeData} {ν U V : ℝ} {K : Set Plane} {Z W : Set Slice}
    {F₀ : Face → Slice → Value} {g : Slice → Value} {q : Coord} {p : Slice}

theorem Targets.restrict (h : Targets B ν F₀ Z) (hw : IsOpen W) (hi : W ⊆ Z) :
    Targets B ν F₀ W := by
  refine ⟨h.smooth,?_,fun s z hz => h.canonical _ _ (hi hz),
    fun x hx => h.meet x (hi hx), fun s x hx => h.low _ _ (hi hx)⟩
  intro s
  have ht := h.leg s
  have hs : axisSection s.n W ⊆ axisSection s.n Z := fun _ hp => ⟨hp.1,hi hp.2⟩
  exact ⟨fun _ hq => Stereo.axis_through hw hq,
    fun _ hq => ht.prescription _ (hs hq),fun _ hq => ht.constraints _ (hs hq),
    fun _ hq => ht.potential _ (hs hq)⟩

namespace SolvedPair

variable (h : SolvedPair B ν F₀ g W)
include h

theorem fields (s : Face) (hq : q ∈ axisSection s.n W) :
    metric g q = metric (F₀ s) q ∧ potential g q = potential (F₀ s) q := by
  simpa only [to_from] using And.intro (h.point s hq).metric (h.point s hq).potential

theorem derivative (s : Face) (hq : q ∈ axisSection s.n W) :
    (∀ i, i ≠ s.n → pdM (metric g) q s.n s.t i = pdM (metric (F₀ s)) q s.n s.t i) ∧
    pdA (potential g) q s.n s.t = pdA (potential (F₀ s)) q s.n s.t := by
  simpa only [to_from] using And.intro (h.point s hq).shift (h.point s hq).electric

variable (ht : Targets B ν F₀ W)
include ht

theorem block (s : Face) (hq : q ∈ axisSection s.n W) : NullBlock s.n s.t (metric g q) := by
  rw [(h.fields s hq).1]
  exact ((ht.leg s).prescription _ hq).block

theorem generator_gauge (s : Face) (hq : q ∈ axisSection s.n W) :
    B.C (metric g) q s.t = 0 := by
  have hp := (ht.leg s).prescription _ hq
  have hb := GaugeData.Leg.blockJet (metric_smooth h.smooth) (fun _ => metric_symm _)
    (fun _ hz => h.block ht s hz) hq ((ht.leg s).through _ hq)
  have hc : Comparison s.n s.t B q (metric g q) (pdM (metric g) q) (pdM (metric (F₀ s)) q)
      (potential g q) (pdA (potential g) q) (pdA (potential (F₀ s)) q) := by
    refine ⟨hp.product,hb,?_,?_,?_⟩
    · rw [(h.fields s hq).1,(h.fields s hq).2]
      exact hp.gauge
    · simpa only [to_from] using (h.point s hq).tangent
    simpa only [to_from] using (h.point s hq).form
  rw [GaugeData.C,hc.generator,(h.derivative s hq).1 _ s.distinct.symm,hp.affine,neg_zero]

theorem corner_gauge (s : Face) (hq : q ∈ axisSection s.n W) (he : q s.t = 0) :
    B.C (metric g) q s.n = 0 := by
  have h' := h.generator_gauge ht s.opposite (q := q) ⟨he,hq.2⟩
  rwa [Face.t,Face.opposite_opposite] at h'

theorem reduced_at (s : Face) (hq : q ∈ axisSection s.n W) :
    ReducedAt (metric g) (exterior (potential g)) ν
      (B.C (metric g)) (B.Υ (metric g) (potential g)) q := by
  have hi := system_iff B ν h.smooth (fromChart q)
    (by rw [to_from]; exact (h.block ht s hq).unit)
  rw [to_from] at hi
  exact hi.mpr (h.axis s _ hq.2 (by rw [to_from]; exact hq.1)).equation

/-- Along either leg E4 has zero initial value, by applying the generator
identity on the other leg. No condition on the free transverse jets is needed. -/
theorem vanishing (hw : Window W Z U V K) (s : Face) :
    ∀ q ∈ axisSection s.n W, B.C (metric g) q = 0 ∧ B.Υ (metric g) (potential g) q = 0 :=
  GaugeData.Leg.propagate (metric_smooth h.smooth) (metric_smooth (ht.smooth s))
    (fun _ => metric_symm _) (fun _ => metric_symm _)
    (potential_smooth h.smooth) (potential_smooth (ht.smooth s))
    (ht.leg s).through (fun _ hq => hw.update s hq)
    (ht.leg s).prescription (ht.leg s).constraints
    (fun _ hq => (h.fields s hq).1) (fun _ hq => (h.fields s hq).2)
    (fun _ hq => (h.derivative s hq).1) (fun _ hq => (h.derivative s hq).2)
    (fun _ hq => h.reduced_at ht s hq) (fun _ hq => h.corner_gauge ht s hq)

theorem initial (hw : Window W Z U V K) : Initial B ν g W := by
  apply (axis_iff h.smooth).mpr
  intro p hp ha
  have hx : ∃ s : Face, toChart p s.n = 0 := by
    rcases ha with h₁|h₂
    · exact ⟨.u,h₁⟩
    exact ⟨.v,h₂⟩
  obtain ⟨s,hs⟩ := hx
  have hh : toChart p ∈ axisSection s.n W := ⟨hs,by rwa [from_to]⟩
  have hz := h.vanishing ht hw s _ hh
  refine ⟨(h.block ht s hh).unit,?_,h.reduced_at ht s hh,hz.1,hz.2⟩
  have he := face_point hs
  have hc := ht.canonical s (s.forget p) (he.symm ▸ hp)
  rw [he,← (h.axis s _ hp hs).value] at hc
  rw [show GaugeWave.tensor (metric g) p = symbol (p,g p) from symbol_eq g p]
  exact hc

end SolvedPair

theorem Targets.prepare (h : Targets B ν F₀ Z) (hu : 0 ≤ U) (hv : 0 ≤ V) (hk : IsCompact K)
    (ho : IsOpen Z) (hs : slab U V K ⊆ Z) :
    ∃ (W : Set Slice) (g : Slice → Value), Window W Z U V K ∧
      SolvedPair B ν F₀ g W ∧ Initial B ν g W := by
  obtain ⟨W,hw⟩ := window hu hv hk ho hs
  obtain ⟨g,hg⟩ := h.solved hw
  exact ⟨W,g,hw,hg,hg.initial (h.restrict hw.opened hw.subset) hw⟩

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
