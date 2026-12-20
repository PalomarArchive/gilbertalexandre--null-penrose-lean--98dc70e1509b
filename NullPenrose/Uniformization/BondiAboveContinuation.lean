module

public import NullPenrose.Uniformization.BondiAboveBlend

/-!
# Continuation of Bondi–Sachs measurements

The neighborhood of the physical sheet supplies smooth representatives.
Conversely, given any such measurements, a continuation exists that
preserves them on the sheet and agrees on the full ambient end.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Sachs.Metric

open GeometricPullback

variable {M N : Metric} {C : Cut} {a b : ℝ} {X Y : Fields}

theorem RegularAbove.measured (h : M.RegularAbove C) : ∃ X, M.Measured X C := by
  obtain ⟨a,N,ha,hN,hg⟩ := h.extend
  obtain ⟨b,_,hb,Y,H⟩ := Canonical.below_graph hN C.smooth.continuous ha
  refine ⟨{ Y with g := M.slice },h,rfl,?_,?_,?_,?_,?_⟩
  · intro r x hr i
    exact (H.connection r ((hb x).trans_le hr) x i).trans
      (congrFun (hg r x hr).connection.symm i)
  · intro r x hr
    exact (H.pressure r ((hb x).trans_le hr) x).trans (hg r x hr).pressure.symm
  · intro r x hr
    exact (H.outgoing r ((hb x).trans_le hr) x).trans (hg r x hr).ricciLL.symm
  · intro r x hr i
    exact (H.mixed r ((hb x).trans_le hr) x i).trans
      (congrFun (hg r x hr).ricciLA.symm i)
  intro r x hr
  exact (H.incoming r ((hb x).trans_le hr) x).trans (hg r x hr).einsteinLN.symm

lemma Measured.compatible (h : M.Measured X C) (g : N.Restriction Y a) (he : M.Agrees N C)
    (ha : ∀ x : Sph, a < C.radius (pt x))
    (t : ℝ) (x : Sph) (ht : C.radius (pt x) ≤ t) :
    X.Same Y (t,pt x) := by
  have hr := (ha x).trans_le ht
  have hs := he t x ht
  refine ⟨?_,?_,(h.pressure t x ht).trans (hs.pressure.trans (g.pressure t hr x).symm),?_,
    (h.incoming t x ht).trans (hs.einsteinLN.trans (g.incoming t hr x).symm),?_⟩
  · rw [h.metric,g.metric]
    exact he.slice ht
  · exact fun i => (h.connection t x ht i).trans
      ((congrFun hs.connection i).trans (g.connection t hr x i).symm)
  · exact mul_left_cancel₀ two_ne_zero
      ((h.outgoing t x ht).trans (hs.ricciLL.trans (g.outgoing t hr x).symm))
  exact fun i => (h.mixed t x ht i).trans
    ((congrFun hs.ricciLA i).trans (g.mixed t hr x i).symm)

lemma Restriction.blend (g : N.Restriction Y a) (b : ℝ)
    (he : ∀ r (x : Sph), (Fields.blend b X Y).Same Y (r,pt x)) :
    N.Restriction (Fields.blend b X Y) a :=
  ⟨g.regular,g.metric,fun r hr x i => ((he r x).connection i).trans (g.connection r hr x i),
    fun r hr x => (he r x).pressure.trans (g.pressure r hr x),
    fun r hr x => (congrArg (2 * ·) (he r x).outgoing).trans (g.outgoing r hr x),
    fun r hr x i => ((he r x).mixed i).trans (g.mixed r hr x i),
    fun r hr x => (he r x).incoming.trans (g.incoming r hr x)⟩

theorem Measured.extend (h : M.Measured X C) :
    ∃ (a : ℝ) (N : Metric) (Y : Fields), (∀ x : Sph, a < C.radius (pt x)) ∧
      N.Restriction Y a ∧ M.Agrees N C ∧ X.MatchesAbove Y C := by
  obtain ⟨s,hs,hs'⟩ := Canonical.lower_radius C.smooth.continuous
    (fun x => C.positive (pt x))
  obtain ⟨N,hN,he,b,hb⟩ := h.regular.continuation hs
  obtain ⟨a,_,ha,Y,g⟩ := Canonical.below_graph hN C.smooth.continuous hs'
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Sph).Nonempty from ⟨north,mem_univ _⟩)
    (C.smooth.continuous.comp continuous_pt).continuousOn
  let t := C.radius (pt x)
  have ht (y : Sph) : C.radius (pt y) ≤ t := hx (mem_univ y)
  have G := g.blend t (Fields.blend_low (h.compatible g he ha) ht)
  refine ⟨a,N,Fields.blend t X Y,ha,G,he,h.compatible G he ha,?_,max b (t+1),?_⟩
  · intro r y hr
    rw [h.metric,G.metric]
    exact he.inner hr
  intro z hz
  apply Fields.blend_high ((le_max_right _ _).trans hz)
  rw [h.metric,g.metric]
  exact (hb (z.1,0,z.2) ((le_max_left _ _).trans hz)).angular

end Luminosity.Sachs.Metric

end NullPenrose.Uniformization.Bondi
end
