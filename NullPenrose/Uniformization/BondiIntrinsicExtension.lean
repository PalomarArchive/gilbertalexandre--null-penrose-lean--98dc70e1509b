module

public import NullPenrose.Uniformization.BondiIntrinsicCorrection
public import NullPenrose.Uniformization.BondiIntrinsicPressure
public import NullPenrose.Uniformization.BondiIntrinsicConstraints

/-!
# Eliminating below-graph hypotheses from the luminosity gauge

Above the largest initial radius the original fields are recovered
in every ambient direction. This keeps their differentiated falloff
unchanged. On the physical generators even the two sides of the
smooth transition have identical traces.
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

namespace Luminosity.Fields

open GeometricPullback

variable {X Y Z : Fields} {C : Cut} {b : ℝ}

lemma Same.join {z : Base3} (h : X.Same Z z) (g : Y.Same Z z) : X.Same Y z :=
  ⟨fun i j => (h.metric i j).trans (g.metric i j).symm,
    fun i => (h.connection i).trans (g.connection i).symm,h.pressure.trans g.pressure.symm,
    h.outgoing.trans g.outgoing.symm,h.incoming.trans g.incoming.symm,
    fun i => (h.mixed i).trans (g.mixed i).symm⟩

lemma Same.gauge {t : ℝ} {x : Sph} (h : X.Same Y (t,pt x)) (hy : Y.InGauge t x) :
    X.InGauge t x := by
  have he (i j : Idx) : (X.g i j).atPoint t x = (Y.g i j).atPoint t x := h.metric i j
  refine ⟨?_,?_,(GaugeExtension.density_congr he).trans hy.2.2.1,?_,?_⟩
  · exact fun i j => (he i j).trans ((hy.1 i j).trans (he j i).symm)
  · intro j
    simp only [he,hy.2.1]
  · simpa only [Coeff.atPoint,h.connection] using hy.2.2.2.1
  simpa only [Coeff.atPoint,h.mixed] using hy.2.2.2.2

namespace GaugeExtension

def restore (b : ℝ) (X Y : Fields) : Fields :=
  {blend b X Y with g := fun i j => Coeff.blend b (X.g i j) (Y.g i j)}

lemma restore_low (h : X.IdenticalAbove Y C) (hb : ∀ x : Sph, C.radius (pt x) ≤ b)
    (t : ℝ) (x : Sph) : (restore b X Y).Same Y (t,pt x) := by
  have H := blend_low h hb t x
  refine ⟨?_,H.connection,H.pressure,H.outgoing,H.incoming,H.mixed⟩
  intro i j
  apply Coeff.blend_low
  exact or_iff_not_imp_left.mpr fun ht =>
    (h t x ((hb x).trans (le_of_not_ge ht))).metric i j

lemma restore_high (X Y : Fields) (b : ℝ) (z : Base3) (hz : b + 1 ≤ z.1) :
    X.Same (restore b X Y) z :=
  ⟨fun _ _ => (Coeff.blend_high b _ _ _ hz).symm,
    fun _ => (Coeff.blend_high b _ _ _ hz).symm,(Coeff.blend_high b _ _ _ hz).symm,
    (Coeff.blend_high b _ _ _ hz).symm,(Coeff.blend_high b _ _ _ hz).symm,
    fun _ => (Coeff.blend_high b _ _ _ hz).symm⟩

end GaugeExtension

open GaugeExtension

theorem LuminosityAbove.extend (h : X.LuminosityAbove C) :
    ∃ a : ℝ, 0 < a ∧ (∀ x : Sph, a < C.radius (pt x)) ∧
      ∃ Y : Fields, X.IdenticalAbove Y C ∧ (∃ b : ℝ, ∀ z : Base3, b ≤ z.1 → X.Same Y z) ∧
        (∀ r > a, ∀ x : Sph, Y.InGauge r x) := by
  obtain ⟨a,ha,ha'⟩ := Sachs.Metric.Canonical.lower_radius C.smooth.continuous
    (fun x => C.positive (pt x))
  obtain ⟨ε,hε,hd⟩ := collar h
  obtain ⟨L⟩ := Sachs.Metric.Clip.exists C hε
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Sph).Nonempty from ⟨north,mem_univ _⟩)
    (C.smooth.continuous.comp continuous_pt).continuousOn
  let b := C.radius (pt x)
  have hb (y : Sph) : C.radius (pt y) ≤ b := hx (mem_univ y)
  have he := corrected_same L h
  have hf := restore_low he hb
  exact ⟨a,ha,ha',restore b X (corrected L X),fun t y ht => (he t y ht).join (hf t y),
    ⟨b+1,restore_high _ _ b⟩,fun t _ y => (hf t y).gauge (corrected_gauge L hd t y)⟩

end Luminosity.Fields

end NullPenrose.Uniformization.Bondi
end
