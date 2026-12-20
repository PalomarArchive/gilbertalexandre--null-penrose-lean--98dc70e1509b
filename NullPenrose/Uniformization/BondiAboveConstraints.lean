module

public import NullPenrose.Uniformization.BondiAboveAgreement

/-!
# Einstein constraints on the closed physical sheet

Choose smooth representatives directly from the metric, down to a
slightly smaller radius. The geometric identities on these representatives
transfer to any fields measured on the graph domain. The sign argument
uses the current only at the point under consideration.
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

namespace Luminosity.Sachs.Metric.RestrictionAbove

variable {M : Metric} {a b r : ℝ} {C : Cut} {X Y : Fields} {x : Sph}

lemma agreement (h : M.RestrictionAbove X C a)
    (g : M.Restriction Y b) (hb : ∀ y : Sph, b < C.radius (pt y)) :
    X.Agree Y C :=
  ⟨h.metric.trans g.metric.symm,
    fun i t y ht => (h.connection t y ht.le i).trans (g.connection t ((hb y).trans ht) y i).symm,
    fun t y ht => (h.pressure t y ht.le).trans (g.pressure t ((hb y).trans ht) y).symm,
    fun t y ht => mul_left_cancel₀ two_ne_zero
      ((h.outgoing t y ht.le).trans (g.outgoing t ((hb y).trans ht) y).symm),
    fun t y ht => (h.incoming t y ht.le).trans (g.incoming t ((hb y).trans ht) y).symm,
    fun i t y ht => (h.mixed t y ht.le i).trans (g.mixed t ((hb y).trans ht) y i).symm⟩

variable (g : M.Restriction Y b) (k : X.Agree Y C)
  (hr : b < r) (hx : C.radius (pt x) ≤ r)
include g k hr hx

lemma connection_equation (i : Idx) :
    2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x) := by
  have hd : (X.w.dot i).atPoint r x = (Y.w.dot i).atPoint r x :=
    (k.connection i).radial.value hx
  have he : Sobolev.tangentD i (X.kappa r) (pt x) =
      Sobolev.tangentD i (Y.kappa r) (pt x) := k.acceleration.tangent hx i
  rw [(k.connection i).value hx, hd, he, (k.mixed i).value hx, g.connection_equation hr,
    Fields.divShear,Fields.divShear,k.metric]

lemma luminosity_equation :
    X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x := by
  rw [k.z.radial.value hx,k.kappa_eq hx,k.z.value hx,k.div_eq hx,k.square_w hx,k.incoming.value hx,
    g.luminosity_equation hr,Fields.curvature,Fields.curvature,k.metric]

lemma cone (hd : M.DominantAbove C) :
    0 ≤ X.j.atPoint r x ∧ 0 ≤ X.e.atPoint r x ∧
      X.square X.J r x ≤ 4 * r ^ 2 * (X.j.atPoint r x * X.e.atPoint r x) := by
  rw [k.outgoing.value hx,k.incoming.value hx,k.square_J hx]
  have ht := hd.future r x hx
  rw [g_add',(g.regular.current_null_pair hr x).1,(g.regular.current_null_pair hr x).2] at ht
  have hc := hd.causal r x hx
  rw [g.regular.current_norm hr] at hc
  have hp : 0 ≤ M.ricciLL r x * M.einsteinLN r x := by
    linarith only [hc,g.regular.transverse_nonneg hr x]
  have hs : 0 ≤ M.ricciLL r x ∧ 0 ≤ M.einsteinLN r x := by
    rcases mul_nonneg_iff.mp hp with h | h
    · exact h
    constructor <;> linarith
  refine ⟨by linarith only [hs.1,g.outgoing r hr x],(g.incoming r hr x).symm ▸ hs.2,?_⟩
  rw [g.transverse_norm hr,← g.outgoing r hr,← g.incoming r hr] at hc
  have hpos := g.regular.start.trans hr
  field_simp at hc
  linarith only [hc]

end Luminosity.Sachs.Metric.RestrictionAbove

end NullPenrose.Uniformization.Bondi
end
