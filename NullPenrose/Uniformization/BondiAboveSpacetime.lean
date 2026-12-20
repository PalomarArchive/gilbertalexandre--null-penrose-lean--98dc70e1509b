module

public import NullPenrose.Uniformization.BondiAboveConstraints
public import NullPenrose.Uniformization.BondiFalloff

/-!
# From the Einstein current on the graph to luminosity dynamics

A common exterior suffices for the weighted integrals. At smaller
radii the equations and the energy condition are supplied by the metric
on the physical sheet alone.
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

variable {M : Metric} {X : Fields} {p : Ex} {a b : ℝ} {C : Cut}

theorem FiniteEnergy.far (he : FiniteEnergy X p a) (hab : a ≤ b) : FiniteEnergy X p b :=
  ⟨he.distribution,he.metric.mono_set (Ioi_subset_Ioi hab),
    he.flux.mono_set (Ioi_subset_Ioi hab),he.incoming.mono_set (Ioi_subset_Ioi hab)⟩

namespace RestrictionAbove

variable (H : M.RestrictionAbove X C a) (hd : M.DominantAbove C)
  (ha : ∀ x : Sph, a < C.radius (pt x)) (he : FiniteEnergy X p b)
include H hd ha he

theorem far_solution : ∃ t, M.Restriction X t ∧ X.Solves p t := by
  obtain ⟨s,hs,hcs,_⟩ := H.exterior ha
  have hc (x : Sph) : C.radius (pt x) ≤ max s b := (hcs x).trans (le_max_left _ _)
  have R := H.far (hs.le.trans (le_max_left s b)) hc
  exact ⟨max s b,R,R.solves (hd.far hc) (he.far (le_max_right _ _))⟩

theorem solves : X.SolvesAbove p C a := by
  obtain ⟨t,_,ht⟩ := H.far_solution hd ha he
  obtain ⟨u,_,hu,Y,g⟩ := Canonical.below_graph H.regular C.smooth.continuous ha
  have hg : RegularMetric X.g a := H.metric.symm ▸ H.regular.metric
  have k := H.agreement g hu
  refine ⟨⟨hg.start,hg.symm,hg.normal,hg.determinant,H.tangent,H.normal,t,ht⟩,ha,
    fun _ x hr => (cone g k ((hu x).trans_le hr) hr hd).1,
    fun _ x hr => (cone g k ((hu x).trans_le hr) hr hd).2.1,
    fun _ x hr => (cone g k ((hu x).trans_le hr) hr hd).2.2,
    fun _ x hr => connection_equation g k ((hu x).trans_le hr) hr,
    fun _ x hr => luminosity_equation g k ((hu x).trans_le hr) hr⟩

end RestrictionAbove

end Luminosity.Sachs.Metric

theorem Rest.Affine.Falloff.solvesAbove {X : Fields} {M : Sachs.Metric} {a : ℝ} {C : Cut}
    (P : Falloff X) (p : Ex) (H : M.RestrictionAbove X C a) (hd : M.DominantAbove C)
    (ha : ∀ x : Sph, a < C.radius (pt x)) :
    X.SolvesAbove p C a :=
  H.solves hd ha (P.energy p a)

end NullPenrose.Uniformization.Bondi
end
