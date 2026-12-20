module

public import NullPenrose.Uniformization.BondiAboveProfiles
public import NullPenrose.Uniformization.BondiSpacetimeCanonical
public import NullPenrose.Uniformization.SachsDominant

/-!
# Bondi–Sachs measurements on a tilted domain

Only the angular gauge is continued into the collar below the initial
cut. The metric measurements and the dominant condition are required
from the graph onward. A large common exterior is obtained by
compactness of the initial sky.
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

variable (M : Metric)

structure RestrictionAbove (X : Fields) (C : Cut) (a : ℝ) : Prop where
  regular : M.Regular a
  metric : X.g = M.slice
  tangent : ∀ r > a, ∀ x : Sph, ∑ i, pt x i * (X.w i).atPoint r x = 0
  normal : ∀ r > a, ∀ x : Sph, ∑ i, pt x i * (X.J i).atPoint r x = 0
  connection : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → ∀ i,
    (X.w i).atPoint r x = M.connection r x i
  pressure : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.pressure.atPoint r x = M.pressure r x
  outgoing : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → 2 * X.j.atPoint r x = M.ricciLL r x
  mixed : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → ∀ i,
    (X.J i).atPoint r x = M.ricciLA r x i
  incoming : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.e.atPoint r x = M.einsteinLN r x

structure DominantAbove (C : Cut) : Prop where
  causal : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r →
    M.g (point r x) (M.current r x) (M.current r x) ≤ 0
  future : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r →
    M.g (point r x) (M.current r x) (ell + M.n (point r x)) ≤ 0

variable {M} {X : Fields} {C : Cut} {a b : ℝ}

theorem Restriction.above (h : M.Restriction X a) (C : Cut) (ha : ∀ x : Sph, a < C.radius (pt x)) :
    M.RestrictionAbove X C a :=
  ⟨h.regular,h.metric,fun _ hr => h.tangent hr,fun _ hr => h.mixed_tangent hr,
    fun r x hr => h.connection r ((ha x).trans_le hr) x,
    fun r x hr => h.pressure r ((ha x).trans_le hr) x,
    fun r x hr => h.outgoing r ((ha x).trans_le hr) x,
    fun r x hr => h.mixed r ((ha x).trans_le hr) x,
    fun r x hr => h.incoming r ((ha x).trans_le hr) x⟩

theorem Dominant.above (h : M.Dominant a) (C : Cut) (ha : ∀ x : Sph, a < C.radius (pt x)) :
    M.DominantAbove C :=
  ⟨fun r x hr => h.causal r ((ha x).trans_le hr) x,
    fun r x hr => h.future r ((ha x).trans_le hr) x⟩

theorem RestrictionAbove.far (h : M.RestrictionAbove X C a)
    (hab : a ≤ b) (hb : ∀ x : Sph, C.radius (pt x) ≤ b) : M.Restriction X b :=
  ⟨Canonical.shrink h.regular hab,h.metric,
    fun r hr x => h.connection r x ((hb x).trans hr.le),
    fun r hr x => h.pressure r x ((hb x).trans hr.le),
    fun r hr x => h.outgoing r x ((hb x).trans hr.le),
    fun r hr x => h.mixed r x ((hb x).trans hr.le),
    fun r hr x => h.incoming r x ((hb x).trans hr.le)⟩

theorem DominantAbove.far (h : M.DominantAbove C) (hb : ∀ x : Sph, C.radius (pt x) ≤ b) :
    M.Dominant b :=
  ⟨fun r hr x => h.causal r x ((hb x).trans hr.le),
    fun r hr x => h.future r x ((hb x).trans hr.le)⟩

theorem RestrictionAbove.exterior (h : M.RestrictionAbove X C a)
    (ha : ∀ x : Sph, a < C.radius (pt x)) :
    ∃ b, a < b ∧ (∀ x : Sph, C.radius (pt x) ≤ b) ∧ M.Restriction X b := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Sph).Nonempty from ⟨north,mem_univ _⟩)
    (C.smooth.continuous.comp continuous_pt).continuousOn
  have hb (y : Sph) : C.radius (pt y) ≤ C.radius (pt x) := hx (mem_univ y)
  exact ⟨C.radius (pt x),ha x,hb,h.far (ha x).le hb⟩

end Luminosity.Sachs.Metric

end NullPenrose.Uniformization.Bondi
end
