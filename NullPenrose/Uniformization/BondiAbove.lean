module

public import NullPenrose.Uniformization.BondiGenerators

/-!
# Luminosity constraints on the actual graph domain

The smooth extensions across the initial cut are in luminosity
gauge. They need not obey curvature or energy equations on the
unphysical side of the graph. Common constant-radius levels are
used only on the asymptotic end.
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

/-- The ambient smooth extension retains the angular gauge, and all
equations hold sufficiently far out on the common exterior. -/
structure Kinematics (X : Fields) (p : Ex) (a : ℝ) : Prop where
  positive : 0 < a
  symm : ∀ r > a, ∀ x : Sph, ∀ i j, (X.g i j).atPoint r x = (X.g j i).atPoint r x
  normal : ∀ r > a, ∀ x : Sph, ∀ j, ∑ i, pt x i * (X.g i j).atPoint r x = 0
  determinant : ∀ r > a, ∀ x : Sph, det2 (X.g.atRadius r) (pt x) = 2
  tangent : ∀ r > a, ∀ x : Sph, ∑ i, pt x i * (X.w i).atPoint r x = 0
  mixed : ∀ r > a, ∀ x : Sph, ∑ i, pt x i * (X.J i).atPoint r x = 0
  tail : ∃ b : ℝ, X.Solves p b

/-- The energy inequalities and equations are imposed only at points
between the prescribed initial graph and infinity, including the graph. -/
structure SolvesAbove (X : Fields) (p : Ex) (C : Cut) (a : ℝ) : Prop extends X.Kinematics p a where
  below : ∀ x : Sph, a < C.radius (pt x)
  outgoing : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → 0 ≤ X.j.atPoint r x
  incoming : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → 0 ≤ X.e.atPoint r x
  cone : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.square X.J r x ≤ 4 * r ^ 2 * (X.j.atPoint r x * X.e.atPoint r x)
  connection : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → ∀ i,
    2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x)
  luminosity : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r →
    X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x

variable {X : Fields} {p : Ex} {a r : ℝ} {C : Cut}

theorem Solves.kinematics (h : X.Solves p a) : X.Kinematics p a :=
  ⟨h.positive,h.symm,h.normal,h.determinant,h.tangent,h.mixed,a,h⟩

theorem Solves.above (h : X.Solves p a) (ha : ∀ x : Sph, a < C.radius (pt x)) :
    X.SolvesAbove p C a :=
  ⟨h.kinematics,ha,fun r x hr => h.outgoing r ((ha x).trans_le hr) x,
    fun r x hr => h.incoming r ((ha x).trans_le hr) x,
    fun r x hr => h.cone r ((ha x).trans_le hr) x,
    fun r x hr => h.connection r ((ha x).trans_le hr) x,
    fun r x hr => h.luminosity r ((ha x).trans_le hr) x⟩

namespace Kinematics

variable (h : X.Kinematics p a)

def exterior (h : X.Kinematics p a) := h.tail.choose

theorem solves : X.Solves p h.exterior := h.tail.choose_spec

include h

theorem covariant (hr : a < r) :
    @Covariant (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) := by
  let s := Sobolev.scale p
  exact covariant_of_entries (X.g.sky_extends p r) (h.symm r hr) (h.normal r hr)

theorem unit_area (hr : a < r) :
    @UnitArea (Sobolev.alpha p) (Sobolev.scale p) (X.g.sky p r) := by
  let s := Sobolev.scale p
  exact unit_area_of_entries (X.g.sky_extends p r) (h.covariant hr) (h.determinant r hr)

theorem deriv_covariant (hr : a < r) :
    @Covariant (Sobolev.alpha p) (Sobolev.scale p) (X.g.dot.sky p r) := by
  let s := Sobolev.scale p
  exact covariant_deriv (X.g.sky_deriv p r)
    (mem_of_superset (Ioi_mem_nhds hr) fun _ ht => h.covariant ht)

theorem w_tangent (hr : a < r) : TangentForm (X.w.atRadius r) :=
  ⟨X.w.regular r, h.tangent r hr⟩

theorem J_tangent (hr : a < r) : TangentForm (X.J.atRadius r) :=
  ⟨X.J.regular r, h.mixed r hr⟩

end Kinematics

end Luminosity.Fields

end NullPenrose.Uniformization.Bondi
end
