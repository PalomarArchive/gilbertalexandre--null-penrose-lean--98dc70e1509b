module

public import NullPenrose.Uniformization.BondiIntrinsicGeometry

/-!
# Initial expansion on the physical graph

Equality of angular traces suffices for the tangential divergence
of the graph vector, including on the lower boundary.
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

namespace Luminosity.Fields.IdenticalAbove

open GeometricPullback NullPenrose.Characteristic

variable {X Y : Fields} {C : Cut} (h : X.IdenticalAbove Y C)
include h

omit h in
lemma graphVector_smooth (X : Fields) (C : Cut) : ContDiff ℝ 1 (Compact.graphVector X C) := by
  have hl : ContDiff ℝ 2 (fun y => Real.log (C.radius y)) :=
    (C.smooth.of_le (by norm_num)).log (fun y => (C.positive y).ne')
  have hd := contDiff_pi.mp (contDiff_tgrad hl)
  have hg (i j : Idx) : ContDiff ℝ 1
      (fun v => (X.g i j).val (C.radius v,v) - sphere i j v) :=
    (((X.g i j).smooth.of_le (by simp)).comp
      ((C.smooth.of_le (by norm_num)).prodMk contDiff_id)).sub (by unfold sphere;fun_prop)
  exact contDiff_pi.mpr fun i => (hd i).sub
    ((ContDiff.sum fun j _ => (hg j i).mul (hd j)).sub
      ((ContDiff.sum fun j _ => hg j j).mul (hd i)))

lemma graphVector :
    (fun x => Compact.graphVector X C (pt x)) = fun x => Compact.graphVector Y C (pt x) := by
  funext x
  simp only [Compact.graphVector,(h _ x le_rfl).metric]

lemma direction (x : Sph) (i : Idx) :
    fderiv ℝ (Compact.graphVector X C) (pt x) (project (pt x) (basis i)) =
      fderiv ℝ (Compact.graphVector Y C) (pt x) (project (pt x) (basis i)) := by
  rw [← AngularFrame.D_trace i x ((graphVector_smooth X C).differentiable one_ne_zero _),
    ← AngularFrame.D_trace i x ((graphVector_smooth Y C).differentiable one_ne_zero _),h.graphVector]

lemma graphPressure (x : Sph) :
    Compact.graphPressure X C (pt x) = Compact.graphPressure Y C (pt x) := by
  have hv : Compact.graphVector X C (pt x) = Compact.graphVector Y C (pt x) :=
    congrFun h.graphVector x
  have he := h _ x le_rfl
  simp only [Compact.graphPressure,hv,h.direction x,h.kappa _ x le_rfl,he.connection,he.pressure]

end Luminosity.Fields.IdenticalAbove

end NullPenrose.Uniformization.Bondi
end
