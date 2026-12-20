module

public import NullPenrose.Uniformization.BondiGraphRigidity
public import NullPenrose.Uniformization.BondiAboveCurrent

/-!
# Locality of the spacetime Maxwell hypotheses

Changing auxiliary metric coefficients outside a neighborhood of
the physical sheet preserves all Maxwell and energy conditions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder
namespace Light

open SachsGraph

variable {M N : Sachs.Metric} {X Y : Luminosity.Fields} {C : Cut}
  {W U : EM.TwoForm}

private lemma frozen_agree {z : Event} (h : M.Same N z) (m : M.Valid z) (n : N.Valid z) :
    freeze m = freeze n := by
  have he : (freeze m).g = (freeze n).g := by
    funext w
    apply ContinuousLinearMap.ext
    intro c
    apply ContinuousLinearMap.ext
    intro d
    exact h.g (Gaussian.projectAt w c) (Gaussian.projectAt w d)
  generalize freeze m = A,freeze n = B at *
  cases A
  cases B
  simp only at he
  subst_vars
  rfl

theorem PhysicalAbove.transfer (h : PhysicalAbove M X C W U) (hg : M.Agrees N C)
    (hX : X.g = M.slice) (hY : Y.g = N.slice) : PhysicalAbove N Y C W U := by
  have hF (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
      SachsGraph.metric X r (pt x) = SachsGraph.metric Y r (pt x) := by
    unfold SachsGraph.metric
    rw [hg.screen hX hY hr]
  have ht (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (u v : V3) :
      dyadFrame M r x u v = dyadFrame N r x u v := by
    unfold dyadFrame
    rw [hg.n hr]
  refine ⟨h.field,h.companion,?_,?_⟩
  · intro r x hr n u v hq ho c d hc hd
    have m := (hg.valid hr).mpr n
    have he := h.hodge r x hr m u v ((hF r x hr).symm ▸ hq) ho c d hc hd
    rwa [ht r x hr,frozen_agree (hg r x hr).atPoint m n] at he
  intro r x hr u v hq ho b hb
  have hf : future M (Sachs.point r x) b := by
    simp only [future,hg.g hr,hg.n hr]
    exact hb
  have he := h.causal r x hr u v ((hF r x hr).symm ▸ hq) ho b hf
  simp only [contracted,hg.g hr,hg.current hr,ht r x hr] at he
  exact he

end Light

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
