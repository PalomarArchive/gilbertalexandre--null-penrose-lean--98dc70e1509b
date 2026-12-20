module

public import NullPenrose.Uniformization.BondiRestMetric

/-!
# The mixed equation in complete angular variables

The local differential identity for the intrinsic metric and its
connection determines a continuously matched momentum combination.
All cone and integrability assertions use the same transported fields.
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

def componentsAt (O : Observer) (v : ℝ → V3 → V3) (ω : RN.Angle) (s : ℝ) :=
  Momentum.project (axes ω) (pushOne O v (s,RN.sky ω))

def MixedEquation (O : Observer) (D : Gauge) (S : Expansion) (T : Radiation) :=
  ∀ (ω : RN.Angle) (s : ℝ), 0 < s → ∀ i : Fin 2,
    HasDerivAt (fun t => componentsAt O (D.connection O S) ω t i)
      (componentsAt O (D.mixedFlux O T) ω s i -
        (shape O D S ω s).trace * componentsAt O (D.connection O S) ω s i -
          divergenceShape O D S ω s i) s

namespace Rays

variable {O : Observer} {D : Gauge} {S : Expansion} {T : Radiation} (h : Rays O D S T)
variable (ω : RN.Angle) {s : ℝ}
include h

lemma momentum_rhs (hm : MixedEquation O D S T) (hs : 0 < s) (i : Fin 2) :
    HasDerivAt (fun t => h.smoothData.w ω t i)
      (Momentum.rhs ((h.ray ω).M s) ((h.ray ω).A s) (h.d ω s) (h.opticalJet ω s)
        (h.smoothData.w ω s) (h.smoothData.mixed ω s) i) s := by
  refine (hm ω s hs i).congr_deriv ?_
  rw [h.shape_trace ω hs,h.codazzi_eq ω hs,Matrix.trace_fin_two,Momentum.rhs]
  change h.smoothData.mixed ω s i - _ * h.smoothData.w ω s i - _ = _
  ring

lemma momentum (hm : MixedEquation O D S T) (hs : 0 < s) (i : Fin 2) :
    HasDerivAt (fun t => h.smoothData.γ ω t i)
      ((((h.ray ω).A s) *ᵥ (h.smoothData.columns ω s + h.smoothData.connection ω s)) i -
        Momentum.P ((h.ray ω).M s) (h.smoothData.mixed ω s) i) s := by
  have hp : ((h.ray ω).M s).det ≠ 0 := by rw [h.ray_matrix]; exact (h.positive ω hs.le).ne'
  have hv : (h.ray ω).A s 1 0 = (h.ray ω).A s 0 1 := by
    rw [h.A_eq ω hs]
    exact congrArg (fun M : M2 => M 0 1) (h.parallel_at ω hs)
  have hd := h.mixed_jet ω hs
  have ha := hasDerivAt_difference hp hv (h.derivative_M ω hs)
    (d := h.d ω) (dA := h.opticalJet ω s)
    (by rw [hd]; exact h.commute ω s) (h.momentum_rhs ω hm hs) i
  simp only [RN.Complete.γ,h.angular_identity,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Pi.add_apply,Pi.sub_apply]
  exact ha

theorem laws (hr : RegularFields S T) (hm : MixedEquation O D S T)
    (hf : ∀ y, IntegrableOn (fun t => D.flux O S T t y) (Ioi 0))
    (hi : Integrable (D.flat O S T) skyMeasure) : h.smoothData.toComplete.Laws where
  hp := h.pressure_cont hr
  continuous ω := h.gamma_continuous ω hr
  momentum ω _ hs _ i := h.momentum ω hm hs i
  decay := h.connection_decay
  cone ω _ hs _ := h.cone ω hs.le
  radial ω := h.radial_integrable ω hf
  angular := h.angular_integrable hr hi

end Rays

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
