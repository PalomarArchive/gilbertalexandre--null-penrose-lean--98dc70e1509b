module

public import NullPenrose.ShearedComplete.CutRadiation

/-!
# # The complete charged inequality from bounded electric flux

The bound requires neither angular decay rates for the Maxwell current
nor an a priori weak solution of the infinite fitting problem. Smooth
fits of the compensated truncations suffice.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Radiation

open NullPenrose.ChargedPenrose

/-- Differential equations on compact strips and a uniform bound on r²P.
In particular there is no decay hypothesis on derivatives of the current. -/
structure FluxData (A : Radiation) (S : D3Smooth) : Prop where
  smooth : ContDiff ℝ 2 A.star
  transport : A.Closed S.toComplete
  cone : ∀ ω s, 0 < s → s ∉ (S.X ω).cuts → A.Cone S.toComplete ω s
  bounded : ∃ C, Cut.Bounded S A C

namespace FluxData

variable {S : D3Smooth} {A : Radiation} {C : ℝ} (h : A.FluxData S)
  (hl : S.toComplete.Laws) (hp : S.toComplete.InitialPressure)

open Cut

include h hl hp

theorem voltage_bound (θ : Voltage) :
    (1-θ.val^2)*S.toComplete.area + 2*θ.val*A.netCharge S.toComplete ≤
      2*S.toComplete.energy := by
  obtain ⟨C,hC⟩ := h.bounded
  let F (t : ℝ) := 2*S.toComplete.energy + C^2/t
  have ht : Tendsto F atTop (𝓝 (2*S.toComplete.energy)) := by
    simpa only [F,id_eq,add_zero] using
      (tendsto_const_nhds (x := 2*S.toComplete.energy)).add
        ((tendsto_const_nhds (x := C^2)).div_atTop tendsto_id)
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact ((Cut.truncate S A T).bound (augment S T C) (Cut.regular S A T h.smooth) θ
    (Cut.laws C hl hT) hp (fun Z => Cut.verified hT h.smooth h.transport hC h.cone Z)).trans
      (Cut.energy C hl hT)


theorem charged_bound {Q : ℝ} (hq : Q = A.netCharge S.toComplete) (hQ : 0 ≤ Q) :
    mCharged 0 Q S.toComplete.area ≤ S.toComplete.energy := by
  subst Q
  obtain ⟨θ,he⟩ := optimized hQ (Complete.area_pos (S := S.toComplete) S.layered.cancellation)
  linarith [h.voltage_bound hl hp θ]

end FluxData

end Radiation

end RN


end

end NullPenrose.ShearedFit
