module

public import NullPenrose.Restart.ExtensionFocusOptics
public import NullPenrose.Restart.ExtensionFocusMetric

/-!
# Reduction of the first null constraint to a scalar equation

The field strength here is the exterior derivative of the original potential.
Its stress along the generator scales by the inverse screen factor. This
accounts for the exponential source in the focusing equation.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData GaugeData.Leg

namespace ExtensionFocus

set_option maxHeartbeats 500000

variable {u v i j : Index} {G : Mat} {H : Index → Mat}
  {g : Coord → Mat} {p : Coord} {Ω : Set Coord} {f : Coord → ℝ}

section
variable (A : Axis u v g Ω) (hf : ContDiff ℝ ∞ f) (hp : p ∈ Ω)
include A hf hp

theorem outgoing_shift :
    outgoing u v (conformal u v g f) p = outgoing u v g p + 2 * pd v f p :=
  expansion_shift (A.jet p hp) (A.affine p hp) (Real.exp_ne_zero (2 * f p))
    ((A.conformal hf).jet p hp) ((A.conformal hf).affine p hp)
    (fun _ hi _ hj => pdM_scaled A.smooth hf p v hi hj)

theorem pd_outgoing :
    pd v (outgoing u v (conformal u v g f)) p =
      pd v (outgoing u v g) p + 2 * pd v (pd v f) p := by
  have h := Directional.of_smooth (p := p) (pd_smooth hf v) v
  rw [two_mul]
  exact (A.through p hp).equal (A.jet p hp).distinct.symm
    ((A.conformal hf).outgoing_directional hp) ((A.outgoing_directional hp).add (h.add h))
    (fun q hq => (outgoing_shift A hf hq).trans (by rw [two_mul])) hp

theorem square_shift_at :
    opticalSquare u v (conformal u v g f p) (pdM (conformal u v g f) p) =
      opticalSquare u v (g p) (pdM g p) +
        2 * pd v f p * outgoing u v g p + 2 * pd v f p ^ 2 :=
  square_shift (A.jet p hp) (A.affine p hp) (Real.exp_ne_zero (2 * f p))
    ((A.conformal hf).jet p hp)
    (fun _ hi _ hj => pdM_scaled A.smooth hf p v hi hj)

omit hf in
theorem stress_shift (f : Coord → ℝ) (a : Coord → Coord) :
    stress (conformal u v g f p) (exterior a p) v v =
      Real.exp (-2 * f p) * stress (g p) (exterior a p) v v := by
  rw [neg_mul,Real.exp_neg]
  exact scale_stress (A.jet p hp).toNullBlock (Real.exp_ne_zero _) _ (exterior_diagonal a p v)

theorem residual_on_axis (a : Coord → Coord) (ν : ℝ) :
    EinsteinResidual (conformal u v g f) a ν p v v =
      EinsteinResidual g a ν p v v -
      2 * (pd v (pd v f) p + pd v f p ^ 2 + outgoing u v g p * pd v f p) -
      (Real.exp (-2 * f p) - 1) * stress (g p) (exterior a p) v v := by
  rw [(A.conformal hf).einstein hp,A.einstein hp,pd_outgoing A hf hp,
    square_shift_at A hf hp,stress_shift A hp]
  ring

end

theorem residual (B : ExtensionMomentum.Frame g Ω) (hf : ContDiff ℝ ∞ f)
    (a : Coord → Coord) (ν : ℝ) (hp : p ∈ Ω) :
    EinsteinResidual (vary g f) a ν p 1 1 =
      EinsteinResidual g a ν p 1 1 -
      2 * (pd 1 (pd 1 f) p + pd 1 f p ^ 2 + Leg.expansion 0 1 (g p) (pdM g p) 1 * pd 1 f p) -
      (Real.exp (-2 * f p) - 1) * stress (g p) (exterior a p) 1 1 :=
  residual_on_axis (axis B) hf hp a ν

end ExtensionFocus

end NullPenrose.ShearedFit.RN.Pulse.Development
