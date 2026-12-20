module

public import NullPenrose.ShearedComplete.D3Infinity

/-!
# Bounded radiative Maxwell tails and absolute convergence of their row insertions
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


/-- The components of the tangential Maxwell current in the chosen
comparison frame. For an appended Coulomb end the field is zero. -/
structure TailCurrent where
  field : ℝ → Plane
  continuous : Continuous field
  bounded : ∀ i, ∃ C : ℝ, ∀ s, 0 ≤ s → ‖field s i‖ ≤ C

namespace TailCurrent

def empty : TailCurrent where
  field _ := 0
  continuous := continuous_const
  bounded := fun _ => ⟨0,fun _ _ => by simp⟩

end TailCurrent

namespace Sub

variable {θ : Voltage} {a y : ℝ} (h : Sub θ a y)
include h


/-- The primitive is simply the negative reciprocal comparison radius. -/
lemma invCube_int :
    IntegrableOn (fun s => gY θ a y s / R θ a y s ^ 3) (Ioi 0) := by
  refine integrableOn_Ioi_deriv_of_nonneg' ?_ (fun s hs =>
    div_nonneg (h.g_pos hs.le).le (pow_nonneg (h.pos hs.le).le _)) h.tendsto_R.inv_tendsto_atTop.neg
  intro s hs
  have hr := h.pos hs
  refine ((h.diff_R hs).inv hr.ne').neg.congr_deriv ?_
  unfold gY g
  field_simp

lemma current_int (A : TailCurrent) (d : ℝ) (i : Fin 2) :
    IntegrableOn (fun s => gY θ a y s *
      insertRow (A.field s) (C₀ θ a d (R θ a y s)) i) (Ioi 0) := by
  obtain ⟨C,hC⟩ := A.bounded i
  have hi := h.invCube_int.mul_bdd
    (g := fun s => A.field s i) (((continuous_apply i).comp A.continuous).aestronglyMeasurable)
    (c := C) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hC s hs.le)
  refine (Integrable.const_mul hi (2*charge θ a*d)).congr ?_
  filter_upwards with s
  simp only [C₀,insertRow,Pi.smul_apply,smul_eq_mul]
  ring


lemma current_l_int (A : TailCurrent) (d : ℝ) (i : Fin 2) :
    IntegrableOn (fun s => gY θ a y s * lY θ a y s *
      insertRow (A.field s) (C₀ θ a d (R θ a y s)) i) (Ioi 0) := by
  have hc : ContinuousOn (lY θ a y) (Ioi 0) := fun _ hs =>
    (h.l_diff hs.le).continuousAt.continuousWithinAt
  have hi := (h.current_int A d i).mul_bdd (hc.aestronglyMeasurable measurableSet_Ioi)
    (c := Lker θ a y) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs,abs_of_nonneg (h.l_bounds_s hs.le).1]
      exact (h.l_bounds_s hs.le).2)
  refine hi.congr ?_
  filter_upwards with s
  ring

end Sub

end RN


end

end NullPenrose.ShearedFit
