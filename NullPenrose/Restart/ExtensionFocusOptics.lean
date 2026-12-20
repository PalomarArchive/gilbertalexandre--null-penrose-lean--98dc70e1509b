module

public import NullPenrose.Restart.ExtensionFocusScale

/-!
# Optical invariants under a conformal change of the screen

The trace and trace of the square shift by the two-dimensional scalar terms.
The trace-free parts therefore have exactly the same squared norm.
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

lemma optical_trace (L : BlockJet u v G H) (ha : H u v v = 0) :
    Leg.expansion u v G H v = ∑ i ∈ screen u v, gamma G⁻¹ H i v i := by
  rw [expansion_eq L ha]
  exact Finset.sum_congr rfl fun _ _ => (tangential L).symm

variable {c b : ℝ} {J : Index → Mat} (L : BlockJet u v G H) (ha : H u v v = 0)
    (hc : c ≠ 0) (N : BlockJet u v (scale u v c G) J) (hb : J u v v = 0)
    (hd : ∀ k ∈ screen u v, ∀ l ∈ screen u v,
      J v k l = c * (H v k l + 2*b*G k l))
include L ha hc N hb hd

theorem expansion_shift :
    Leg.expansion u v (scale u v c G) J v = Leg.expansion u v G H v + 2 * b := by
  rw [optical_trace L ha,optical_trace N hb]
  calc
    _ = ∑ i ∈ screen u v, (gamma G⁻¹ H i v i + b) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [gamma_shift L hc N hd hi hi,Matrix.one_apply_eq,mul_one]
    _ = _ := by simp [Finset.sum_add_distrib,Leg.cardinal L.distinct,two_mul]

omit hb in
theorem square_shift :
    opticalSquare u v (scale u v c G) J =
      opticalSquare u v G H + 2 * b * Leg.expansion u v G H v + 2 * b ^ 2 := by
  have hh (i : Index) (hi : i ∈ screen u v) :
      (∑ j ∈ screen u v, gamma (scale u v c G)⁻¹ J i v j *
        gamma (scale u v c G)⁻¹ J j v i) =
      (∑ j ∈ screen u v, gamma G⁻¹ H i v j * gamma G⁻¹ H j v i) +
        (2 * b * gamma G⁻¹ H i v i + b ^ 2) := by
    calc
      _ = ∑ j ∈ screen u v, (gamma G⁻¹ H i v j * gamma G⁻¹ H j v i +
          if j = i then 2 * b * gamma G⁻¹ H i v i + b ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [gamma_shift L hc N hd hi hj,gamma_shift L hc N hd hj hi]
        by_cases h : j = i
        · subst j
          simp only [Matrix.one_apply_eq,mul_one,ite_true]
          ring
        simp [h,Ne.symm h]
      _ = _ := by simp [Finset.sum_add_distrib,hi]
  rw [opticalSquare,opticalSquare,optical_trace L ha,Finset.sum_congr rfl hh]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Leg.cardinal L.distinct,
    two_nsmul,two_mul,add_assoc]

theorem shear_identity :
    opticalSquare u v (scale u v c G) J - Leg.expansion u v (scale u v c G) J v ^ 2 / 2 =
      opticalSquare u v G H - Leg.expansion u v G H v ^ 2 / 2 := by
  rw [square_shift L ha hc N hd,expansion_shift L ha hc N hb hd]
  ring

end ExtensionFocus

end NullPenrose.ShearedFit.RN.Pulse.Development
