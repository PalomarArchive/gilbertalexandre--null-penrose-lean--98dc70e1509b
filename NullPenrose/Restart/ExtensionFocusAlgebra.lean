module

public import NullPenrose.Characteristic.LegRicci
public import NullPenrose.Characteristic.LegStress

/-!
# Optical square in affine coordinates

On a null leg the connection coefficients with two generator indices
vanish. In the quadratic Ricci term the remaining normal contractions
vanish in pairs, leaving the trace of the square of the screen operator.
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

/-- Trace of the square of the optical endomorphism. -/
def opticalSquare (u v : Index) (G : Mat) (H : Index → Mat) :=
  ∑ i ∈ screen u v, ∑ j ∈ screen u v,
    gamma G⁻¹ H i v j * gamma G⁻¹ H j v i

section
variable (L : BlockJet u v G H) (ha : H u v v = 0)
include L ha

lemma affine_component (k : Index) : H k v v = 0 := by
  by_cases h : k = u
  · rwa [h]
  exact L.along_v k h v

lemma tangent_affine (k : Index) : gamma G⁻¹ H k v v = 0 := by
  simp [gamma,(L.symmetric v).apply v,L.along_v v L.distinct.symm,affine_component L ha]

lemma normal_affine (i : Index) : gamma G⁻¹ H u v i = 0 := by
  rw [gamma,Matrix.of_apply,L.sum_u,affine_component L ha]
  ring

lemma screen_affine (i : Index) : gamma G⁻¹ H u i v = 0 := by
  rw [gamma,Matrix.of_apply,L.sum_u,affine_component L ha,
    (L.symmetric v).apply i v]
  ring

lemma square (k : Index) :
    (∑ l, gamma G⁻¹ H k v l * gamma G⁻¹ H l v k) =
      ∑ l ∈ screen u v, gamma G⁻¹ H k v l * gamma G⁻¹ H l v k := by
  rw [Leg.split L.distinct]
  simp [normal_affine L ha,tangent_affine L ha]

lemma affine_quadratic :
    quadratic (gamma G⁻¹ H) v v = -opticalSquare u v G H := by
  simp only [quadratic,Matrix.of_apply,tangent_affine L ha,zero_mul,zero_sub,
    Finset.sum_neg_distrib,square L ha]
  rw [Leg.split L.distinct]
  simp [normal_affine L ha,tangent_affine L ha,opticalSquare]

lemma expansion_eq :
    Leg.expansion u v G H v = ∑ i ∈ screen u v, gamma G⁻¹ H i i v := by
  rw [← L.ctrace_v,contraction,Leg.split L.distinct]
  simp [screen_affine L ha,tangent_affine L ha]

end

lemma tangential (L : BlockJet u v G H) :
    gamma G⁻¹ H i v j = gamma G⁻¹ H i j v := by
  simp only [gamma,Matrix.of_apply,(L.symmetric _).apply v j,add_comm]

lemma raised_form (L : BlockJet u v G H) (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    gamma G⁻¹ H i v j = ∑ k ∈ screen u v, G⁻¹ i k * (H v k j / 2) := by
  rw [tangential L,L.angular_normal hi hj (not_v _ _)]
  rfl

end ExtensionFocus

end NullPenrose.ShearedFit.RN.Pulse.Development
