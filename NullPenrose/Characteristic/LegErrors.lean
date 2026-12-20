module

public import NullPenrose.Characteristic.LegGauge

/-!
# All five gauge errors as differences between actual and target low jets
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v i : Index} {B : GaugeData} {p : Coord} {G : Mat}
  {H H₀ : Index → Mat} {A : Coord} {D D₀ : Mat}

/-- The given metric and potential and their first tangential derivatives
are fixed. The target transverse derivatives need not all be recovered. -/
structure Comparison (u v : Index) (B : GaugeData) (p : Coord) (G : Mat)
    (H H₀ : Index → Mat) (A : Coord) (D D₀ : Mat) : Prop where
  frame : ProductFrame u v B p
  leg : BlockJet u v G H
  target : Sources u v B p G H₀ A D₀
  metric : ∀ k, k ≠ u → H k = H₀ k
  oneForm : ∀ k, k ≠ u → ∀ i, D k i = D₀ k i

namespace Comparison

variable (C : Comparison u v B p G H H₀ A D D₀)
include C

lemma expansion_eq : expansion u v G H v = expansion u v G H₀ v := by
  simp only [expansion, C.metric v C.leg.distinct.symm]

lemma angular_eq (hi : i ∈ screen u v) :
    angularGauge u v B p G H i = angularGauge u v B p G H₀ i := by
  refine trace_congr (fun k hk l _ => ?_)
  simp only [Dg, C.metric k (mem_screen.mp hk).1, C.metric i (mem_screen.mp hi).1]

lemma divergence_eq :
    angularDivergence u v B p G A D = angularDivergence u v B p G A D₀ := by
  refine trace_congr (fun k hk l _ => ?_)
  simp only [Da, C.oneForm k (mem_screen.mp hk).1]

lemma generator : B.waveGauge p G G⁻¹ H v = -H u v v := by
  rw [C.leg.generatorGauge C.frame, C.target.generator, C.expansion_eq]
  ring

lemma angular (hi : i ∈ screen u v) :
    B.waveGauge p G G⁻¹ H i = -(H u v i - H₀ u v i) := by
  rw [C.leg.tangentGauge C.frame (mem_screen.mp hi).1, C.target.angular i hi, C.angular_eq hi]
  ring

lemma transverse :
    B.waveGauge p G G⁻¹ H u = -(expansion u v G H u - expansion u v G H₀ u) := by
  rw [C.leg.transverseGauge C.frame, C.target.transverse]
  ring

lemma scalar : B.lorenzGauge p G⁻¹ A D = electric u v D - electric u v D₀ := by
  rw [BlockJet.scalarGauge C.frame C.leg.toNullBlock, C.target.scalar, C.divergence_eq,
    C.oneForm v C.leg.distinct.symm]
  ring

theorem zero_iff :
    B.waveGauge p G G⁻¹ H = 0 ∧ B.lorenzGauge p G⁻¹ A D = 0 ↔
      H u v v = 0 ∧ (∀ i ∈ screen u v, H u v i = H₀ u v i) ∧
      expansion u v G H u = expansion u v G H₀ u ∧ electric u v D = electric u v D₀ := by
  rw [C.scalar, sub_eq_zero]
  constructor
  · rintro ⟨h,hp⟩
    have hz (i : Index) : B.waveGauge p G G⁻¹ H i = 0 := congrFun h i
    refine ⟨by linarith only [hz v,C.generator], ?_,
      by linarith only [hz u,C.transverse], hp⟩
    intro i hi
    linarith only [hz i,C.angular hi]
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨?_,h₄⟩
    funext i
    change _ = (0:ℝ)
    by_cases hi : i = u
    · rw [hi,C.transverse,h₃,sub_self,neg_zero]
    by_cases hj : i = v
    · rw [hj,C.generator,h₁,neg_zero]
    have h := mem_screen.mpr ⟨hi,hj⟩
    rw [C.angular h,h₂ i h,sub_self,neg_zero]

end Comparison

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
