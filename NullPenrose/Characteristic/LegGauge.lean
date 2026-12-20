module

public import NullPenrose.Characteristic.LegFrame

/-!
# Component formulas for the gauge errors on either characteristic axis
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

/-- Expansion with respect to an arbitrary coordinate direction. For
`k=v` this is the outgoing expansion and for `k=u` the incoming one. -/
def expansion (u v : Index) (G : Mat) (H : Index → Mat) (k : Index) :=
  angularTrace u v G (fun i j => H k i j) / 2

def electric (u v : Index) (D : Mat) := D v u - D u v

def angularGauge (u v : Index) (B : GaugeData) (p : Coord) (G : Mat)
    (H : Index → Mat) (i : Index) :=
  angularTrace u v G (fun k l => B.Dg p G H k l i - B.Dg p G H i k l / 2)

def angularDivergence (u v : Index) (B : GaugeData) (p : Coord) (G : Mat)
    (A : Coord) (D : Mat) :=
  angularTrace u v G (B.Da p A D)

variable {u v i : Index} {B : GaugeData} {p : Coord} {G : Mat} {H : Index → Mat}

namespace BlockJet

variable (L : BlockJet u v G H) (P : ProductFrame u v B p)
include L P

lemma angularGauge_normal (hi : i ∉ screen u v) :
    angularGauge u v B p G H i = -expansion u v G H i := by
  have he (k : Index) (hk : k ∈ screen u v) (l : Index) (_ : l ∈ screen u v) :
      B.Dg p G H k l i - B.Dg p G H i k l / 2 = -(1/2) * H i k l := by
    rw [L.zeroR P (mem_screen.mp hk).1 hi, P.derivative G H hi]
    ring
  rw [angularGauge, trace_congr he, trace_smul u v G _ (fun k l => H i k l), expansion]
  ring

lemma tangentGauge (hi : i ≠ u) :
    B.waveGauge p G G⁻¹ H i = -H u v i + angularGauge u v B p G H i - B.h p i := by
  rw [waveGauge, L.contract, P.derivative G H (not_u u v), L.zeroL P hi (not_u u v),
    L.zeroL P L.distinct.symm (not_u u v), L.zeroL P hi (not_v u v), angularGauge]
  ring

lemma generatorGauge :
    B.waveGauge p G G⁻¹ H v = -H u v v - expansion u v G H v - B.h p v := by
  rw [L.tangentGauge P L.distinct.symm, L.angularGauge_normal P (not_v u v)]
  ring

lemma transverseGauge :
    B.waveGauge p G G⁻¹ H u = -expansion u v G H u - B.h p u := by
  rw [waveGauge, L.contract, P.derivative G H (not_u u v), P.derivative G H (not_u u v),
    L.zeroL P L.distinct.symm (not_u u v),
    (L.symmetric u).apply v u, ← L.angularGauge_normal P (not_u u v)]
  unfold angularGauge
  ring

omit L in
lemma scalarGauge (N : NullBlock u v G) (A : Coord) (D : Mat) :
    B.lorenzGauge p G⁻¹ A D =
      electric u v D - 2 * D v u + angularDivergence u v B p G A D - B.ψ p := by
  rw [lorenzGauge, N.contract, P.form A D (not_u u v), P.form A D (not_v u v),
    electric, angularDivergence]
  ring

end BlockJet

/-- Equation (E3) with the prescribed target first jet. No transverse
derivatives of the unknown solution enter these source data. -/
structure Sources (u v : Index) (B : GaugeData) (p : Coord) (G : Mat) (H : Index → Mat)
    (A : Coord) (D : Mat) : Prop where
  generator : B.h p v = -expansion u v G H v
  transverse : B.h p u = -expansion u v G H u
  angular : ∀ i ∈ screen u v, B.h p i = angularGauge u v B p G H i - H u v i
  scalar : B.ψ p = electric u v D - 2 * D v u + angularDivergence u v B p G A D

theorem sources_iff (L : BlockJet u v G H) (P : ProductFrame u v B p)
    (hf : H u v v = 0) (A : Coord) (D : Mat) :
    Sources u v B p G H A D ↔ B.waveGauge p G G⁻¹ H = 0 ∧ B.lorenzGauge p G⁻¹ A D = 0 := by
  have hv := L.generatorGauge P
  have hu := L.transverseGauge P
  have ha := BlockJet.scalarGauge P L.toNullBlock A D
  rw [hf] at hv
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      change _ = (0:ℝ)
      by_cases hi : i = u
      · rw [hi, hu, h.transverse, sub_self]
      by_cases hj : i = v
      · rw [hj, hv, h.generator]; ring
      rw [L.tangentGauge P hi, h.angular i (mem_screen.mpr ⟨hi,hj⟩)]
      ring
    · rw [ha, h.scalar, sub_self]
  · rintro ⟨hc,hd⟩
    have hz (i : Index) : B.waveGauge p G G⁻¹ H i = 0 := congrFun hc i
    refine ⟨by linarith only [hv,hz v], by linarith only [hu,hz u], ?_,
      by linarith only [ha,hd]⟩
    intro i hi
    linarith only [hz i,L.tangentGauge P (mem_screen.mp hi).1]

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
