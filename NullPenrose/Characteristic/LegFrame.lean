module

public import NullPenrose.Characteristic.LegScreen

/-!
# Product-connection terms on a characteristic leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

structure BlockJet (u v : Index) (G : Mat) (H : Index → Mat) : Prop extends NullBlock u v G where
  symmetric : ∀ i, (H i).IsSymm
  along_u : ∀ k, k ≠ u → ∀ i, H k u i = 0
  along_v : ∀ k, k ≠ u → ∀ i, H k v i = 0

/-- The auxiliary product connection has purely angular coefficients. -/
def ProductFrame (u v : Index) (B : GaugeData) (p : Coord) :=
  ∀ m k l, B.D p m k l ≠ 0 →
    m ∈ screen u v ∧ k ∈ screen u v ∧ l ∈ screen u v

variable {u v i j k : Index} {B : GaugeData} {p : Coord} {G : Mat} {H : Index → Mat}

namespace ProductFrame

variable (P : ProductFrame u v B p)
include P

lemma zeroL (m i : Index) (hj : j ∉ screen u v) : B.D p m j i = 0 :=
  by_contradiction fun h => hj (P m j i h).2.1

lemma zeroR (m i : Index) (hj : j ∉ screen u v) : B.D p m i j = 0 :=
  by_contradiction fun h => hj (P m i j h).2.2

lemma weighted (L : NullBlock u v G) : WeightedLeg B (axisWeight u v) p G G⁻¹ := by
  apply WeightedLeg.of_axis L.distinct L.unit L.symm
  · exact fun i hi => (L.transverse i).trans (ite_eq_right hi)
  · exact fun i hi => (L.generator i).trans (ite_eq_right hi)
  intro m k l h
  have hz (i : Index) (hi : i ∈ screen u v) : axisWeight u v i = 0 :=
    axisWeight_zero (mem_screen.mp hi).1 (mem_screen.mp hi).2
  obtain ⟨hm,hk,hl⟩ := P m k l h
  rw [hz m hm, hz k hk, hz l hl, add_zero]

end ProductFrame

lemma not_u (u v : Index) : u ∉ screen u v := by simp [mem_screen]

lemma not_v (u v : Index) : v ∉ screen u v := by simp [mem_screen]

namespace NullBlock

variable (L : NullBlock u v G) (P : ProductFrame u v B p)
include L

lemma normal_zero (hi : i ∉ screen u v) (hj : j ∈ screen u v) : G i j = 0 := by
  by_cases h : i = u
  · rw [h, L.transverse, ite_eq_right (mem_screen.mp hj).2]
  have h' : i = v := by_contradiction fun hv => hi (mem_screen.mpr ⟨h,hv⟩)
  rw [h', L.generator, ite_eq_right (mem_screen.mp hj).1]

include P in
lemma connection_zero (m k l : Index) (hi : i ∉ screen u v) :
    B.D p m k l * G i m = 0 := by
  by_cases h : B.D p m k l = 0
  · rw [h, zero_mul]
  · rw [L.normal_zero hi (P m k l h).1, mul_zero]

end NullBlock

namespace ProductFrame

variable (P : ProductFrame u v B p)
include P

lemma derivative (G : Mat) (H : Index → Mat) (hk : k ∉ screen u v) (i j : Index) :
    B.Dg p G H k i j = H k i j := by simp [Dg, fun m i => P.zeroL m i hk]

lemma form (A : Coord) (D : Mat) (hk : k ∉ screen u v) (i : Index) :
    B.Da p A D k i = D k i := by simp [Da, fun m i => P.zeroL m i hk]

end ProductFrame

namespace BlockJet

variable (L : BlockJet u v G H) (P : ProductFrame u v B p)
include L

lemma tangent (hk : k ≠ u) (hi : i ∉ screen u v) (j : Index) : H k i j = 0 := by
  by_cases he : i = u
  · rw [he, L.along_u k hk]
  rw [show i = v from by_contradiction fun h => hi (mem_screen.mpr ⟨he,h⟩), L.along_v k hk]

include P in
lemma zeroL (hk : k ≠ u) (hi : i ∉ screen u v) (j : Index) :
    B.Dg p G H k i j = 0 := by
  rw [Dg, L.tangent hk hi]
  simp [fun m => P.zeroR m k hi, fun m => L.connection_zero P m k j hi]

include P in
lemma zeroR (hk : k ≠ u) (hj : j ∉ screen u v) (i : Index) :
    B.Dg p G H k i j = 0 := by
  rw [Dg, (L.symmetric k).apply j i, L.tangent hk hj]
  have h (m : Index) : B.D p m k i * G m j = 0 := by
    rw [L.symm.apply j m, L.connection_zero P m k i hj]
  simp [fun m => P.zeroR m k hj, h]

end BlockJet

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
