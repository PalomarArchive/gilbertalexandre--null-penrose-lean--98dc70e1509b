module

public import NullPenrose.Characteristic.ReducedSmooth

/-!
# Coordinate wave form of the reduced Einstein–Maxwell equations
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

/-- Equation (E2), in a chart, is equivalent to a diagonal family of scalar
wave equations with the same principal symbol. The lower-order terms are
jointly smooth in all the first-jet variables and the inverse matrix, by
`GaugeData.rhsG_smooth` and `GaugeData.rhsA_smooth`. -/
theorem reduced_eq_iff_at (B : GaugeData) (ν : ℝ) {g : Coord → Mat} {a : Coord → Coord}
    {p : Coord} (hg : Gauge.Ctwo g p) (ha : ContDiffAt ℝ 2 a p)
    (hu : IsUnit (g p)) (hs : (g p).IsSymm) :
    ReducedAt g (exterior a) ν (B.C g) (B.Υ g a) p ↔
    (∀ i j, ∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y (fun z => g z i j)) p =
      B.rhsG ν p (g p) (g p)⁻¹ (a p) (pdM g p) (pdA a p) i j) ∧
    (∀ i, ∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y (fun z => a z i)) p =
      B.rhsA p (g p) (g p)⁻¹ (a p) (pdM g p) (pdA a p) i) := by
  constructor
  · intro h
    exact ⟨fun i j => (B.einstein_iff ν a hg hu hs i j).mp (h.einstein i j),
      fun i => (B.maxwell_iff hg ha hu i).mp (h.maxwell i)⟩
  · rintro ⟨hG,hA⟩
    exact ⟨fun i j => (B.einstein_iff ν a hg hu hs i j).mpr (hG i j),
      fun i => (B.maxwell_iff hg ha hu i).mpr (hA i)⟩

theorem reduced_eq_iff (B : GaugeData) (ν : ℝ) {g : Coord → Mat} {a : Coord → Coord}
    {p : Coord} (hg : matrixSmooth g) (ha : ContDiff ℝ ∞ a)
    (hu : IsUnit (g p)) (hs : ∀ᶠ z in 𝓝 p, (g z).IsSymm) :
    ReducedAt g (exterior a) ν (B.C g) (B.Υ g a) p ↔
    (∀ i j, ∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y (fun z => g z i j)) p =
      B.rhsG ν p (g p) (g p)⁻¹ (a p) (pdM g p) (pdA a p) i j) ∧
    (∀ i, ∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y (fun z => a z i)) p =
      B.rhsA p (g p) (g p)⁻¹ (a p) (pdM g p) (pdA a p) i) :=
  reduced_eq_iff_at B ν (fun i j => (hg i j).contDiffAt.of_le (by simp))
    (ha.contDiffAt.of_le (by simp)) hu hs.self_of_nhds

end NullPenrose.ShearedFit.RN.Pulse.Development
