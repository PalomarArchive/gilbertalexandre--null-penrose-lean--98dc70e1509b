module

public import NullPenrose.Characteristic.SkyDesignPolynomial
public import NullPenrose.Characteristic.Latitude

/-!
# Finite spherical designs of arbitrary degree

Positive integer weights in the latitude quadrature become cardinalities
of regular polygons. The resulting set has distinct vertices and equal
point weights.
-/

@[expose] public section

set_option autoImplicit false

namespace NullPenrose.Characteristic.SkyDesign

noncomputable section

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.SphereGreenOperator NullPenrose.Characteristic.ZonalCaps


/-- A finite equal-weight rule on the unit sky that integrates all
polynomials through degree `N`, as used in Proposition 18. -/
theorem exists_design (N : ℕ) :
    ∃ t : Finset V3, t.Nonempty ∧ (∀ c ∈ t, c ⬝ᵥ c = 1) ∧
      ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ N →
        ∑ c ∈ t, MvPolynomial.eval c p =
          (t.card : ℝ) * ZonalCaps.smean (fun c => MvPolynomial.eval c p) := by
  obtain ⟨t, w, ht, hw, h⟩ := latitude_quadrature N
  exact HeightRule.design ⟨t, w, ht, hw, h⟩

end

end NullPenrose.Characteristic.SkyDesign
