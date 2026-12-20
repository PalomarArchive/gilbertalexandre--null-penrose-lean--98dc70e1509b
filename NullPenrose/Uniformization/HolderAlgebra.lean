module

public import NullPenrose.Uniformization.ScalarPower

/-!
# The half-Hölder specialization

At exponent one half the general chord bound is precisely the square-root
condition used by the sky Green operator for the fitting problem.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open NullPenrose.Fit NullPenrose.Potential.Schauder

abbrev Half := HolderSpace halfExponent

lemma half_power_iff {f : Sph → ℝ} : HasPower halfExponent f ↔ IsHolder f := by
  simp only [HasPower, IsHolder, HolderPower.half_iff]

theorem half_norm_estimate (f : Half) : HolderHalf f ‖f‖ :=
  HolderPower.half_iff.mp f.norm_holder

/-- The underlying functions of the completed algebra are exactly the
half-Hölder continuous scalar functions. -/
theorem half_membership {f : Sph → ℝ} :
    IsHolder f ↔ ∃ g : Half, ∀ x, g x = f x := by
  refine ⟨fun h => ⟨HolderSpace.ofHolder _ (half_power_iff.mpr h), fun _ => rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  rw [← funext hg]
  exact half_power_iff.mp g.holder

end

end NullPenrose.Uniformization
