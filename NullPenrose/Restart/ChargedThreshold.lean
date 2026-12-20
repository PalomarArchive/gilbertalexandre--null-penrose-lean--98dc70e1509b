module

public import NullPenrose.Restart.LayerSharpness
public import NullPenrose.Restart.ChargedEquality
public import NullPenrose.ShearedComplete.MaxwellLaws
public import NullPenrose.ShearedComplete.MaxwellRotation

/-!
# Infimum and attainment of the physical charged observation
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Layer

/-- The range at fixed horizon radius and total charge. The two Maxwell
charges are both allowed, and the observation is computed in one affine
frame directly from the terminal graph. -/
def attainableEnergies (ν Q a : ℝ) : Set ℝ :=
  {E | ∃ (S : Physical) (D : Maxwell.Field), S.aC = a ∧ D.totalCharge S = Q ∧
      D.Equations S ∧ observed S (D.H S) ν = E}

variable {a Q ν E : ℝ}

lemma range_oriented (h : E ∈ attainableEnergies ν Q a) :
    ∃ (S : Physical) (D : Maxwell.Field), S.aC = a ∧ D.Q S = Q ∧
      D.Equations S ∧ observed S (D.H S) ν = E := by
  obtain ⟨S,D,ha,hQ,hD,hE⟩ := h
  obtain ⟨F,hF,hq,_,hh,_⟩ := D.orient S hD
  refine ⟨S,F,ha,hq.trans hQ,hF,?_⟩
  rw [← hE,observed,observed]
  simp_rw [hh]

lemma range_contains {S : Physical} {D : Maxwell.Field} (ha : S.aC = a) (hq : D.Q S = Q)
    (hm : D.magneticCharge S = 0) (hD : D.Equations S) (hQ : 0 ≤ Q) :
    observed S (D.H S) ν ∈ attainableEnergies ν Q a := by
  refine ⟨S,D,ha,?_,hD,rfl⟩
  simp [Maxwell.Field.totalCharge,hq,hm,Real.sqrt_sq hQ]

theorem infimum (ha : 0 < a) (hQ : 0 ≤ Q) (hν : 0 ≤ ν) :
    IsGLB (attainableEnergies ν Q a) (mCharged ν Q a) := by
  constructor
  · intro E h
    obtain ⟨S,D,rfl,rfl,hD,rfl⟩ := range_oriented h
    exact charged_energy (D.coulomb S) (D.electric S hD) hQ hν
      (fun _ hτ Z => D.laws S Z hD hτ)
  · intro E h
    apply ge_of_tendsto (sequence_tendsto ha hν)
    apply Eventually.of_forall
    intro n
    let L := sequence ha Q ν n
    exact h (range_contains (L.area Q) (L.charge Q) (L.magnetic Q) (L.equations Q) hQ)

theorem infimum_attained_iff (ha : 0 < a) (hQ : 0 ≤ Q) (hν : 0 ≤ ν) :
    mCharged ν Q a ∈ attainableEnergies ν Q a ↔ ChargedPenrose.ae ν Q ≤ a := by
  constructor
  · intro h
    obtain ⟨S,D,rfl,rfl,hD,hE⟩ := range_oriented h
    exact ((D.equality_iff S hD hQ hν (fun _ hτ Z => D.laws S Z hD hτ)).mp hE).1
  · intro h
    obtain ⟨S,D,hr,hq,hm,hD,_,he,_⟩ := attainable ha hν h
    exact he ▸ range_contains hr hq hm hD hQ

theorem strict_below_extremality (ha : 0 < a) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (he : a < ChargedPenrose.ae ν Q) (h : E ∈ attainableEnergies ν Q a) :
    mCharged ν Q a < E :=
  lt_of_le_of_ne ((infimum ha hQ hν).1 h)
    (fun heq => he.not_ge ((infimum_attained_iff ha hQ hν).mp (heq.symm ▸ h)))

end Layer

end RN


end

end NullPenrose.ShearedFit
