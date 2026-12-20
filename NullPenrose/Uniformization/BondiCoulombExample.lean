module

public import NullPenrose.Uniformization.BondiCoulombSpacetime
public import NullPenrose.Uniformization.BondiSpacetimeRigidity

/-!
# Sharp charged Bondi examples

Evaluate the invariant inequality on every spherical marginal cut of
the exact static family. The outer and extremal horizons give equality
with the spacetime Maxwell source. The inner horizon is strict.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Coulomb

open Real Rest Rest.Affine


open NullPenrose.Characteristic NullPenrose.ShearedFit
open Rest.Affine.Transport

variable {R : ℝ}

def horizon (hR : 0 < R) : Cut := ⟨fun _ => R,fun _ => hR,contDiff_const⟩

def solution (hR : 0 < R) (Q : ℝ) : Model :=
  ⟨(R + Q^2/R)/2,Q,R/2,half_pos hR⟩

variable (hR : 0 < R) (Q : ℝ)

lemma radius : (horizon hR).areaRadius = R := by
  change √(∫ _ : Sph, R^2 ∂skyMeasure) = R
  rw [integral_const,probReal_univ,one_smul,Real.sqrt_sq hR.le]

lemma graph_zero (X : Fields) : Compact.graphVector X (horizon hR) = 0 := by
  funext x i
  have he : grad (fun _ => log R) = 0 := by funext x j; simp [grad]
  simp [Compact.graphVector,horizon,tgrad,tproj,he]

lemma pressure_eq (D : Model) (x : V3) :
    Compact.graphPressure D.fields (horizon hR) x = D.pressure R := by
  simp [Compact.graphPressure,graph_zero]
  rfl

lemma pressure_marginal (x : V3) :
    Compact.graphPressure (solution hR Q).fields (horizon hR) x = 0 := by
  rw [pressure_eq,Model.pressure,(solution hR Q).radius_eq (half_le_self hR.le)]
  change -1/R+(2*((R+Q^2/R)/2)-Q^2/R)/R^2 = 0
  field_simp
  ring


theorem Model.measurements (D : Model) (p : Ex) :
    Strong.Measurements D.metric D.fields p (D.m,0) := by
  let s := D.solves p
  have ht := D.profiles.normalized
  rw [D.limit_mass] at ht
  refine ⟨ht,D.restriction.induces.identification D.normalized s ht,s.choose_aligned,?_,
    fun _ => D.restriction.induces.mass_aspect D.normalized s ht⟩
  obtain ⟨B,hB,h⟩ := s.common_limit
  rw [tendsto_nhds_unique hB ht] at h
  exact h

lemma sharp_criterion :
    (solution hR Q).m = (max R |Q| + |Q| ^ 2 / max R |Q|) /2 ↔ |Q| ≤ R := by
  constructor
  · intro he
    by_contra! hx
    rw [max_eq_right hx.le,solution] at he
    have hq := hR.trans hx
    dsimp only at he
    rw [←sq_abs Q] at he
    field_simp at he
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx)]
  intro h
  rw [max_eq_left h,sq_abs]
  rfl


/-- All signed charges and all positive horizon radii. The electromagnetic
and geometry hypotheses are conclusions, as are strictness for an
inner horizon and equality for an outer or extremal horizon. -/
theorem charged_family (p : Ex) :
    let D := solution hR Q
    let C := horizon hR
    let L := (max R |Q| + |Q|^2 / max R |Q|)/2
    D.metric.Restriction D.fields (R/2) ∧ Light.Physical D.restriction D.W D.U ∧
      D.metric.profiles.Normalized ∧ C.areaRadius = R ∧
      (∀ x, Compact.graphPressure D.fields C x = 0) ∧
      Light.charge C D.W = 0 ∧ Light.charge C D.U = Q ∧
      Strong.Measurements D.metric D.fields p (D.m,0) ∧
      L ≤ D.m ∧ (D.m = L ↔ |Q| ≤ R) ∧ (R < |Q| → L < D.m) ∧
      (Light.Pullback C D.fields (D.m,0) D.W D.U ↔ |Q| ≤ R) := by
  let D := solution hR Q
  let C := horizon hR
  let s := D.solves p
  let Y := D.profiles.orders s
  have h := Light.charged_explicit C Y s D.profiles.differentiated
    (fun _ => half_lt_self hR) (fun _ => (pressure_marginal hR Q _).ge)
    (D.physical.source Y s)
  have he : Rest.momentum Y.m = (D.m,0) := D.limit_mass
  have hv : 0 ≤ (max R |Q| + |Q|^2 / max R |Q|)/2 := by positivity
  dsimp only at h
  rw [he,D.total,show D.Q = Q from rfl,show C.areaRadius = R from radius hR,
    norm_zero,zero_pow (by norm_num : 2 ≠ 0),zero_add,Real.sqrt_sq hv] at h
  exact ⟨D.restriction,D.physical,D.normalized,radius hR,pressure_marginal hR Q,
    D.magnetic_charge C,D.electric_charge C,D.measurements p,h.1,sharp_criterion hR Q,
    h.2.2,h.2.1.symm.trans (sharp_criterion hR Q)⟩

theorem schwarzschild_family (p : Ex) :
    let D := solution hR 0
    let C := horizon hR
    D.metric.Restriction D.fields (R/2) ∧ Strong.Measurements D.metric D.fields p (R/2,0) ∧
      Strong.VacuumCurrent D.metric C ∧
      (∃ O : Observer, (Rest.action O (R/2,0)).2 = 0 ∧
        ∃ (Z : RN.Test RN.uncharged) (ψ : V3 → ℝ), Z.a = R ∧ Reading.Matches C O D.fields Z ψ) := by
  let D := solution hR 0
  let C := horizon hR
  let s := D.solves p
  let Y := D.profiles.orders s
  have h := Reading.schwarzschild_explicit C Y s D.profiles.differentiated
    (fun _ => half_lt_self hR) (fun _ => (pressure_marginal hR 0 _).ge)
  have hm : D.m = R/2 := by simp [D,solution]
  have he : Rest.momentum Y.m = (D.m,0) := D.limit_mass
  rw [he,hm,show C.areaRadius = R from radius hR] at h
  have hv := h.mp (by simp [Real.sqrt_sq (half_pos hR).le])
  refine ⟨D.restriction,hm ▸ D.measurements p,?_,hv.2.2⟩
  exact (Strong.vacuum_current C D.restriction (fun _ => half_lt_self hR)).mp hv.2.1

end Coulomb
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
