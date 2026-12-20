module

public import NullPenrose.Restart.LayerObservation
public import NullPenrose.Restart.ChargedThreshold

/-!
# Sharpness on smooth Lorentzian cylinders of a fixed affine length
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

variable {a Q ν S : ℝ}

/-- The thickness tends to zero with the observing sphere fixed. -/
def cylinders (ha : 0 < a) (hS : 0 < S) (Q ν : ℝ) (n : ℕ) : Parameters where
  a := a
  b := bStar ν Q a
  δ := S / 2 * (1 / ((n : ℝ) + 1))
  ha := ha
  hab := le_max_left _ _
  hδ := by positivity

theorem before_cut (ha : 0 < a) (hS : 0 < S) (n : ℕ) :
    (cylinders ha hS Q ν n).δ < S := by
  have hu : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    simp
  exact (mul_le_of_le_one_right (half_pos hS).le hu).trans_lt (half_lt_self hS)

theorem thickness (ha : 0 < a) (hS : 0 < S) :
    Tendsto (fun n => (cylinders ha hS Q ν n).δ) atTop (𝓝[>] 0) := by
  have hh := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (S / 2)
  rw [mul_zero] at hh
  exact tendsto_nhdsWithin_iff.mpr ⟨hh,Eventually.of_forall fun n => (cylinders ha hS Q ν n).hδ⟩

theorem mass_limit (ha : 0 < a) (hS : 0 < S) (hν : 0 ≤ ν) :
    Tendsto (fun n => (cylinders ha hS Q ν n).mass Q ν) atTop (𝓝 (mCharged ν Q a)) := by
  have ht := ((overcharged_sharpness (Q:=Q) cutoff ha hν).comp
    (thickness (Q:=Q) (ν:=ν) ha hS)).div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n =>
    (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
      (((cylinders ha hS Q ν n).observation Q ν).symm.trans (mul_comm _ _))

/-- Evaluation of the geometric charged aspect at the actual fixed cut.
The terminal neighborhood is electrovacuum and the dipole vanishes. -/
theorem geometric_sharpness (ha : 0 < a) (hS : 0 < S) (hν : 0 ≤ ν) :
    let L := cylinders ha hS Q ν
    let F := fun n => (L n).cutAspect Q ν S
    (∀ n, (L n).areaRadius Q ν 0 = a ∧ (L n).electricCharge Q ν S = Q ∧
      (L n).magneticCharge Q ν S = 0 ∧ SkyMomentum.dipole (F n) = 0 ∧
      (∀ p : RadialChart.Point, (L n).δ < p 0 →
        RadialChart.einstein ((L n).g Q ν) ν p =
          RadialChart.stress ((L n).g Q ν p) ((L n).F Q ν p))) ∧
    Tendsto (fun n => SkyMomentum.energy (F n)) atTop (𝓝 (mCharged ν Q a)) := by
  refine ⟨fun n => ?_,(mass_limit (Q:=Q) ha hS hν).congr' ?_⟩
  · let L := cylinders ha hS Q ν n
    exact ⟨L.initial_area Q ν,L.electric_cuts Q ν S,L.magnetic_cuts Q ν S,
      L.cut_dipole Q ν (before_cut ha hS n).le,fun _ hp => L.exterior_electrovac Q ν hp⟩
  · exact Eventually.of_forall fun n =>
      ((cylinders ha hS Q ν n).cut_energy Q ν (before_cut ha hS n).le).symm


theorem nonrigid (ha : 0 < a) (hS : 0 < S) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (he : a < ChargedPenrose.ae ν Q) (n : ℕ) :
    let L := cylinders ha hS Q ν n
    mCharged ν Q a < SkyMomentum.energy (L.cutAspect Q ν S) ∧
      (∀ x, 2 / a < RadialChart.expansion (L.g Q ν) RadialChart.outgoing (point 0 x)) ∧
      ∃ t ∈ Ioo 0 S, ∀ x,
        0 < RadialChart.pair (L.matter Q ν (point t x)) RadialChart.generator RadialChart.generator := by
  let L := cylinders ha hS Q ν n
  have hab : L.a < L.b := he.trans_le (le_max_right a _)
  have hs : L.δ < S := before_cut ha hS n
  obtain ⟨t,ht,hf⟩ := L.strict_focusing Q ν hab
  refine ⟨?_,L.expansion_strict Q ν hab,t,⟨ht.1,ht.2.trans hs⟩,hf⟩
  rw [L.cut_energy Q ν hs.le]
  exact strict_below_extremality ha hQ hν he
    (range_contains (L.area Q) (L.charge Q) (L.magnetic Q) (L.equations Q) hQ)

theorem attained (ha : 0 < a) (hS : 0 < S) (he : ChargedPenrose.ae ν Q ≤ a) (n : ℕ) :
    let L := cylinders ha hS Q ν n
    SkyMomentum.energy (L.cutAspect Q ν S) = mCharged ν Q a := by
  let L := cylinders ha hS Q ν n
  have hab : L.b = L.a := max_eq_left he
  have ht := L.exact_equality Q ν hab he
  change SkyMomentum.energy (L.cutAspect Q ν S) = _
  rw [L.cut_energy Q ν (before_cut ha hS n).le]
  exact ht.trans (by rw [L.area,L.charge]; rfl)

end Layer

end RN


end

end NullPenrose.ShearedFit
