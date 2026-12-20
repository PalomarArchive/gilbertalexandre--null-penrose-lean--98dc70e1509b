module

public import NullPenrose.Restart.LayerMaxwell

/-!
# Physical sharpness at arbitrary electric charge and cosmological constant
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

variable {a Q ν : ℝ}

def sequence (ha : 0 < a) (Q ν : ℝ) (n : ℕ) : Parameters where
  a := a
  b := bStar ν Q a
  δ := 1 / ((n : ℝ) + 1)
  ha := ha
  hab := le_max_left _ _
  hδ := by positivity

theorem sequence_tendsto (ha : 0 < a) (hν : 0 ≤ ν) :
    Tendsto (fun n => let L := sequence ha Q ν n
                      observed (L.physical Q) ((L.field Q).H (L.physical Q)) ν)
      atTop (𝓝 (mCharged ν Q a)) := by
  have hd : Tendsto (fun n : ℕ => (sequence ha Q ν n).δ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (sequence ha Q ν n).hδ⟩
  have ht := ((overcharged_sharpness (Q:=Q) cutoff ha hν).comp hd).div_const 2
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  apply ht.congr'
  exact Eventually.of_forall fun n =>
    (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
      (((sequence ha Q ν n).observation Q ν).symm.trans (mul_comm _ _))

theorem sharpness (ha : 0 < a) (hν : 0 ≤ ν) :
    ∃ (S : ℕ → Physical) (D : ℕ → Maxwell.Field),
      (∀ n, (S n).aC = a ∧ (D n).Q (S n) = Q ∧ (D n).magneticCharge (S n) = 0 ∧
        (D n).Equations (S n) ∧ ContDiff ℝ ∞ (D n).p ∧ ContDiff ℝ ∞ (D n).b ∧
        ContDiff ℝ ∞ (D n).t ∧ ∀ η, (S n).p (sky η) = 0) ∧
      Tendsto (fun n => observed (S n) ((D n).H (S n)) ν) atTop (𝓝 (mCharged ν Q a)) := by
  refine ⟨fun n => (sequence ha Q ν n).physical Q,
    fun n => (sequence ha Q ν n).field Q,fun n => ?_,sequence_tendsto ha hν⟩
  let L := sequence ha Q ν n
  exact ⟨L.area Q,L.charge Q,L.magnetic Q,L.equations Q,
    (L.coulomb_smooth Q).comp contDiff_fst,contDiff_const,contDiff_const,fun _ => rfl⟩


/-- At and above the extremal area the infimum is attained in the same
smooth family. For a nonzero charge every smaller coefficient in front of
the Coulomb correction fails, even at this minimizer. -/
theorem attainable (ha : 0 < a) (hν : 0 ≤ ν) (he : ChargedPenrose.ae ν Q ≤ a) :
    ∃ (S : Physical) (D : Maxwell.Field),
      S.aC = a ∧ D.Q S = Q ∧ D.magneticCharge S = 0 ∧ D.Equations S ∧
      D.ReissnerNordstrom S ν ∧ observed S (D.H S) ν = mCharged ν Q a ∧
      (Q ≠ 0 → ∀ c : ℝ, c < 1 →
        S.fitted.fixedEnergy ν + c * surcharge S (D.H S) / 2 < mCharged ν Q a) := by
  let L : Parameters := ⟨a,a,1,ha,le_rfl,one_pos⟩
  let S := L.physical Q
  let D := L.field Q
  have hq : D.Q S = Q := L.charge Q
  have hr : S.aC = a := L.area Q
  have heq := L.exact_equality Q ν rfl he
  have h := (D.rigid S (L.equations Q) (L.exact_radial Q rfl).toRoundRadii hν heq).2
  have hu : observed S (D.H S) ν = mCharged ν Q a := by
    exact heq.trans (by rw [hq,hr])
  refine ⟨S,D,hr,hq,L.magnetic Q,L.equations Q,h,hu,fun hn c hc => ?_⟩
  have hp : 0 < surcharge S (D.H S) := by
    rw [L.surcharge_eq]
    exact div_pos (sq_pos_of_ne_zero hn) (add_pos L.hδ L.ha)
  rw [← hu]
  change _ < S.fitted.fixedEnergy ν + surcharge S (D.H S) / 2
  exact add_lt_add_right (div_lt_div_of_pos_right (mul_lt_of_lt_one_left hp hc) two_pos) _

end Layer

end RN


end

end NullPenrose.ShearedFit
