module

public import NullPenrose.Characteristic.MaxwellConnection

/-!
# Charged threshold and rigidity from spacetime fields

Every coefficient at least one third gives the same sharp bound.
For equality an actual rest sky exists with the Coulomb traces at
every affine level. The only free electromagnetic components are
transverse to the sheet.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

open EM Mobius NullPenrose.ChargedPenrose

namespace Sky

variable {G : Geometry} (S : Sky G) (W U : TwoForm) (ν : ℝ)

lemma charged_mono : Monotone (fun τ => SkyMomentum.energy (S.chargedAt W U τ ν)) := by
  intro a b h
  have hi (τ : ℝ) : Integrable (fun ω : ℝ × ℝ => S.chargedAt W U τ ν ω.1 ω.2) skyProb :=
    integrable_skyProb (S.chargedAt_cont W U τ ν).continuousOn
  exact div_le_div_of_nonneg_right
    (integral_mono (hi a) (hi b) (fun ω => add_le_add_left (S.aspect_mono ω.1 ω.2 ν h) _))
    (by norm_num)

end Sky

namespace Segment

variable (A : Segment) (S : Sky A.geometry) {W U : TwoForm} {ν τ : ℝ}
  (hs : SourceFree W U A.geometry.M A.geometry.T) (hm : W.ResidualEnergy A.geometry ν)
  (hν : 0 ≤ ν) (hτ : 1/3 ≤ τ)

include hs hm hν hτ

theorem charged_energy :
    mCharged ν (initialCharge A.geometry.M W) A.geometry.aC ≤
      SkyMomentum.energy (S.chargedAt W U τ ν) := by
  apply le_trans _ (S.charged_mono W U ν hτ)
  apply le_trans _ (A.charged S hs hm hν).bound
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).ge.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))))

theorem charged_boosted (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    2 * mCharged ν (initialCharge A.geometry.M W) A.geometry.aC ≤
      SkyMomentum.pair v t (S.chargedAt W U τ ν) := by
  rw [S.charged_observed W U τ ν hv]
  exact mul_le_mul_of_nonneg_left
    (A.charged_energy ((Lorentz.observer hv t).relabel S) hs hm hν hτ) (by norm_num)

theorem charged_threshold :
    FiniteReading (S.chargedAt W U τ ν) ν (initialCharge A.geometry.M W) A.geometry.aC := by
  have hp : 0 < mCharged ν (initialCharge A.geometry.M W) A.geometry.aC :=
    mCharged_pos (S.area ▸ S.normalized.S.aC_pos) hν
  have hc := S.chargedAt_cont W U τ ν
  have hb := SkyMomentum.invariant hc hp (A.charged_boosted S hs hm hν hτ)
  exact ⟨integrable_skyProb hc.continuousOn,SkyMomentum.int_dipole hc,
    lt_of_lt_of_le (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_pos hp))) hb,hb⟩

theorem charged_rigidity :
    let F := S.chargedAt W U τ ν
    let Q := initialCharge A.geometry.M W
    SkyMomentum.energy F = Real.sqrt (‖SkyMomentum.dipole F‖ ^ 2 +
        mCharged ν Q A.geometry.aC ^ 2) ↔
      ChargedPenrose.ae ν Q ≤ A.geometry.aC ∧
      ∃ B : Sky A.geometry, B.normalized.Coulomb (W.pull B.input.map) ν := by
  let Q := initialCharge A.geometry.M W
  have hp : 0 < mCharged ν Q A.geometry.aC :=
    mCharged_pos (S.area ▸ S.normalized.S.aC_pos) hν
  constructor
  · intro he
    obtain ⟨v,t,hv,ha⟩ := (SkyMomentum.invariant_eq_iff (S.chargedAt_cont W U τ ν)
      hp (A.charged_boosted S hs hm hν hτ)).mp he
    rw [S.charged_observed W U τ ν hv] at ha
    let B := (Lorentz.observer hv t).relabel S
    have hb : SkyMomentum.energy (B.charged W U ν) = mCharged ν Q A.geometry.aC :=
      le_antisymm ((B.charged_mono W U ν hτ).trans (mul_left_cancel₀ two_ne_zero ha).le)
        (A.charged_energy B hs hm hν le_rfl)
    obtain ⟨hq,hc⟩ := (A.charged_fixed B hs hm hν).mp hb
    exact ⟨hq,B,hc⟩
  · rintro ⟨hq,B,hc⟩
    have hb := (A.charged_fixed B hs hm hν).mpr ⟨hq,hc⟩
    have he := Mobius.charged_mass S B W U τ ν
    rw [A.coulomb_charged B hm hc U τ,hb] at he
    apply le_antisymm _ (A.charged_threshold S hs hm hν hτ).bound
    apply Real.le_sqrt_of_sq_le
    linarith only [he,sq_nonneg ‖SkyMomentum.dipole (B.charged W U ν)‖]

end Segment

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
