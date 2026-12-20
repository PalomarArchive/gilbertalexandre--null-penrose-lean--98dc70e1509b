module

public import NullPenrose.Restart.ReissnerNordstrom
public import NullPenrose.ShearedComplete.RNFlatprice

/-!
# Sharp charged energy from the affine sheet and its Maxwell current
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

variable {S : Physical} {H : V3 → ℝ} {A : Current} {Q ν s : ℝ}

/-- The optical, transverse and Maxwell estimates give the hypotheses
of the one-dimensional final minimization, including restart at every
affine level. -/
def charged_data (h : A.Coulomb S H) (e : A.Electric S Q) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (hl : ∀ {θ : Voltage} (τ : ℝ), 0 ≤ τ → ∀ Z : Test θ, A.Laws S τ Z Q) : ChargedData where
  aC := S.aC
  Q := Q
  ν := ν
  En := observed S H ν
  Estar2 := S.Estar2 + surcharge S H
  ri2p0 := pressure S
  uavg := ∫ ω, (S.X ω).u ∂skyProb
  U₂ := rms S
  Bvol := surplus S
  Wbar := A.average S
  haC := S.aC_pos
  hQ := hQ
  hν := hν
  hU₂ := area_le_rms S
  hp0 := pressure_nonneg S
  hB := surplus_nonneg S
  balance := measured_balance S H ν
  flat := h.flat_average
  int_W := h.price_level
  flux := h.flux e
  flatprice t ht ht' := by
    rw [h.flat]
    simpa only [add_zero] using
      flatprice (θ := ⟨t,ht,ht'⟩) (τ := 0) le_rfl (.inl rfl) (hl 0 le_rfl)
  restart τ hτ := by
    have h₀ := flatprice (θ := ⟨1,zero_le_one,le_rfl⟩) hτ (.inr rfl) (hl τ hτ)
    rw [h.price_swap τ hτ] at h₀
    simp only [one_pow,sub_self,zero_mul,mul_one,zero_add] at h₀
    exact h₀

/-- The restarted inequality, retaining the pressure, the volume loss and
the positive part of the difference between charge and RMS intercept. -/
theorem chargedsharp (h : A.Coulomb S H) (e : A.Electric S Q) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (hl : ∀ {θ : Voltage} (τ : ℝ), 0 ≤ τ → ∀ Z : Test θ, A.Laws S τ Z Q) :
    2 * Q + (max 0 (Q - rms S)) ^ 2 / rms S + ν * rms S ^ 3 + pressure S + ν * surplus S ≤
      2 * observed S H ν :=
  (charged_data h e hQ hν hl).chargedsharp

theorem charged_energy (h : A.Coulomb S H) (e : A.Electric S Q) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (hl : ∀ {θ : Voltage} (τ : ℝ), 0 ≤ τ → ∀ Z : Test θ, A.Laws S τ Z Q) :
    mCharged ν Q S.aC ≤ observed S H ν :=
  (charged_data h e hQ hν hl).energy_ge

end RN


end

end NullPenrose.ShearedFit
