module

public import NullPenrose.Restart.ChargedSharp
public import NullPenrose.ShearedComplete.RNRigidity

/-!
# The alternatives for equality in the charged final minimization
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

/-- At equality either the cosmological volume loss vanishes with
positive coefficient or one of the initial flat prices is exact. -/
theorem equality_alternative (X : ChargedData)
    (heq : X.En = mCharged X.ν X.Q X.aC) :
    X.Bvol = 0 ∨ ∃ θ : Voltage,
      (1-θ.val^2)*X.aC + 2*θ.val*X.Q = X.Estar2 - X.ri2p0 := by
  have ha := X.haC
  have hν := X.hν
  have hb := X.balance
  have hp := X.hp0
  have hv := mul_nonneg hν X.hB
  rcases le_total X.Q X.aC with h | h
  · let θ : Voltage := ⟨X.Q / X.aC,div_nonneg X.hQ ha.le,(div_le_one ha).mpr h⟩
    have hf := X.flatprice θ.val θ.property.1 θ.property.2
    have hc : X.ν * X.aC ^ 3 ≤ X.ν * X.U₂ ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le X.hU₂ _) hν
    have hg : (1-θ.val^2)*X.aC + 2*θ.val*X.Q = X.aC + X.Q^2 / X.aC := by
      dsimp [θ]
      field_simp
      ring
    have hm := mCharged_subextremal X.hν X.hQ h
    refine Or.inr ⟨θ,le_antisymm hf ?_⟩
    linarith only [hb,heq,hp,hv,hc,hg,hm]
  have h₁ := X.chargedsharp
  have h₂ := three_terms_ge ha hν h X.hU₂
  rcases eq_or_lt_of_le hν with h₀ | h₀
  · have hm : 2 * mCharged X.ν X.Q X.aC = 2 * X.Q := by
      have hq := ha.trans_le h
      rw [← h₀,mCharged,bStar,ae_nu_zero X.hQ,max_eq_right h,phiQ]
      field_simp
      ring
    refine Or.inr ⟨⟨1,zero_le_one,le_rfl⟩,
      le_antisymm (X.flatprice 1 zero_le_one le_rfl) ?_⟩
    rw [← h₀,zero_mul] at hb
    simp only [one_pow,sub_self,zero_mul,mul_one,zero_add]
    linarith only [hb,heq,hp,hm]
  · have hzero : X.ν * X.Bvol = 0 := by linarith only [heq,h₁,h₂,hp,hv]
    exact Or.inl ((mul_eq_zero.mp hzero).resolve_left h₀.ne')


theorem round_of_equality (h : A.Coulomb S H) (e : A.Electric S Q) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (hl : ∀ {θ : Voltage} (τ : ℝ), 0 ≤ τ → ∀ Z : Test θ, A.Laws S τ Z Q)
    (heq : observed S H ν = mCharged ν Q S.aC) : RoundRadii S := by
  rcases equality_alternative (charged_data h e hQ hν hl) heq with hv | ⟨θ,hf⟩
  · exact round_of_surplus S hv
  change (1-θ.val^2)*S.aC + 2*θ.val*Q = S.Estar2 + surcharge S H - pressure S at hf
  have hc := flatprice_eq (θ := θ) (hl 0 le_rfl) (hf.trans h.flat)
  exact ⟨fun η => (hc η).1,fun η => (hc η).2⟩

theorem charged_equality_iff (h : A.Coulomb S H) (e : A.Electric S Q) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (hl : ∀ {θ : Voltage} (τ : ℝ), 0 ≤ τ → ∀ Z : Test θ, A.Laws S τ Z Q) :
    observed S H ν = mCharged ν Q S.aC ↔ ChargedPenrose.ae ν Q ≤ S.aC ∧ Radial S H Q :=
  ⟨fun heq => h.radial e (round_of_equality h e hQ hν hl heq) hν heq,
    fun ⟨ha,hr⟩ => hr.equality ha⟩

theorem Maxwell.Field.equality_iff (D : Maxwell.Field) (S : Physical)
    (hD : D.Equations S) (hQ : 0 ≤ D.Q S) (hν : 0 ≤ ν)
    (hl : ∀ {θ : Voltage} (τ : ℝ), 0 ≤ τ → ∀ Z : Test θ, (D.A S).Laws S τ Z (D.Q S)) :
    observed S (D.H S) ν = mCharged ν (D.Q S) S.aC ↔
      ChargedPenrose.ae ν (D.Q S) ≤ S.aC ∧ D.ReissnerNordstrom S ν :=
  ⟨fun heq => D.rigid S hD
    (round_of_equality (D.coulomb S) (D.electric S hD) hQ hν hl heq) hν heq,
    fun ⟨ha,hr⟩ => hr.equality ha⟩

end RN


end

end NullPenrose.ShearedFit
