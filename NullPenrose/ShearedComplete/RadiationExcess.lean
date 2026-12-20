module

public import NullPenrose.ShearedComplete.RadiationState
public import NullPenrose.ShearedComplete.RadiationBeam
public import NullPenrose.ShearedComplete.MaxwellLaws

/-!
# Equality in the charged squares of a complete beam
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


namespace Beam

variable (N : Beam) {s : ℝ}

def excess (Jm : Plane) (e p q : ℝ) (s : ℝ) (π₀ : ℂ) :=
  chargeTerms (N.M s) (N.t s) Jm (N.Uvec s) (N.row s)
    (N.j s) e (N.F s) (N.q s) (N.C s) π₀ -
    work (N.M s) (N.t s) (electricGradient N.H (N.C s) (N.G s) (N.l s)) q p

variable {Jm : Plane} {e p b q : ℝ}

lemma excess_nonneg (hs : 0 < s)
    (h : Maxwell.Dominant (N.M s) (N.t s) Jm (N.j s) e p b)
    (hc : N.C s * N.G s = N.d * q)
    (hq : N.q s ^ 2 = q ^ 2 + N.F s * N.C s ^ 2) :
    0 ≤ N.excess Jm e p q s (N.π₀ s) := by
  have hd : 0 < (N.M s).det := (N.M_det s).symm ▸ N.ρ_pos hs.le
  exact h.excess_nonneg hd N.H (N.IX s) _ _ _ (N.l s) _ _ _ _
    (N.F_pos hs) hc hq

lemma excess_zero (hs : 0 < s) (hc : N.C s * N.G s = N.d * q)
    (hq : N.q s ^ 2 = q ^ 2 + N.F s * N.C s ^ 2)
    (Jm : Plane) (e p b : ℝ) :
    N.excess Jm e p q s 0 =
      Maxwell.completedState (N.M s) (N.t s) Jm (N.Uvec s) (N.j s) e p b q (N.C s) (N.F s) := by
  have hd : 0 < (N.M s).det := (N.M_det s).symm ▸ N.ρ_pos hs.le
  simpa only [excess,Uvec,Y,row,Maxwell.completedState,add_zero,zero_mul,zero_add] using
    (Maxwell.completed (N.M s) N.H hd.ne' (N.t s) Jm (N.IX s) _ _ _ (N.l s)
      _ _ _ (N.j s) e p b 0 (N.F_pos hs).ne' hc hq)

end Beam


namespace Radiation

variable (A : Radiation) (S : Complete) (h : A.Regular) {θ : Voltage}
  (Z : Test θ) (ω : Angle) {s : ℝ}

lemma voltage (hs : 0 ≤ s) :
    let N := A.beam S h Z ω
    N.C s * N.G s = N.d * Z.φ₁ s (sky ω) ∧
      N.q s ^ 2 = Z.φ₁ s (sky ω) ^ 2 + N.F s * N.C s ^ 2 := by
  simp only [Beam.C,Beam.r,Beam.q,Beam.F,Beam.G,A.beam_y]
  exact Maxwell.Field.voltage_identities Z ω hs

lemma dominant_beam (hc : A.Cone S ω s) :
    let N := A.beam S h Z ω
    Maxwell.Dominant (N.M s) (N.t s) (Turn.vec (Z.angle ω) (S.mixed ω s)) (N.j s)
      (S.e (s,sky ω)) (A.electric (s,sky ω)) (A.magnetic (s,sky ω)) := by
  simp only [A.beam_M,A.beam_t]
  exact A.dominant S Z ω s hc

def excess (s : ℝ) :=
  let N := A.beam S h Z ω
  N.excess (Turn.vec (Z.angle ω) (S.mixed ω s)) (S.e (s,sky ω)) (A.electric (s,sky ω))
    (Z.φ₁ s (sky ω)) s (N.π₀ s)

def Electrovac (s : ℝ) :=
  let N := A.beam S h Z ω
  Maxwell.RNState (N.M s) (N.t s) (Turn.vec (Z.angle ω) (S.mixed ω s)) (N.Uvec s)
    (N.j s) (S.e (s,sky ω)) (A.electric (s,sky ω)) (A.magnetic (s,sky ω))
    (Z.φ₁ s (sky ω)) (N.C s)


lemma excess_nonneg (hc : A.Cone S ω s) (hs : 0 < s) :
    0 ≤ A.excess S h Z ω s :=
  (A.beam S h Z ω).excess_nonneg hs (A.dominant_beam S h Z ω hc)
    (A.voltage S h Z ω hs.le).1 (A.voltage S h Z ω hs.le).2

lemma excess_zero_iff (hc : A.Cone S ω s) (hs : 0 < s)
    (hπ : (A.beam S h Z ω).π₀ s = 0) :
    A.excess S h Z ω s = 0 ↔ A.Electrovac S h Z ω s := by
  let N := A.beam S h Z ω
  have hd : 0 < (N.M s).det := (N.M_det s).symm ▸ N.ρ_pos hs.le
  obtain ⟨hv,hq⟩ := A.voltage S h Z ω hs.le
  dsimp only [excess,Electrovac]
  rw [hπ,(A.beam S h Z ω).excess_zero hs hv hq _ _ _ (A.magnetic (s,sky ω))]
  exact ⟨Maxwell.state_of_zero (A.dominant_beam S h Z ω hc) hd (N.F_pos hs),
    fun he => Maxwell.RNState.zero he hd _⟩

end Radiation

end RN


end

end NullPenrose.ShearedFit
