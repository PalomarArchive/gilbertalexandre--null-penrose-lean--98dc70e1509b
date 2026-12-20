module

public import NullPenrose.ShearedComplete.RNWronskian

/-!
# The complex Jacobi equation with the measured tangential current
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


open NullPenrose.GeneralCoframeReduction (plus_ofPM minus_ofPM)

def forcing (M : M2) (Λ c₀ : ℝ) (t : Plane) : M2 :=
  Matrix.of ![(-Λ) • M 0, Λ • M 1 + insertRow t c₀]

/-- The current enters with its complex conjugate in the linear slot. -/
lemma forcing_linear (M : M2) (Λ c₀ : ℝ) (t : Plane) (hn : M.det ≠ 0) :
    (starRingEnd ℂ) (plus M) * plus (forcing M Λ c₀ t) -
        (starRingEnd ℂ) (minus M) * minus (forcing M Λ c₀ t) =
      M.det * (c₀ * (starRingEnd ℂ) (epsilon M t)) := by
  apply Complex.ext <;> simp [forcing,plus,minus,epsilon,P,insertRow] <;>
    field_simp <;> ring

namespace Beam

variable (N : Beam) {s : ℝ}

def Jacobi (s : ℝ) (a b : ℂ) : M2 :=
  ofPM a b + forcing (N.M s) (N.Λ s) (N.C s) (N.t s)

lemma Φ_diff (hs : 0 < s) (hn : s ∉ N.X.cuts) {a b : ℂ}
    (ha : HasDerivAt N.X.α₁ a s) (hb : HasDerivAt N.X.β₁ b s) (i j : Fin 2) :
    HasDerivAt (fun t => N.Φ t i j) ((N.G s • N.Jacobi s a b) i j) s := by
  have hd : HasDerivAt (fun t => N.Dm t i j) (ofPM a b i j) s :=
    NonzeroImpactRay.hasDerivAt_ofPM ha hb i j
  refine ((((N.G_diff hs.le).mul hd).sub
    ((N.G₁_diff hs.le).mul (N.M_diff hs hn i j))).add (N.Cm_diff hs hn i j)).congr_deriv ?_
  fin_cases i <;> simp [Jacobi,forcing,srcC,srcB,Ξ] <;> ring

lemma Jacobi_slots (hs : 0 ≤ s) {a b : ℂ}
    (ht : (starRingEnd ℂ) (N.X.α s) * a - (starRingEnd ℂ) (N.X.β s) * b =
      ((-(N.X.j s * N.X.ρ s)) : ℝ)) :
    (starRingEnd ℂ) (N.X.α s) * plus (N.Jacobi s a b) -
        (starRingEnd ℂ) (N.X.β s) * minus (N.Jacobi s a b) =
      -(N.ρ s : ℂ) * coupling (N.ε s) (N.j s) (N.C s) := by
  have hf := forcing_linear (N.M s) (N.Λ s) (N.C s) (N.t s)
    ((N.M_det s).trans_ne (N.ρ_pos hs).ne')
  rw [show plus (N.M s) = N.X.α s from plus_ofPM _ _,
    show minus (N.M s) = N.X.β s from minus_ofPM _ _,N.M_det s] at hf
  rw [Jacobi,plus_add,minus_add,plus_ofPM,minus_ofPM,coupling,ε,j]
  change _ = ((-(N.X.j s * N.ρ s) : ℝ) : ℂ) at ht
  push_cast at ht
  linear_combination ht + hf

lemma slots (hs : 0 < s) (hn : s ∉ N.X.cuts) :
    ∃ p z : ℂ, HasDerivAt N.PC p s ∧ HasDerivAt N.Z z s ∧
    (starRingEnd ℂ) (N.X.α s) * p - (starRingEnd ℂ) (N.X.β s) * z =
      -(N.G s : ℂ) * N.ρ s * coupling (N.ε s) (N.j s) (N.C s) := by
  obtain ⟨a,b,ha,hb,ht,-⟩ := N.X.second_off hs hn
  have h := N.Φ_diff hs hn ha hb
  refine ⟨_,_,(plus_diff h).sub_const _,minus_diff h,?_⟩
  rw [plus_smul,minus_smul]
  linear_combination (N.G s : ℂ) * N.Jacobi_slots hs.le ht

end Beam

end RN


end

end NullPenrose.ShearedFit
