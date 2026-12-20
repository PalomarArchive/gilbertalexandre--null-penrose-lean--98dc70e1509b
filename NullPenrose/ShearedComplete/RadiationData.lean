module

public import NullPenrose.ShearedComplete.D3Control
public import NullPenrose.ShearedComplete.MaxwellFrame

/-!
# Maxwell data on a complete affine sheet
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


/-- The tangential covector is the angular dual of the radiative part. -/
structure Radiation where
  star : Base → V3
  electric : Base → ℝ
  magnetic : Base → ℝ

namespace Radiation

variable (A : Radiation) (S : Complete) {θ : Voltage} (Z : Test θ) (ω : Angle) (s : ℝ)

def weighted (t : ℝ) (x : V3) := (1+t) • A.star (t,x)

def active : M2 := Turn.matrix (Z.angle ω) ((S.X ω).M s)

def rotated := project (Z.basis ω) (A.star (s,sky ω))

def payment :=
  work (active S Z ω s) (A.rotated Z ω s)
    (project (Z.basis ω) (tgrad (Z.φ s) (sky ω))) (Z.φ₁ s (sky ω))
    (A.electric (s,sky ω))

/-- The dominant condition after removing the electromagnetic stress. -/
def Cone : Prop :=
  Maxwell.Dominant ((S.X ω).M s) (project (axes ω) (A.star (s,sky ω))) (S.mixed ω s)
    ((S.X ω).j s) (S.e (s,sky ω)) (A.electric (s,sky ω)) (A.magnetic (s,sky ω))

structure Laws (Q : ℝ) : Prop where
  smoothWork : ∀ ω, IntegrableOn (A.payment S Z ω) (Ioi 0)
  skyWork : Integrable (fun ω => ∫ s in Ioi (0:ℝ), A.payment S Z ω s) skyProb
  charge : (∫ ω, (∫ s in Ioi (0:ℝ), A.payment S Z ω s) ∂skyProb) = 2 * θ.val * Q
  cone : ∀ ω s, 0 < s → s ∉ (S.X ω).cuts → A.Cone S ω s

/-- The weighted C² condition holds, for example, for smooth conformal Maxwell data. -/
structure Regular : Prop where
  smooth : ContDiff ℝ 2 A.star
  bound : Controlled A.weighted


lemma active_det : (active S Z ω s).det = (S.X ω).ρ s :=
  (det_conj_rot _ _).trans ((S.X ω).M_det s)

lemma basis (v : V3) :
    project (Z.basis ω) v = Turn.vec (Z.angle ω) (project (axes ω) v) :=
  Turn.project_basis (Z.angle ω) (axes ω) v

lemma payment_eq (hs : 0 ≤ s) :
    A.payment S Z ω s =
      2 * ((S.X ω).ρ s * Z.φ₁ s (sky ω) * A.electric (s,sky ω) -
        Maxwell.angular (Z.φ s) (Maxwell.current A.star s (sky ω)) ω) := by
  have hd : 0 < (active S Z ω s).det := (active_det S Z ω s).symm ▸ (S.X ω).ρ_pos hs
  rw [payment,Maxwell.work_eq _ hd.ne',active_det,rotated,basis,basis,Maxwell.vec_wedge,
    Maxwell.angular_eq]

lemma dominant (h : A.Cone S ω s) :
    Maxwell.Dominant (active S Z ω s) (A.rotated Z ω s)
      (Turn.vec (Z.angle ω) (S.mixed ω s)) ((S.X ω).j s) (S.e (s,sky ω))
      (A.electric (s,sky ω)) (A.magnetic (s,sky ω)) := by
  rw [rotated,basis]
  exact Maxwell.Dominant.rotate h _

end Radiation

end RN


end

end NullPenrose.ShearedFit
