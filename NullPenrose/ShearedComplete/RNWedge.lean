module

public import NullPenrose.ShearedComplete.RNWronskian

/-!
# Row calculus for the charged Green current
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


lemma wedge_diff {X Y : ℝ → Plane} {X' Y' : Plane} {s : ℝ}
    (hx : ∀ i, HasDerivAt (fun t => X t i) (X' i) s)
    (hy : ∀ i, HasDerivAt (fun t => Y t i) (Y' i) s) :
    HasDerivAt (fun t => wedge (X t) (Y t)) (wedge X' (Y s) + wedge (X s) Y') s := by
  refine (((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))).congr_deriv ?_
  unfold wedge
  ring

lemma wedge_cont {X Y : ℝ → Plane} {D : Set ℝ}
    (hx : ∀ i, ContinuousOn (fun t => X t i) D)
    (hy : ∀ i, ContinuousOn (fun t => Y t i) D) :
    ContinuousOn (fun t => wedge (X t) (Y t)) D :=
  ((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))

lemma wedge_tends {X Y : ℝ → Plane} {x y : Plane}
    (hx : ∀ i, Tendsto (fun t => X t i) atTop (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun t => Y t i) atTop (𝓝 (y i))) :
    Tendsto (fun t => wedge (X t) (Y t)) atTop (𝓝 (wedge x y)) :=
  ((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))

lemma wedge_det (A : M2) : A.det = wedge (A 0) (A 1) := by
  rw [det_fin_two,wedge]


lemma wscale_left (c : ℝ) (x y : Plane) :
    wedge (c • x) y = c * wedge x y := by
  simp [wedge]
  ring

lemma wadd_left (x y z : Plane) :
    wedge (x+z) y = wedge x y + wedge z y := by
  simp [wedge]
  ring

lemma wsub_left (x y z : Plane) :
    wedge (x-z) y = wedge x y - wedge z y := by
  simp [wedge]
  ring

lemma wzero_left (y : Plane) :
    wedge (0) y = 0 := by
  simp [wedge]

lemma wscale_right (c : ℝ) (x y : Plane) :
    wedge y (c • x) = c * wedge y x := by
  simp [wedge]
  ring

lemma wadd_right (x y z : Plane) :
    wedge y (x+z) = wedge y x + wedge y z := by
  simp [wedge]
  ring

lemma wsub_right (x y z : Plane) :
    wedge y (x-z) = wedge y x - wedge y z := by
  simp [wedge]
  ring

lemma wzero_right (y : Plane) :
    wedge y (0) = 0 := by
  simp [wedge]

set_option maxHeartbeats 1200000 in
/-- Algebraic Green identity before substituting the measured rows. -/
lemma wedge_identity {f f₂ g g₁ κ Λ y q l : ℝ} (hg : 0 < g)
    (hu : f₂ / 2 + 3*y*κ^2/4 = f * Λ - κ * g₁ + q^2)
    (x v dx dv c b I t : Plane) :
    2*Λ*g*wedge I v - y*κ*(wedge (κ • x) v + wedge I dv) +
      (κ - f/g^2*g₁) * (wedge c v - g₁*wedge x v) +
      f/g*(wedge c dv - (Λ*g*wedge x v + g₁*(wedge dx v + wedge x dv))) +
      (wedge ((f/g^2) • (g • dx - g₁ • x + c)) b +
       wedge ((f/g) • x - I + l • c) ((2*Λ*g) • v + g • t)) -
      f/g^2*wedge (g • dx - g₁ • x + c) (g • dv - g₁ • v + b) =
    -f*wedge dx dv + (f₂/2-y*κ^2/4)*wedge x v - y*κ*wedge I dv -
      q^2*wedge x v + wedge c ((κ+2*Λ*g*l) • v + (g*l) • t) +
      wedge (f • x - g • I) t := by
  simp only [wscale_left,wscale_right,wadd_left,wadd_right,wsub_left,wsub_right]
  field_simp
  linear_combination -(8 * g^2 * wedge x v) * hu

end RN


end

end NullPenrose.ShearedFit
