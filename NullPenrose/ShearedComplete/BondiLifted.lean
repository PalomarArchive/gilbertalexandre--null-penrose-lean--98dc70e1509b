module

public import NullPenrose.ShearedComplete.ExteriorPotential
public import NullPenrose.Uniformization.BondiRNSheet

/-!
# Smooth radial representatives of comparison tests

Changing ambient representatives preserves all adapted coframe entries,
including when the impact vanishes.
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


namespace Test

open Exterior

variable {θ : Voltage} (Z : Test θ)

def lifted : Test θ where
  a := Z.a
  b := radialExt Z.b
  ha := Z.ha
  hb := radialExt_smooth (n := 2) (fun x hx => Z.hb.contDiffAt.comp x (contDiffAt_nrm hx))
  htan x hx := by rw [radialExt_eq hx]; exact Z.htan _ hx
  sub ω := by
    rw [sqS,radialExt_eq (nVec_dot_self _ _)]
    exact Z.sub ω

lemma lifted_b {x : V3} (hx : x ⬝ᵥ x = 1) : Z.lifted.b x = Z.b x :=
  radialExt_eq hx Z.b

lemma lifted_angle (ω : Angle) : Z.lifted.angle ω = Z.angle ω := by
  simp only [angle,ψ,bC,Z.lifted_b (nVec_dot_self _ _)]

lemma lifted_radius (s : ℝ) {x : V3} (hx : x ⬝ᵥ x = 1) :
    Z.lifted.radius s x = Z.radius s x := by
  rw [radius,y,Z.lifted_b hx]
  rfl

lemma lifted_d (ω : Angle) : Z.lifted.d ω = Z.d ω := by
  rw [d,y,Z.lifted_b (show sky ω ⬝ᵥ sky ω = 1 from nVec_dot_self _ _)]
  rfl

lemma lifted_basis (ω : Angle) : Z.lifted.basis ω = Z.basis ω := by
  funext i
  simp only [basis,ehat,ψ,bC,Z.lifted_b (nVec_dot_self _ _)]

lemma lifted_H (ω : Angle) : Z.lifted.H ω = Z.H ω := by
  have hb := Z.hb.differentiable (by norm_num)
  dsimp only [H,Hadapt,ψ,bC,Hframe]
  rw [Z.lifted_b (nVec_dot_self _ _)]
  simp only [lifted,radialExt_derivative (nVec_dot_self _ _) (nVec_dot_eθ _ _) (hb _),
    radialExt_derivative (nVec_dot_self _ _) (nVec_dot_eφ _ _) (hb _)]

end Test


namespace Exterior

variable {θ : Voltage} {Z : Test θ} {S : Complete} {ψ : V3 → ℝ}

lemma Realized.lifted (h : Realized S Z) : Realized S Z.lifted := by
  intro ω s hs
  rw [Z.lifted_angle,h ω s hs,coframe,coframe,Z.lifted_d,Z.lifted_H,
    Z.lifted_radius s (show sky ω ⬝ᵥ sky ω = 1 from nVec_dot_self _ _)]
  rfl

lemma lifted_generates : Generates Z.lifted ψ ↔ Generates Z ψ := by
  constructor
  · intro h
    refine ⟨h.1,fun x hx v hv => ?_⟩
    rw [h.2 x hx v hv,Z.lifted_b hx]
  intro h
  refine ⟨h.1,fun x hx v hv => ?_⟩
  rw [h.2 x hx v hv,Z.lifted_b hx]

lemma Realized.lifted_regular (h : Realized S Z) (ha : AmbientIntercept S ⊤) :
    ContDiff ℝ (⊤ : ℕ∞) Z.lifted.b :=
  h.impact_smooth ha

end Exterior

end RN


end

end NullPenrose.ShearedFit
