module

public import NullPenrose.ShearedComplete.AffineCross
public import NullPenrose.Characteristic.ZonalCaps

/-!
# Terminal curvature and the actual graph one-form for the sharpness family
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


namespace AffineSphere

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner

namespace Profile

variable (P : Profile)

lemma large (x : ℝ) : 0 < r7 P.δ P.ε P.T x :=
  add_pos_of_pos_of_nonneg P.time (mul_nonneg P.scale.le (sq_nonneg _))

lemma Rpos (x : V3) : 0 < P.S.R x := P.large (x 2)

lemma slope_zero : tgrad P.S.T = 0 := tgrad_const P.T

lemma radius_gradient (x : V3) : tgrad P.S.R x = tgrad P.family.u x := by
  have h := P.S.delay_gradient P.family.convergence x
  rw [P.slope_zero, Pi.zero_apply,zero_add] at h
  refine h.trans ?_
  change tgrad P.physical.u x = _
  rw [P.delay]

lemma log_grad (x : V3) :
    tgrad (fun y => Real.log (P.S.R y)) x = (1 / P.S.R x) • tgrad P.S.R x := by
  have hd := (P.S.size.differentiable (by norm_num) x).hasFDerivAt.log (P.Rpos x).ne'
  have hg : grad (fun y => Real.log (P.S.R y)) x = (1 / P.S.R x) • grad P.S.R x := by
    ext i
    simp [grad, hd.fderiv,one_div]
  rw [tgrad,hg,CapFamily.tproj_smul,tgrad]

lemma log_height (x : V3) :
    (1 / P.S.R x) • tgrad P.S.R x = dlogr6 P.ε (P.T/P.δ) (x 2) • tproj x axis := by
  rw [P.radius_gradient,P.gradient,smul_smul]
  congr 1
  change (1/r7 P.δ P.ε P.T _) * _ = _
  have h := P.scale
  have h₁ := r6_ne_of h (P.large (x 2)).ne'
  rw [r7_eq h]
  change _ = 2 * P.ε * _ / r6 P.ε (P.T / P.δ) _
  field_simp

lemma curvature (θ φ : ℝ) :
    P.S.rawKg θ φ = K7 P.δ P.ε P.T (nVec θ φ 2) := by
  have hh : ContDiff ℝ 2 (fun y => Real.log (P.S.R y)) :=
    P.S.size.log fun x => (P.Rpos x).ne'
  have h := r6_ne_of P.scale (P.large (nVec θ φ 2)).ne'
  rw [ScreenMetric.rawKg,lapS_div hh]
  have he : ∀ y ∈ S2, tgrad (fun x => Real.log (P.S.R x)) y =
      dlogr6 P.ε (P.T/P.δ) (y 2) • tproj y axis := fun y _ => (P.log_grad y).trans (P.log_height y)
  rw [axial_div ((contDiff_tgrad hh).differentiable one_ne_zero _) _ he (hasDerivAt_lap6 h)]
  · rfl
  unfold dlogr6
  fun_prop (disch := exact h)

lemma terminal_Z {x : V3} (hx : x ∈ S2) :
    P.S.rawZ P.W x = Zx7 P.δ P.ε P.T (x 2) • tproj x axis := by
  have ht : P.S.T x ∈ Icc 0 P.T := ⟨P.time.le,le_rfl⟩
  dsimp only [ScreenMetric.rawZ]
  rw [P.slope_zero, Pi.zero_apply,P.log_height,P.W_at hx ht,CapFamily.tproj_smul]
  have h₀ (M : Endo) : tproj x (dual M 0) = 0 := by ext i; simp [tproj,dual,Screen.trans,dotProduct]
  rw [h₀,smul_zero,sub_zero,← add_smul]
  change (wx7 P.δ P.ε P.T (x 2) + _) • _ = _
  rw [wx7,wx6,sub_add_cancel]
  rfl

end Profile

end AffineSphere

end

end NullPenrose.ShearedFit
