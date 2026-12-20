module

public import NullPenrose.ShearedComplete.MaxwellSquares

public import NullPenrose.ShearedComplete.MaxwellLevels

/-!
# Screen currents in fixed and adapted frames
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

namespace Maxwell

open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)

def current (V : Screen.Base → V3) (s : ℝ) (x : V3) : V3 :=
  crossProduct (V (s,x)) x

theorem current_tan (V : Screen.Base → V3) (s : ℝ) (x : V3) :
    current V s x ⬝ᵥ x = 0 := by
  rw [dotProduct_comm]
  exact dot_cross_self _ _

theorem angular_tangent (ψ : V3 → ℝ) (ω : Angle) {v : V3} (hv : v ⬝ᵥ sky ω = 0) :
    angular ψ v ω = fderiv ℝ ψ (sky ω) v := by
  have h := (axes_frame ω).decomp v
  change v = _ + (v ⬝ᵥ sky ω) • sky ω at h
  rw [hv,zero_smul,add_zero] at h
  conv_rhs => rw [h,map_add,map_smul,map_smul]
  change _ = (v ⬝ᵥ eθ ω.1 ω.2) • fderiv ℝ ψ (sky ω) (eθ ω.1 ω.2) +
    (v ⬝ᵥ eφ ω.1 ω.2) • fderiv ℝ ψ (sky ω) (eφ ω.1 ω.2)
  simp only [angular,smul_eq_mul]
  ring

lemma angular_eq (ψ : V3 → ℝ) (V : Screen.Base → V3) (s : ℝ) (ω : Angle) :
    angular ψ (current V s (sky ω)) ω =
      wedge (project (axes ω) (tgrad ψ (sky ω))) (project (axes ω) (V (s,sky ω))) := by
  rw [angular_tangent ψ ω (current_tan ..), ← tgrad_dot_tan (current_tan ..)]
  have h := axes_frame ω
  change triple _ _ (nVec ω.1 ω.2) = _
  rw [h.triple_eq,dotProduct_comm (nVec _ _) (axes ω 0),
    dotProduct_comm (nVec _ _) (axes ω 1),h.hux,h.hvx,h.hxx]
  simp only [wedge,project]
  ring

lemma vec_wedge (a : ℝ) (u v : Plane) : wedge (Turn.vec a u) (Turn.vec a v) = wedge u v := by
  simp only [wedge,Turn.vec_zero,Turn.vec_one]
  linear_combination (u 0 * v 1 - u 1 * v 0) * cos_sq_add_sin_sq a

lemma epsilon_vec (a : ℝ) (M : M2) (v : Plane) :
    (epsilon (Turn.matrix a M) (Turn.vec a v)).re = cos a * (epsilon M v).re +
      sin a * (epsilon M v).im ∧
    (epsilon (Turn.matrix a M) (Turn.vec a v)).im = -sin a * (epsilon M v).re +
      cos a * (epsilon M v).im := by
  have hd : (Turn.matrix a M).det = M.det := det_conj_rot _ _
  simp only [epsilon,Turn.vec_P,hd,Turn.vec_zero,Turn.vec_one]
  constructor <;> ring

lemma Dominant.rotate {M : M2} {v J : Plane} {j e p b : ℝ} (h : Dominant M v J j e p b)
    (a : ℝ) : Dominant (Turn.matrix a M) (Turn.vec a v) (Turn.vec a J) j e p b := by
  have hd : (Turn.matrix a M).det = M.det := det_conj_rot _ _
  obtain ⟨hr,hi⟩ := epsilon_vec a M v
  have he : Complex.normSq (epsilon (Turn.matrix a M) (Turn.vec a v)) =
      Complex.normSq (epsilon M v) := by
    rw [Complex.normSq_apply,Complex.normSq_apply,hr,hi]
    linear_combination ((epsilon M v).re ^ 2 + (epsilon M v).im ^ 2) * cos_sq_add_sin_sq a
  have hm : momentum (epsilon (Turn.matrix a M) (Turn.vec a v)) p b =
      Turn.vec a (momentum (epsilon M v) p b) := by
    ext i
    fin_cases i <;> simp [momentum,hr,hi,Turn.vec_zero,Turn.vec_one] <;> ring
  refine ⟨by rw [he]; exact h.null,h.energy,?_⟩
  rw [he,hd,residual,Turn.vec_P,hd,hm,← Turn.vec_smul,← Turn.vec_sub]
  unfold sq
  rw [Turn.vec_norm]
  exact h.bound

lemma active_det (S : Physical) (τ : ℝ) (ω : Angle) {θ : Voltage} (Z : Test θ)
    {s : ℝ} (hs : 0 ≤ τ+s) : (Current.active S τ ω Z s).det = (S.X ω).r (τ+s)^2 := by
  rw [Current.active,Turn.matrix,det_conj_rot,det_E,(S.X ω).r_sq hs]

end Maxwell

end RN


end

end NullPenrose.ShearedFit
