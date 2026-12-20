module

public import NullPenrose.ShearedComplete.MaxwellLaws

/-!
# Electromagnetic duality in the physical section metric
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

namespace Field

variable (D : Field) (S : Physical)
  (a b : ℝ)

def rotate : Field where
  p z := a * D.p z + b * D.b z
  b z := a * D.b z - b * D.p z
  t z := a • D.t z - b • D.star S z
  hp := (continuous_const.mul D.hp).add (continuous_const.mul D.hb)
  hb := (continuous_const.mul D.hb).sub (continuous_const.mul D.hp)
  ht := ((contDiff_const (c := a)).smul D.ht).sub ((contDiff_const (c := b)).smul (D.smooth_star S))
  tangent z hz := by
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,D.tangent _ hz,star,Horizon.turn_tan]
    simp

def frame (S : Physical) (ω : Angle) (s : ℝ) (v : V3) :=
  P (E (S.X ω) s) (project (axes ω) v)

theorem frame_linear (ω : Angle) (s : ℝ) (v w : V3) :
    frame S ω s (a • v + b • w) = a • frame S ω s v + b • frame S ω s w := by
  simp only [frame,P_eq,project_add,project_smul,mulVec_add,mulVec_smul]

theorem frame_inj (ω : Angle) {s : ℝ} (hs : 0 ≤ s) {v w : V3}
    (hv : v ⬝ᵥ sky ω = 0) (hw : w ⬝ᵥ sky ω = 0) (he : frame S ω s v = frame S ω s w) :
    v = w := by
  have hd := (det_E_pos (S.X ω) hs).ne'
  have hp : project (axes ω) v = project (axes ω) w := by
    rw [← recover_covector _ hd (project (axes ω) v),← recover_covector _ hd (project (axes ω) w)]
    unfold frame at he
    rw [he]
  have hv' : v ⬝ᵥ nVec ω.1 ω.2 = 0 := hv
  have hw' : w ⬝ᵥ nVec ω.1 ω.2 = 0 := hw
  have h (i : Fin 2) : v ⬝ᵥ axes ω i = w ⬝ᵥ axes ω i := congrFun hp i
  refine ((axes_frame ω).decomp v).trans (Eq.trans ?_ ((axes_frame ω).decomp w).symm)
  rw [h,h,hv',hw']

theorem rotate_t (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let z := (s,sky ω)
    let v := frame S ω s (D.t z)
    frame S ω s ((D.rotate S a b).t z) =
      ![a * v 0 + b * v 1,a * v 1 - b * v 0] := by
  have he : frame S ω s (D.star S (s,sky ω)) =
      ![-frame S ω s (D.t (s,sky ω)) 1,frame S ω s (D.t (s,sky ω)) 0] :=
    D.project_star S ω hs
  dsimp only [rotate]
  rw [sub_eq_add_neg,← neg_smul,frame_linear,he]
  ext i
  fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> simp
  ring

theorem rotate_star (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let z := (s,sky ω)
    (D.rotate S a b).star S z = a • D.star S z + b • D.t z := by
  dsimp only
  refine frame_inj S ω hs.1 (Horizon.turn_tan _ _) ?_ ?_
  · rw [add_dotProduct,smul_dotProduct,smul_dotProduct,star,Horizon.turn_tan,
      D.tangent (s,sky ω) (nVec_dot_self ω.1 ω.2)]
    simp
  · have ha (F : Field) : frame S ω s (F.star S (s,sky ω)) =
        ![-frame S ω s (F.t (s,sky ω)) 1,frame S ω s (F.t (s,sky ω)) 0] :=
      F.project_star S ω hs
    rw [frame_linear,ha,ha,D.rotate_t S a b ω hs]
    ext i
    fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp
    ring

variable {a b}
theorem pair_sq (hab : a^2 + b^2 = 1) (x y : ℝ) :
    (a*x + b*y)^2 + (a*y - b*x)^2 = x^2 + y^2 := by
  linear_combination (x^2+y^2) * hab

theorem rotate_norm (hab : a^2 + b^2 = 1) (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    normSq S (s,sky ω) ((D.rotate S a b).t (s,sky ω)) = normSq S (s,sky ω) (D.t (s,sky ω)) := by
  rw [normSq_eq S ω hs,normSq_eq S ω hs]
  change sq (frame S ω s _) / _ = sq (frame S ω s _) / _
  rw [D.rotate_t S a b ω hs]
  exact congrArg (· / (E (S.X ω) s).det ^ 2) (pair_sq hab _ _)

theorem rotate_J (hab : a^2 + b^2 = 1) (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    (D.rotate S a b).remainingJ S (s,sky ω) = D.remainingJ S (s,sky ω) := by
  unfold remainingJ
  rw [D.rotate_star S a b ω hs]
  congr 2
  ext i
  simp only [rotate,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination
    (D.p (s,sky ω) * D.t (s,sky ω) i - D.b (s,sky ω) * D.star S (s,sky ω) i) * hab

theorem rotate_dec (hab : a^2 + b^2 = 1) (ω : Angle) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T)
    (h : D.matterDEC S ω s) : (D.rotate S a b).matterDEC S ω s := by
  have hsq (z : Screen.Base) :
      (D.rotate S a b).p z ^ 2 + (D.rotate S a b).b z ^ 2 = D.p z ^ 2 + D.b z ^ 2 :=
    pair_sq hab _ _
  simp only [matterDEC,hsq,D.rotate_norm S hab ω hs,D.rotate_J S hab ω hs]
  exact h

end Field

end Maxwell

end RN


end

end NullPenrose.ShearedFit
