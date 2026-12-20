module

public import NullPenrose.Restart.CompanionMatch

/-!
# Integration of angular densities and one-forms along the generators
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)

namespace Companion


open LongLeg (radial_axes)
open MeasureTheory

variable {a b : Bool → Coord → ℝ}

lemma factor_update (i j : Bool) (p : Coord) (t : ℝ) :
    factor i j (update p 1 t) = factor i j p := by
  simp only [factor,radial_axes.update_Φ,update_of_ne (by decide : (2:Index) ≠ 1),
    update_of_ne (by decide : (3:Index) ≠ 1)]

lemma Weight.integrated (ha : Weight a) : Weight (fun i => primitive (a i)) := by
  intro i j p h
  have he : (fun t => a i (update p 1 t)) =
      fun t => factor i j p * a j (update (Φ i j p) 1 t) := by
    funext t
    rw [ha (radial_axes.update_domain h t),factor_update,radial_axes.update_Φ]
  simp only [primitive]
  rw [he,radial_axes.param,intervalIntegral.integral_const_mul]

lemma primitive_linear {f g u : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p q : Coord) (m n : ℝ) (hv : p 1 = q 1)
    (he : ∀ t, u (update p 1 t) = m * f (update q 1 t) + n * g (update q 1 t)) :
    primitive u p = m * primitive f q + n * primitive g q := by
  have hu (w : Scalar) (hw : ContDiff ℝ ∞ w) (x : ℝ) :
      IntervalIntegrable (fun t => x * w (update q 1 t)) volume 0 (q 1) :=
    (continuous_const.mul (hw.continuous.comp (by fun_prop :
      Continuous (fun t => update q (1 : Index) t)))).intervalIntegrable _ _
  unfold primitive
  rw [funext he,hv,intervalIntegral.integral_add (hu f hf m) (hu g hg n),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem Covector.integrated (ha : Covector a b)
    (hs : ∀ i, ContDiff ℝ ∞ (a i)) (ht : ∀ i, ContDiff ℝ ∞ (b i)) :
    Covector (fun i => primitive (a i)) (fun i => primitive (b i)) := by
  intro i j p h
  constructor
  · apply primitive_linear (hs j) (ht j) _ _ _ _ (radial_axes.param i j p).symm
    intro t
    rw [(ha (radial_axes.update_domain h t)).1,radial_axes.update_Φ,radial_axes.update_jac h]
  · apply primitive_linear (hs j) (ht j) _ _ _ _ (radial_axes.param i j p).symm
    intro t
    rw [(ha (radial_axes.update_domain h t)).2,radial_axes.update_Φ,radial_axes.update_jac h]
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
