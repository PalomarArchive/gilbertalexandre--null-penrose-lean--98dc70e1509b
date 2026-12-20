module

public import NullPenrose.Uniformization.FGSaturation

/-!
# Exact momentum law on saturated finite branches

In a finite sky the intercept u may be angularly varying. The mixed
current vanishes by the dominant energy condition and focusing. The
covariant momentum equation then integrates to
`(s+u)² W(s) = u² W(0) − s du` in the round tangent axes. The proof
uses the commuted coframe identity and includes both endpoint traces.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


namespace MomentumLaw

variable {S : Physical} (h : S.Saturated) (w : ℝ × ℝ) {s : ℝ}

lemma scalar_cofactor (r : ℝ) (v : Plane) : Momentum.P (r • (1:M2)) v = r • v := by
  ext i
  fin_cases i <;> simp [Momentum.P]

include h

lemma expansion_eq (hs : 0 ≤ s) :
    expansion (S.X w) s = (s + S.u (nVec w.1 w.2))⁻¹ • (1 : M2) := by
  have hp := add_pos_of_nonneg_of_pos hs (S.upos _ (nVec_dot_self w.1 w.2))
  rw [expansion,h.coframe w hs,h.velocity w hs,Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj] <;> field_simp

lemma difference_derivative (hs : s ∈ Ioo 0 (S.X w).T) (i : Fin 2) :
    let p := nVec w.1 w.2
    let g := tgrad S.u p ⬝ᵥ axes w i
    HasDerivAt (fun t => g - (t + S.u p) * components S.W w t i)
      ((s+S.u p)⁻¹ * (g + (s+S.u p) * components S.W w s i)) s := by
  dsimp only
  have hd := S.vector_equation w hs i
  rw [Physical.plusForm,expansion_eq h w hs.1.le,h.column w ⟨hs.1.le,hs.2⟩,
    h.coframe w hs.1.le,h.current w (Ioo_subset_Icc_self hs),
    scalar_cofactor,scalar_cofactor,smul_zero,Pi.zero_apply,sub_zero,
    Matrix.smul_mulVec,Matrix.one_mulVec] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  rw [Physical.derivativeForm,h.column w ⟨ht.1.le,ht.2⟩,h.coframe w ht.1.le,scalar_cofactor]
  rfl

lemma constant_momentum (hs : s ∈ Ioo 0 (S.X w).T) (i : Fin 2) :
    let p := nVec w.1 w.2
    let g := tgrad S.u p ⬝ᵥ axes w i
    HasDerivAt (fun t => (t + S.u p) * (g - (t+S.u p) * components S.W w t i) - 2*g*t)
      0 s := by
  dsimp only
  have hp := add_pos_of_nonneg_of_pos hs.1.le (S.upos _ (nVec_dot_self w.1 w.2))
  refine ((((hasDerivAt_id' s).add_const _).mul (difference_derivative h w hs i)).sub
    ((hasDerivAt_id' s).const_mul _)).congr_deriv ?_
  field_simp
  ring

lemma momentum (hs : s ∈ Icc 0 (S.X w).T) (i : Fin 2) :
    let p := nVec w.1 w.2
    (s + S.u p)^2 * components S.W w s i =
      S.u p ^ 2 * components S.W w 0 i - s * (tgrad S.u p ⬝ᵥ axes w i) := by
  let p := nVec w.1 w.2
  let g := tgrad S.u p ⬝ᵥ axes w i
  let f (t : ℝ) := (t+S.u p) * (g - (t+S.u p) * components S.W w t i) - 2*g*t
  have hw : Continuous (fun t => components S.W w t i) :=
    (S.hW.continuous.comp (continuous_id.prodMk continuous_const)).dotProduct continuous_const
  have hc : Continuous f :=
    ((continuous_id.add continuous_const).mul
      (continuous_const.sub ((continuous_id.add continuous_const).mul hw))).sub
      (continuous_const.mul continuous_id)
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc.continuousOn
    (fun t ht => constant_momentum h w ⟨ht.1,ht.2.trans_le hs.2⟩ i) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero,f,p,g] at h0
  dsimp only
  linarith

open Tensor

/-- Equality in the ambient tangent plane, including the poles. -/
theorem connection_law (x : Sph) (hs : s ∈ Icc 0 (time S x)) :
    (s + intercept S x)^2 • connection S x s =
      intercept S x ^ 2 • connection S x 0 - s • tgrad S.u (pt x) := by
  obtain ⟨η,hη⟩ := represents x
  rw [time_eq S hη] at hs
  rw [intercept,connection,connection,← hη,Observer.n]
  have hx := nVec_dot_self η.1 η.2
  apply tangent_ext (axes_frame η)
  · rw [smul_dotProduct,tproj_tangent hx,smul_zero]
  · rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,tproj_tangent hx,
      tgrad_tan _ _ hx,smul_zero,smul_zero,sub_zero]
  rw [project_smul,project_sub,project_smul,project_smul,project_tangent (axes_frame η),
    project_tangent (axes_frame η)]
  exact funext (momentum h η hs)

theorem connection_formula (x : Sph) (hs : s ∈ Icc 0 (time S x)) :
    connection S x s = ((s + intercept S x)^2)⁻¹ •
      (intercept S x ^ 2 • connection S x 0 - s • tgrad S.u (pt x)) := by
  have hr := add_pos_of_nonneg_of_pos hs.1 (intercept_pos S x)
  rw [← connection_law h x hs,inv_smul_smul₀ (pow_ne_zero _ hr.ne')]

lemma jump_zero (Q : Trial) :
    jump ((S.comparison Q).ray w) = 0 := by
  have he : ((S.comparison Q).ray w).X.r 0 = ((S.comparison Q).ray w).X.u :=
    (S.comparison_radius Q w 0).trans (h.initial w)
  have ht := ((S.comparison Q).ray w).X.hT.le
  rw [jump, Optical.conformal_first he ht, Optical.anticonformal_first he ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma outer_trace :
    Momentum.project (axes w) (S.outerTrace (nVec w.1 w.2)) = components S.W w (S.X w).T := by
  let Q := S.solution.trial
  let G := S.comparison Q
  let t := (G.ray w).X.T
  have ha : S.fields.angular G w t = Turn.vec (Q.angle w) (components S.W w t) := by
    have hf := S.inner_connection Q w (s := t) le_rfl
    rw [Fields.w,ite_eq_left le_rfl] at hf
    exact hf
  rw [← sub_eq_zero]
  apply (Turn.vec_eq_zero (Q.angle w) _).mp
  rw [Turn.vec_sub,sub_eq_zero,← S.trace_projection]
  change S.fields.outer G w t = Turn.vec (Q.angle w) (components S.W w t)
  rw [← ha]
  ext i
  have ht := S.trace Q w i
  dsimp only at ht
  rw [jump_zero h] at ht
  simp only [Matrix.zero_apply,zero_mul,add_zero] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (G.ray w).X.hTu.ne')

lemma outer_tangent (x : Sph) :
    tproj (pt x) (S.outerTrace (pt x)) = connection S x (time S x) := by
  obtain ⟨η,hη⟩ := represents x
  rw [time_eq S hη,connection,← hη,Observer.n]
  exact tangent_ext (axes_frame η) (tproj_tangent (nVec_dot_self _ _) _)
    (tproj_tangent (nVec_dot_self _ _) _)
      ((project_tangent (axes_frame η) _).trans
        ((outer_trace h η).trans (project_tangent (axes_frame η) _).symm))

end MomentumLaw

end Rest

end NullPenrose.Uniformization.FG
end
