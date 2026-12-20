module

public import NullPenrose.Uniformization.FGRadialCost

/-!
# Transverse pressure on the finite gauges of an equality end

The angular fluxes of the connection and of the moving coframe cancel.
The remaining square is an explicit derivative. Integration of the
physical cross constraint with zero initial pressure fixes the level
pressure even in gauges with a nonconstant intercept.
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


namespace Branch

variable {S : Physical} (h : Branch S) (w : ℝ × ℝ) {s : ℝ}

include h

lemma level_radius (hs : s ∈ Icc 0 (S.X w).T) :
    S.fitted.rad s w.1 w.2 = s+S.u (nVec w.1 w.2) := by
  rw [GraphCoframe.rad,S.fitted.r_eq w hs]
  exact (S.comparison_radius _ w s).trans (h.saturated.radius w hs.1)

lemma trace_zero (hs : s ∈ Ico 0 (S.X w).T) :
    S.fitted.H (s,nVec w.1 w.2) + S.fitted.J S.fitted.torsion (s,nVec w.1 w.2) = 0 := by
  have ht : s ∈ Icc 0 (time S (skyPt w)) := by
    rw [time_eq S (pt_skyPt w).symm]
    exact Ico_subset_Icc_self hs
  have he := h.torsion (skyPt w) s ht
  rw [connection,intercept,pt_skyPt] at he
  rw [h.saturated.spin w hs,h.saturated.hodge w (Ico_subset_Icc_self hs),he,one_div,neg_smul,
    add_neg_cancel]

lemma divergence_zero (hs : s ∈ Ico 0 (S.X w).T) :
    jdiv S.fitted.H s w.1 w.2 + jdiv (S.fitted.J S.fitted.torsion) s w.1 w.2 = 0 := by
  let H := S.fitted.H
  let J := S.fitted.J S.fitted.torsion
  have hh : ContDiff ℝ 1 H := S.fitted_smooth.H_C1
  have hj : ContDiff ℝ 1 J := S.fitted_smooth.J_C1
  have hz : jdiv (H+J) s w.1 w.2 = 0 := by
    apply jdiv_zero_cap S.time.continuous (hh.add hj) (hs.2.trans_eq (S.graph w))
    intro θ φ hT
    exact h.trace_zero (θ,φ) ⟨hs.1,hT.trans_eq (S.graph (θ,φ)).symm⟩
  change jdiv H s w.1 w.2 + jdiv J s w.1 w.2 = 0
  rw [← hz]
  simp only [jdiv,fderiv_add (hh.differentiable one_ne_zero _) (hj.differentiable one_ne_zero _),
    _root_.add_apply,add_dotProduct]
  ring

lemma angular_square (hs : s ∈ Icc 0 (S.X w).T) :
    let x := nVec w.1 w.2
    S.fitted.J S.fitted.torsion (s,x) ⬝ᵥ S.fitted.torsion (s,x) =
      angularCost S (skyPt w)/(s+S.u x)^2 := by
  dsimp only
  have ht : s ∈ Icc 0 (time S (skyPt w)) := by rw [time_eq S (pt_skyPt w).symm]; exact hs
  have he := h.kinetic (skyPt w) ht
  rw [connection,intercept,pt_skyPt] at he
  rw [h.saturated.hodge w hs]
  change tproj (nVec w.1 w.2) (S.W s (nVec w.1 w.2)) ⬝ᵥ S.W s (nVec w.1 w.2) = _
  rw [dotProduct_comm,← tproj_dot_tan (tproj_tangent (nVec_dot_self _ _) _)]
  exact he

lemma cross (ν : ℝ) (hs : s ∈ Ico 0 (S.X w).T) :
    let r := s + S.u (nVec w.1 w.2)
    S.fitted.cross ν s w.1 w.2 = -1 + angularCost S (skyPt w)/r^2 - 3*ν*r^2 := by
  dsimp only
  have hm := Ico_subset_Icc_self hs
  have he : S.fitted.innerMatter s w.1 w.2 = 0 := by
    have ht := hs.2.le.trans (S.graph w).le
    have hh : s ∈ Icc 0 (time S (skyPt w)) := by rw [time_eq S (pt_skyPt w).symm]; exact hm
    have hz := h.vacuum _ _ hh
    rw [matter,pt_skyPt] at hz
    rw [S.fitted.innerMatter_eq _ _ ⟨hs.1,ht⟩]
    exact (ite_eq_left ht).trans hz
  have hv : S.fitted.q (s,nVec w.1 w.2) = (s+S.u (nVec w.1 w.2))^2 := h.saturated.area w hm
  have hp := add_pos_of_nonneg_of_pos hs.1 (S.upos _ (nVec_dot_self w.1 w.2))
  have hd := eq_neg_iff_add_eq_zero.mpr (h.divergence_zero w hs)
  rw [FittedMomentumCone.cross,h.level_radius w hm,he]
  dsimp only [GraphCoframe.gauss,GraphCoframe.divergence,GraphCoframe.square]
  rw [hv,hd,h.angular_square w hm]
  field_simp
  ring

def pressureField (ν u c s : ℝ) : ℝ := -s - c/(s+u) - ν*(s+u)^3

omit h in
lemma pressureField_derivative {ν u c s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) :
    HasDerivAt (pressureField ν u c) (-1 + c/(s+u)^2 - 3*ν*(s+u)^2) s := by
  have hr := add_pos_of_nonneg_of_pos hs hu
  have hd := (hasDerivAt_id' s).add_const u
  refine (((hasDerivAt_id' s).neg.sub ((hasDerivAt_const s c).div hd hr.ne')).sub
    ((hd.pow 3).const_mul ν)).congr_deriv ?_
  field_simp
  ring

theorem scaled (ν : ℝ) (hs : s ∈ Icc 0 (S.X w).T) :
    let F := pressureField ν (S.u (nVec w.1 w.2)) (angularCost S (skyPt w))
    S.fitted.scaledPressure ν s w.1 w.2 = F s - F 0 := by
  let F := pressureField ν (S.u (nVec w.1 w.2)) (angularCost S (skyPt w))
  let f (t : ℝ) := S.fitted.cross ν t w.1 w.2
  have hu := S.upos _ (nVec_dot_self w.1 w.2)
  have hc : ContinuousOn F (Icc 0 s) := continuousOn_of_forall_continuousAt
    fun t ht => (pressureField_derivative hu ht.1).continuousAt
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt F (f t) t :=
    (pressureField_derivative hu ht.1.le).congr_deriv
      (h.cross w ν ⟨ht.1.le,ht.2.trans_le hs.2⟩).symm
  have hf : Continuous f :=
    Continuous.comp (g := fun z : ℝ × ℝ × ℝ => S.fitted.cross ν z.1 z.2.1 z.2.2)
      (f := fun t => (t,w)) (FittedMomentumCone.cross_cont (K := S.fitted) S.fitted_smooth ν)
      (continuous_id.prodMk (continuous_const (y := w)))
  have hz := h.zero (skyPt w)
  rw [pt_skyPt] at hz
  dsimp only
  rw [FittedMomentumCone.scaledPressure,
    show S.fitted.p (nVec w.1 w.2) = 0 from hz,mul_zero,zero_add]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc hd (hf.intervalIntegrable _ _)

theorem pressure (ν : ℝ) (hs : s ∈ Icc 0 (S.X w).T) :
    let u := intercept S (skyPt w)
    let c := angularCost S (skyPt w)
    S.fitted.levelP ν s w.1 w.2 = (-s + c/u - c/(s+u) - ν*((s+u)^3-u^3))/(s+u)^2 := by
  dsimp only [intercept]
  rw [FittedMomentumCone.levelP,h.scaled w ν hs,h.level_radius w hs,pt_skyPt]
  unfold pressureField
  ring

end Branch

end Rest

end NullPenrose.Uniformization.FG
end
