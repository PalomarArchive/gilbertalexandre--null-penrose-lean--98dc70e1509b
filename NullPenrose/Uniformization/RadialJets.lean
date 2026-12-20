module

public import NullPenrose.Uniformization.CKGauge

/-!
# Radial extension and tangential first jets on the sphere

The ambient norm on coordinate triples is a supremum norm. The sphere
and radial projection use the Euclidean norm of the corresponding
Hilbert vector. A fixed open annulus permits taking limits of first jets
without changing the domain of the extensions.
-/

@[expose] public section

namespace NullPenrose.Uniformization.CK

noncomputable section

open MeasureTheory Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder

/-- Orthogonal projection onto the plane perpendicular to the unit vector `p`. -/
def project (p : V3) : End3 := ContinuousLinearMap.id ℝ V3 - (dotLV p).smulRight p

lemma project_apply (p u : V3) : project p u = u - (p ⬝ᵥ u) • p := rfl

lemma project_tan (x : Sph) (u : V3) : pt x ⬝ᵥ project (pt x) u = 0 := by
  rw [project_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul, pt_dot_self, mul_one, sub_self]

lemma project_self (x : Sph) : project (pt x) (pt x) = 0 := by
  rw [project_apply, pt_dot_self, one_smul, sub_self]

lemma project_eq {p u : V3} (h : p ⬝ᵥ u = 0) : project p u = u := by
  rw [project_apply, h, zero_smul, sub_zero]

lemma project_symm (p u v : V3) : project p u ⬝ᵥ v = project p v ⬝ᵥ u := by
  rw [project_apply, project_apply, sub_dotProduct, sub_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, dotProduct_comm u v, mul_comm]

def pole (v : V3) := radE (lift v)

def radial (v : V3) := pt (pole v)

@[simp] lemma pole_pt (x : Sph) : pole (pt x) = x := radE_sph x

@[simp] lemma radial_pt (x : Sph) : radial (pt x) = pt x := by rw [radial, pole_pt]

lemma radial_unit (v : V3) : radial v ⬝ᵥ radial v = 1 := pt_dot_self (pole v)

lemma radial_near {v : V3} (hv : lift v ≠ 0) :
    radial =ᶠ[𝓝 v] ofLpL ∘ nrmE ∘ lift := by
  filter_upwards [lift.continuous.continuousAt (x := v) |>.preimage_mem_nhds
    (isOpen_ne_zero.mem_nhds hv)] with w hw
  exact congrArg ofLpL (radE_coe hw)

lemma radial_smooth {v : V3} (hv : lift v ≠ 0) :
    ContDiffAt ℝ 1 radial v :=
  (ofLpL.contDiff.contDiffAt.comp v ((contDiffAt_nrmE hv).comp v
    lift.contDiff.contDiffAt)).congr_of_eventuallyEq (radial_near hv)

lemma pole_cont {v : V3} (hv : lift v ≠ 0) : ContinuousAt pole v := by
  have h : ContinuousAt (fun z => lift (radial z)) v :=
    lift.continuous.continuousAt.comp (radial_smooth hv).continuousAt
  exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr h

lemma fderiv_radial_pt (x : Sph) : fderiv ℝ radial (pt x) = project (pt x) := by
  have hv : lift (pt x) ≠ 0 := sph_ne_zero x
  have h := ofLpL.hasFDerivAt.comp (pt x)
    ((hasFDerivAt_nrmE hv).comp (pt x) lift.hasFDerivAt)
  rw [(radial_near hv).fderiv_eq, h.fderiv, lift_pt, fderiv_nrmE_sph]
  ext1 u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, rk1_apply, ← dotE_eq_inner, map_sub, map_smul, ofLpL_lift]
  rfl

lemma radial_der_tan {v : V3} (hv : lift v ≠ 0) (u : V3) :
    radial v ⬝ᵥ fderiv ℝ radial v u = 0 := by
  have hd : DifferentiableAt ℝ radial (v + (0:ℝ) • u) := by
    simpa using (radial_smooth hv).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.comp_hasDerivAt 0 ((SphericalExp.line_deriv u).const_add v)
  have hr := hasDerivAt_dot h h
  have hz : HasDerivAt (fun t : ℝ => radial (v + t • u) ⬝ᵥ radial (v + t • u)) 0 0 := by
    simp_rw [radial_unit]; exact hasDerivAt_const _ _
  have he := hr.unique hz
  simp only [Function.comp_apply, zero_smul, add_zero] at he
  rw [dotProduct_comm (fderiv ℝ radial v u)] at he
  linarith

/-- An open Euclidean annulus containing the entire sky. -/
def shell : Set V3 := {v | 1 / 2 < ‖lift v‖ ∧ ‖lift v‖ < 2}

lemma shell_open : IsOpen shell :=
  (isOpen_lt continuous_const lift.continuous.norm).inter
    (isOpen_lt lift.continuous.norm continuous_const)

lemma shell_ne {v : V3} (hv : v ∈ shell) : lift v ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num : (0:ℝ) < 1 / 2) hv.1)

lemma shell_pt (x : Sph) : pt x ∈ shell := by
  norm_num [shell]

lemma shell_cont_der : ContinuousOn (fderiv ℝ radial) shell :=
  (show ContDiffOn ℝ 1 radial shell from fun _ hv =>
    (radial_smooth (shell_ne hv)).contDiffWithinAt).continuousOn_fderiv_of_isOpen
    shell_open le_rfl

lemma shell_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ shell, ‖fderiv ℝ radial v‖ ≤ M := by
  let K := {v : V3 | 1 / 2 ≤ ‖lift v‖ ∧ ‖lift v‖ ≤ 2}
  have hc : IsClosed K := (isClosed_le continuous_const lift.continuous.norm).inter
    (isClosed_le lift.continuous.norm continuous_const)
  have hb : Bornology.IsBounded K :=
    (Metric.isBounded_closedBall (x := (0:V3)) (r := 2)).subset fun v hv =>
      mem_closedBall_zero_iff.mpr ((norm_ofLp_le (lift v)).trans hv.2)
  have hK := Metric.isCompact_of_isClosed_isBounded hc hb
  have hd : ContinuousOn (fderiv ℝ radial) K := by
    intro v hv
    have hn : lift v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) hv.1)
    exact ((radial_smooth hn).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd
  exact ⟨max M 0, le_max_right _ _, fun v hv =>
    (hM v ⟨hv.1.le, hv.2.le⟩).trans (le_max_left _ _)⟩

end

end NullPenrose.Uniformization.CK
