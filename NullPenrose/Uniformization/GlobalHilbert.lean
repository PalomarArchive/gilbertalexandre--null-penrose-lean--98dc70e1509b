module

public import NullPenrose.Uniformization.GlobalRegularity

/-!
# Hilbert spaces for the spherical Hodge equation

A continuous ambient matrix field acts boundedly by multiplication.
Pointwise strict positivity on the compact unit sphere implies a
uniform coercivity bound on all L² fields.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



abbrev Vec := Lp Fit.E3 2 skyMeasure
abbrev Tensor := C(Sph,End3)

def liftOp : End3 →L[ℝ] Fit.E3 →L[ℝ] Fit.E3 :=
  LinearMap.toContinuousLinearMap {
    toFun A := liftE A
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

lemma liftOp_apply (A : End3) (v : Fit.E3) :
    liftOp A v = CK.lift (A (ofLpL v)) := rfl

lemma liftOp_inner (A : End3) (u v : Fit.E3) :
    ⟪liftOp A u,v⟫ = A (ofLpL u) ⬝ᵥ ofLpL v := by rw [← dotE_eq_inner]; rfl

def mult : Tensor →L[ℝ] Vec →L[ℝ] Vec :=
  (liftOp.holderL skyMeasure ⊤ 2 2).comp (ContinuousMap.toLp ⊤ skyMeasure ℝ)

lemma mult_apply (A : Tensor) (v : Vec) :
    ∀ᵐ x ∂skyMeasure, mult A v x = liftOp (A x) (v x) := by
  have h : (ContinuousMap.toLp ⊤ skyMeasure ℝ A : Sph → End3) =ᵐ[skyMeasure] A :=
    ContinuousMap.coeFn_toLp skyMeasure A
  unfold mult
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [liftOp.coeFn_holder (r := 2)
    (ContinuousMap.toLp ⊤ skyMeasure ℝ A) v, h] with x hx h'
  rw [hx, h']

def Positive (A : Tensor) : Prop :=
  ∀ x u, u ≠ 0 → 0 < A x u ⬝ᵥ u

lemma Positive.minorant {A : Tensor} (h : Positive A) :
    ∃ c > 0, ∀ x : Sph, ∀ u : Fit.E3, c * ‖u‖^2 ≤ ⟪liftOp (A x) u, u⟫ := by
  let B (p : Sph × Sph) := ⟪liftOp (A p.1) (p.2:Fit.E3), (p.2:Fit.E3)⟫
  have hc : Continuous B :=
    ((liftOp.continuous.comp (A.continuous.comp continuous_fst)).clm_apply
      (continuous_subtype_val.comp continuous_snd)).inner
        (continuous_subtype_val.comp continuous_snd)
  obtain ⟨p,_,hm⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set (Sph × Sph)).Nonempty from ⟨(north,north), mem_univ _⟩)
    hc.continuousOn
  have hp : 0 < B p := by
    rw [show B p = A p.1 (pt p.2) ⬝ᵥ pt p.2 from liftOp_inner _ _ _]
    refine h p.1 _ ?_
    intro hz
    have hu : pt p.2 ⬝ᵥ pt p.2 = 1 := ofLp_dot_self _
    simp [hz] at hu
  refine ⟨B p,hp,fun x u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  have hn := norm_pos_iff.mpr hu
  let y : Sph := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne'])⟩
  have he : u = ‖u‖ • (y:Fit.E3) := (smul_inv_smul₀ hn.ne' u).symm
  conv_rhs => rw [he]
  rw [map_smul,real_inner_smul_left, real_inner_smul_right]
  exact (mul_le_mul_of_nonneg_right (hm (mem_univ (x,y))) (sq_nonneg ‖u‖)).trans_eq
    (by change ⟪liftOp (A x) (y:Fit.E3),(y:Fit.E3)⟫ * _ = _; ring)


lemma Positive.bound {A : Tensor} (h : Positive A) :
    ∃ c > 0, ∀ u : Vec, c * ‖u‖ * ‖u‖ ≤ ⟪mult A u,u⟫ := by
  obtain ⟨c,hc,ha⟩ := h.minorant
  refine ⟨c,hc,fun u => ?_⟩
  rw [mul_assoc,← sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,
    ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner _ _).const_mul c)
    (L2.integrable_inner _ _) ?_
  filter_upwards [mult_apply A u] with x hx
  rw [hx,real_inner_self_eq_norm_sq]
  exact ha _ _

section Project

variable (Z : Submodule ℝ Vec) [CompleteSpace Z]

def restriction (A : Tensor) : Z →L[ℝ] Z :=
  Z.orthogonalProjectionOnto.comp ((mult A).comp Z.subtypeL)

lemma restriction_inner (A : Tensor) (u v : Z) :
    ⟪restriction Z A u,v⟫ = ⟪mult A u,v⟫ := by
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v _

lemma smooth_restriction {k : ℕ} : ContDiff ℝ k (restriction Z) := by
  have hm := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := k)
    (E := Tensor) (F := Vec →L[ℝ] Vec) mult
  exact contDiff_const.clm_comp (hm.clm_comp contDiff_const)

lemma Positive.invertible {A : Tensor} (h : Positive A) :
    (restriction Z A).IsInvertible := by
  let B := (innerSL ℝ).comp (restriction Z A)
  have hb : IsCoercive B := by
    obtain ⟨c,hc,he⟩ := h.bound
    refine ⟨c,hc,fun u => ?_⟩
    change c * ‖u‖ * ‖u‖ ≤ ⟪restriction Z A u,u⟫
    rw [restriction_inner]
    exact he u
  refine ⟨hb.continuousLinearEquivOfBilin,?_⟩
  apply ContinuousLinearMap.ext
  intro u
  exact ext_inner_right ℝ (fun v => hb.continuousLinearEquivOfBilin_apply u v)

/-- Variational inverse of a positive matrix field on a closed subspace. -/
def solution (A : Tensor) (b : Vec) : Z :=
  (restriction Z A).inverse (Z.orthogonalProjectionOnto b)

lemma solution_smooth {A : Tensor} {b : Vec} {k : ℕ} (h : Positive A) :
    ContDiffAt ℝ k (uncurry (solution Z)) (A,b) := by
  have hi := ((Positive.invertible Z h).contDiffAt_map_inverse (n := k)).comp
    (A,b) ((smooth_restriction Z).comp contDiff_fst).contDiffAt
  exact hi.clm_apply (Z.orthogonalProjectionOnto.contDiff.comp contDiff_snd).contDiffAt

lemma solution_iff {A : Tensor} {b : Vec} {u : Z} (h : Positive A) :
    solution Z A b = u ↔ ∀ v : Z, ⟪mult A u,v⟫ = ⟪b,v⟫ := by
  have hp (v : Z) : ⟪b,v⟫ = ⟪Z.orthogonalProjectionOnto b,v⟫ :=
    (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v b).symm
  simp_rw [← restriction_inner Z,hp]
  have he : (∀ v : Z, ⟪restriction Z A u,v⟫ = ⟪Z.orthogonalProjectionOnto b,v⟫) ↔
      restriction Z A u = Z.orthogonalProjectionOnto b :=
    ⟨ext_inner_right ℝ, fun he v => by rw [he]⟩
  rw [he,solution]
  obtain ⟨e,he⟩ := Positive.invertible Z h
  rw [← he,ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_eq.trans eq_comm

end Project

end

end NullPenrose.Uniformization.Global
