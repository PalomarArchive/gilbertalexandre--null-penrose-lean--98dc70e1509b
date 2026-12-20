module

public import NullPenrose.Uniformization.BondiRNAngle
public import NullPenrose.Uniformization.BondiSphericalMap

/-!
# Parallel frame and positive angular Jacobian

The spherical connecting fields are measured in the transported
longitudinal and transverse directions. Their determinant is the
coframe determinant divided by the two positive optical lengths.
Thus each fixed areal sphere is covered exactly once.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open scoped Matrix

/-- Parallel transport of the unit impact direction. The second
basis vector stays fixed along this great circle. -/
def parallel (Z : Test θ) (ω : Angle) (r : ℝ) :=
  Cangle θ Z.a (Z.d ω ^ 2) r • Z.basis ω 0 +
    (Z.d ω * Sangle θ Z.a (Z.d ω ^ 2) r) • sky ω

lemma adapted (Z : Test θ) (ω : Angle) :
    Z.b (sky ω) = Z.d ω • Z.basis ω 0 :=
  b_eq_adapted Z.htan _ _

lemma direction_eq (Z : Test θ) (ω : Angle) (r : ℝ) :
    direction Z r (sky ω) =
      Cangle θ Z.a (Z.d ω ^ 2) r • sky ω -
        (Z.d ω * Sangle θ Z.a (Z.d ω ^ 2) r) • Z.basis ω 0 := by
  rw [direction,← Z.d_sq,adapted,smul_smul,mul_comm]

lemma parallel_frame (Z : Test θ) (ω : Angle) (r : ℝ) :
    Frame (parallel Z ω r) (Z.basis ω 1) (direction Z r (sky ω)) := by
  have F : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  have h := angle_norm θ Z.a (Z.d ω) r
  rw [← mul_pow] at h
  rw [parallel,direction_eq]
  refine ⟨?_,F.hv,?_,?_⟩
  · simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      F.hu,F.hxx,F.hux,(dotProduct_comm (sky ω) _).trans F.hux]
    linarith
  · simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,F.huv,
      (dotProduct_comm (sky ω) _).trans F.hvx,mul_zero,add_zero]
  have he : sky ω ⨯₃ Z.basis ω 1 = -Z.basis ω 0 := by
    rw [← F.hx,cross_cross_eq_smul_sub_smul,F.huv,F.hv,zero_smul,one_smul,zero_sub]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,F.hx,he,smul_neg,
    sub_eq_add_neg]

lemma direction_unit (Z : Test θ) (r : ℝ) {x : V3} (hx : x ⬝ᵥ x = 1) :
    direction Z r x ⬝ᵥ direction Z r x = 1 := by
  obtain ⟨x,rfl⟩ := Sky.point_of_unit hx
  obtain ⟨ω,_,rfl⟩ := exists_skyDomain_eq x
  exact (parallel_frame Z ω r).hxx

lemma cross_diff (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) (v : V3) :
    fderiv ℝ (direction Z r) (sky ω) v ⬝ᵥ Z.basis ω 1 =
      Cangle θ Z.a (Z.d ω ^ 2) r * (v ⬝ᵥ Z.basis ω 1) -
      Sangle θ Z.a (Z.d ω ^ 2) r * (fderiv ℝ Z.b (sky ω) v ⬝ᵥ Z.basis ω 1) := by
  have F : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  rw [direction_derivative F.hxx hr v,← Z.d_sq,adapted]
  simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,F.huv,
    (dotProduct_comm (sky ω) _).trans F.hvx,mul_zero,add_zero]

lemma parallel_diff (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) {v : V3}
    (hv : v ⬝ᵥ sky ω = 0) :
    fderiv ℝ (direction Z r) (sky ω) v ⬝ᵥ parallel Z ω r =
      v ⬝ᵥ Z.basis ω 0 -
      sensitivity θ Z.a (Z.d ω ^ 2) r * (fderiv ℝ Z.b (sky ω) v ⬝ᵥ Z.basis ω 0) := by
  have F : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  have he := normal_derivative Z F.hxx hv
  rw [adapted,smul_dotProduct,smul_eq_mul,dotProduct_comm _ v] at he
  rw [direction_derivative F.hxx hr v,← Z.d_sq,adapted,parallel]
  simp only [sub_dotProduct,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,F.hu,F.hux,F.hxx,(dotProduct_comm (sky ω) _).trans F.hux,hv,he]
  linear_combination
    (v ⬝ᵥ Z.basis ω 0 - sensitivity θ Z.a (Z.d ω ^ 2) r *
      (fderiv ℝ Z.b (sky ω) v ⬝ᵥ Z.basis ω 0)) * angle_norm θ Z.a (Z.d ω) r -
    Cangle θ Z.a (Z.d ω ^ 2) r * (fderiv ℝ Z.b (sky ω) v ⬝ᵥ Z.basis ω 0) *
      Sangle_identity (subcritical Z ω) hr

lemma H_entry (Z : Test θ) (ω : Angle) (i j : Fin 2) :
    Z.H ω i j = fderiv ℝ Z.b (sky ω) (Z.basis ω j) ⬝ᵥ Z.basis ω i :=
  Hadapt_apply _ _ _ _ _

lemma basis_orthonormal (Z : Test θ) (ω : Angle) (i j : Fin 2) :
    Z.basis ω j ⬝ᵥ Z.basis ω i = (1:M2) i j := by
  rw [dotProduct_comm, Matrix.one_apply]
  exact ehat_dot _ _ _ _ _

lemma basis_tangent (Z : Test θ) (ω : Angle) (i : Fin 2) :
    Z.basis ω i ⬝ᵥ sky ω = 0 := ehat_tan _ _ _ _

lemma first_eq (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) (j : Fin 2) :
    coframe Z ω r 0 j = g θ Z.a (Z.d ω ^ 2) r *
      (fderiv ℝ (direction Z r) (sky ω) (Z.basis ω j) ⬝ᵥ parallel Z ω r) := by
  rw [coframe,frame_first,parallel_diff Z ω hr (basis_tangent Z ω j),
    H_entry,basis_orthonormal]

lemma second_eq (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) (j : Fin 2) :
    coframe Z ω r 1 j = r *
      (fderiv ℝ (direction Z r) (sky ω) (Z.basis ω j) ⬝ᵥ Z.basis ω 1) := by
  rw [coframe,frame_second,cross_diff Z ω hr,H_entry,basis_orthonormal]

lemma retarded_parallel {p : V3 → ℝ} (hp : Generates Z p) (ω : Angle) (hr : Z.a ≤ r)
    {v : V3} (hv : v ⬝ᵥ sky ω = 0) :
    fderiv ℝ (retarded Z p r) (sky ω) v =
      Z.d ω * (fderiv ℝ (direction Z r) (sky ω) v ⬝ᵥ parallel Z ω r) := by
  have F : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  rw [retarded_derivative F.hxx hr hp hv,adapted,smul_dotProduct,dotProduct_smul,
    parallel_diff Z ω hr hv, ← Z.d_sq, dotProduct_comm _ v,smul_eq_mul,smul_eq_mul]
  ring

lemma direction_tangent (Z : Test θ) (hr : Z.a ≤ r) {x v : V3}
    (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ x = 0) :
    fderiv ℝ (direction Z r) x v ⬝ᵥ direction Z r x = 0 := by
  obtain ⟨x,rfl⟩ := Sky.point_of_unit hx
  have hf := (direction_smooth hx hr).comp (pt x) (show ContDiffAt ℝ 2
    (fun y : V3 => (r,y)) (pt x) by fun_prop)
  have hd : HasFDerivAt (direction Z r) (fderiv ℝ (direction Z r) (pt x)) (pt x) :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hc := (Calderon.dotBL.hasFDerivAt.comp (pt x) hd).clm_apply hd
  have he := Bondi.Rest.tangent_congr (G := fun _ => (1:ℝ))
    (fun w => direction_unit Z r (pt_dot_self w)) hc.differentiableAt
    (differentiableAt_const _) hv
  rw [hc.fderiv,fderiv_const_apply] at he
  change direction Z r (pt x) ⬝ᵥ fderiv ℝ (direction Z r) (pt x) v +
    fderiv ℝ (direction Z r) (pt x) v ⬝ᵥ direction Z r (pt x) = 0 at he
  rw [dotProduct_comm] at he
  linarith

lemma planar_det {u v x : V3} (F : Frame u v x) (a b : V3) :
    triple a b x = (a ⬝ᵥ u) * (b ⬝ᵥ v) - (a ⬝ᵥ v) * (b ⬝ᵥ u) := by
  rw [F.triple_eq, F.hxx, (dotProduct_comm x u).trans F.hux, (dotProduct_comm x v).trans F.hvx]
  ring

lemma frame_change {u v u' v' x : V3} (F : Frame u v x) (G : Frame u' v' x)
    (L : V3 →L[ℝ] V3) (z : V3) :
    triple (L u') (L v') z = triple (L u) (L v) z := by
  have he := G.triple_uvx
  rw [planar_det F] at he
  have hu := F.decomp u'
  have hv := F.decomp v'
  rw [G.hux,zero_smul,add_zero] at hu
  rw [G.hvx,zero_smul,add_zero] at hv
  rw [hu,hv]
  simp only [map_add,map_smul,triple,LinearMap.add_apply,LinearMap.smul_apply,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dot_self_cross,show L v ⬝ᵥ L u ⨯₃ z = -(L u ⬝ᵥ L v ⨯₃ z) from triple_swap12 _ _ _]
  linear_combination (L u ⬝ᵥ L v ⨯₃ z) * he

/-- The positive determinant of the complete coframe gives exactly
the round Jacobian, including the longitudinal optical speed. -/
theorem jacobian (Z : Test θ) (ω : Angle) (hr : Z.a ≤ r) {u v : V3}
    (F : Frame u v (sky ω)) :
    (coframe Z ω r).det =
      g θ Z.a (Z.d ω ^ 2) r * r *
        triple (fderiv ℝ (direction Z r) (sky ω) u)
          (fderiv ℝ (direction Z r) (sky ω) v) (direction Z r (sky ω)) := by
  have G : Frame (Z.basis ω 0) (Z.basis ω 1) (sky ω) := hat_frame _ _ _
  rw [frame_change G F,planar_det (parallel_frame Z ω r),Matrix.det_fin_two,
    first_eq Z ω hr,second_eq Z ω hr,first_eq Z ω hr,second_eq Z ω hr]
  ring

theorem Realized.positive_map (h : Realized S Z) (hr : Z.a ≤ r) :
    Sky.Positive (direction Z r) := by
  intro x u v F
  obtain ⟨ω,_,rfl⟩ := exists_skyDomain_eq x
  change Frame u v (sky ω) at F
  have he := h.positive ω hr
  rw [jacobian Z ω hr F] at he
  have hs := subcritical Z ω
  have hr' := Z.ha.trans_le hr
  exact pos_of_mul_pos_right he
    (mul_nonneg (mul_nonneg hr'.le (D_pos hs.range (hs.range.left.le.trans hr)).le) hr'.le)

theorem Realized.diffeo (h : Realized S Z) (hr : Z.a ≤ r) :
    Sky.PositiveDiffeo (direction Z r) 2 := by
  apply Sky.positive_diffeo_of_positive_order (n := 2) (by norm_num) _
    (fun x => direction_unit Z _ (pt_dot_self x)) (h.positive_map hr)
  intro x
  exact (direction_smooth (pt_dot_self x) hr).comp (pt x)
    (show ContDiffAt ℝ 2 (fun y : V3 => (r,y)) (pt x) by fun_prop)

end Exterior

end NullPenrose.ShearedFit.RN
