module

public import NullPenrose.Characteristic.CollarConnection

/-!
# Tangential curvature of a Gaussian-null metric

Curvature with both differentiation directions tangent to the hypersurface
only needs the connection along the hypersurface. All derivatives here are
Fréchet derivatives of the fields in the specified metric.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus

namespace Collar

lemma read_deriv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B)
    {G : ℝ × V3 → A} (hG : ContDiff ℝ 1 G) (z u : ℝ × V3) :
    fderiv ℝ (fun y => L (G y)) z u = L (fderiv ℝ G z u) := by
  have h := L.hasFDerivAt.comp z (((hG.differentiable one_ne_zero) z).hasFDerivAt)
  rw [show (fun y => L (G y)) = L ∘ G from rfl, h.fderiv]
  rfl

lemma d_read_vec {G : ℝ × V3 → V3} (hG : ContDiff ℝ 1 G) (z u : ℝ × V3) (e : V3) :
    fderiv ℝ (fun y => G y ⬝ᵥ e) z u = fderiv ℝ G z u ⬝ᵥ e := by
  simp only [dotProduct_comm _ e]
  let L : V3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ⟨⟨fun v => e ⬝ᵥ v, fun a b => dotProduct_add e a b⟩, fun c a => dotProduct_smul c e a⟩
  exact read_deriv L hG z u

lemma d_read_1 {G : ℝ × V3 → E} (hG : ContDiff ℝ 1 G) (z u : ℝ × V3) :
    (fderiv ℝ G z u).1 = fderiv ℝ (fun y => (G y).1) z u :=
  (read_deriv (ContinuousLinearMap.fst ℝ ℝ (ℝ × V3)) hG z u).symm

lemma d_read_2 {G : ℝ × V3 → E} (hG : ContDiff ℝ 1 G) (z u : ℝ × V3) :
    (fderiv ℝ G z u).2.1 = fderiv ℝ (fun y => (G y).2.1) z u :=
  (read_deriv ((ContinuousLinearMap.fst ℝ ℝ V3).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × V3))) hG z u).symm

lemma d_read_3 {G : ℝ × V3 → E} (hG : ContDiff ℝ 1 G) (z u : ℝ × V3) (e : V3) :
    (fderiv ℝ G z u).2.2 ⬝ᵥ e = fderiv ℝ (fun y => (G y).2.2 ⬝ᵥ e) z u := by
  have hs := read_deriv ((ContinuousLinearMap.snd ℝ ℝ V3).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × V3))) hG z u
  have hc : ContDiff ℝ 1 (fun y => (G y).2.2) := hG.snd.snd
  rw [d_read_vec hc]
  exact congrArg (fun w : V3 => w ⬝ᵥ e) hs.symm

lemma d_read_mul {g : ℝ × V3 → ℝ} (hg : ContDiff ℝ 1 g) (c : ℝ) (z u : ℝ × V3) :
    fderiv ℝ (fun y => g y * c) z u = fderiv ℝ g z u * c := by
  have h := ((hg.differentiable one_ne_zero) z).hasFDerivAt.mul_const c
  erw [h.fderiv]
  simp [mul_comm]

lemma d_snd (z u : ℝ × V3) : fderiv ℝ (fun y : ℝ × V3 => y.2) z u = u.2 := by
  rw [fderiv_snd]
  rfl

lemma d_dot (z u : ℝ × V3) (e : V3) :
    fderiv ℝ (fun y : ℝ × V3 => y.2 ⬝ᵥ e) z u = u.2 ⬝ᵥ e := by
  rw [d_read_vec contDiff_snd, d_snd]

namespace Fields

variable (F : Fields)

lemma hW1 : ContDiff ℝ 1 F.W := F.hW.of_le (by norm_num)
lemma hL1 : ContDiff ℝ 1 F.L := F.hL.of_le (by norm_num)
lemma hq1 : ContDiff ℝ 1 F.q := F.q_C2.of_le (by norm_num)
lemma hp1 : ContDiff ℝ 1 F.p := F.hp.of_le (by norm_num)
lemma hUread (e : V3) : ContDiff ℝ 1 (fun y => F.U y ⬝ᵥ e) :=
  contDiff_dot F.U_C1 contDiff_const

lemma dL_read (z u w : ℝ × V3) :
    fderiv ℝ (fun y => fderiv ℝ F.L y u) z w =
      fderiv ℝ (fderiv ℝ F.L) z w u :=
  read_deriv (ContinuousLinearMap.apply ℝ _ u) (F.hL.fderiv_right (by norm_num)) z w

/-- Commutation of the angular derivative with the affine derivative,
as a consequence of the C² regularity of the log radius. -/
lemma dU_ell (z : ℝ × V3) {e : V3} (he : e ⬝ᵥ z.2 = 0) :
    fderiv ℝ F.U z (1, 0) ⬝ᵥ e = fderiv ℝ F.rho z (0, e) := by
  have heq : (fun s => F.U (s, z.2) ⬝ᵥ e) = fun s => fderiv ℝ F.L (s, z.2) (0, e) := by
    funext s
    rw [U, tproj_dot_tan he, gx_dot]
  have hf : ContDiff ℝ 1 (fun y => fderiv ℝ F.L y (0, e)) :=
    (F.hL.fderiv_right (by norm_num)).clm_apply contDiff_const
  have h := hasDerivAt_ds ((F.hUread e).differentiable one_ne_zero) z.1 z.2
  rw [heq] at h
  have h' := h.unique (hasDerivAt_ds (hf.differentiable one_ne_zero) z.1 z.2)
  change fderiv ℝ (fun y => F.U y ⬝ᵥ e) z (1, 0) =
    fderiv ℝ (fun y => fderiv ℝ F.L y (0, e)) z (1, 0) at h'
  rw [d_read_vec F.U_C1, F.dL_read] at h'
  rw [h']
  change _ = fderiv ℝ (fun y => fderiv ℝ F.L y (1, 0)) z (0, e)
  rw [F.dL_read]
  exact F.hL.contDiffAt.isSymmSndFDerivAt (by simp) _ _

lemma dr (z : ℝ × V3) : fderiv ℝ F.r z (1, 0) = F.r z * F.rho z := by
  have h : HasFDerivAt F.r (F.r z • fderiv ℝ F.L z) z :=
    (hasDerivAt_exp _).comp_hasFDerivAt z (((F.hL1.differentiable one_ne_zero) z).hasFDerivAt)
  rw [h.fderiv]
  rfl

lemma dq (z : ℝ × V3) : fderiv ℝ F.q z (1, 0) = 2 * F.rho z * F.q z := by
  have h := ((F.r_C2.differentiable (by norm_num)) z).hasFDerivAt
  have he : F.q = F.r * F.r := funext fun _ => sq _
  rw [he, (h.mul h).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, F.dr]
  ring

lemma dpiq (z : ℝ × V3) :
    fderiv ℝ (fun y => F.piN y * F.q y) z (1, 0) =
      F.q z * (ds F.p z / 2 + F.rho z * F.p z) := by
  have hp : fderiv ℝ F.piN z (1, 0) = ds F.p z / 2 := by
    have he : F.piN = fun y => F.p y * (2 : ℝ)⁻¹ := by funext; simp [piN, div_eq_mul_inv]
    rw [he, d_read_mul F.hp1, div_eq_mul_inv]
    rfl
  have hd := ((F.piN_C1.differentiable one_ne_zero) z).hasFDerivAt.mul
    ((F.hq1.differentiable one_ne_zero) z).hasFDerivAt
  erw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, F.dq, hp, piN]
  ring

lemma conn_zero (z : ℝ × V3) (a : E) : F.conn z a 0 = 0 := by
  simp [conn, Γ, roundΓ, horizontal]

lemma conn_ell_general (z : ℝ × V3) (a : E) :
    F.conn z ell a = (F.W z ⬝ᵥ a.2.2, 0, F.rho z • a.2.2 + (a.2.1 / F.q z) • F.W z) := by
  simp [conn, Γ, roundΓ, horizontal, ell]

lemma conn_screen_general (z : ℝ × V3) (e : V3) (a : E) :
    F.conn z (horizontal e) a =
      (F.piN z * F.q z * (e ⬝ᵥ a.2.2) + a.1 * (F.W z ⬝ᵥ e),
      F.rho z * F.q z * (e ⬝ᵥ a.2.2) - a.2.1 * (F.W z ⬝ᵥ e),
      (e ⬝ᵥ a.2.2) • z.2 +
        (F.rho z • (a.1 • e) + F.piN z • (a.2.1 • e) +
        (F.U z ⬝ᵥ e) • a.2.2 + (F.U z ⬝ᵥ a.2.2) • e - (e ⬝ᵥ a.2.2) • F.U z)) := by
  simp [conn, Γ, roundΓ, horizontal]

/-- Curvature with the two differentiating arguments tangent to the null
surface. We take `[∇_a,∇_b]` on the ambient constant extensions of the
arguments in product coordinates. The induced connection preserves tangent
fields, as checked in `cov_tan`. -/
def curv (z : ℝ × V3) (a b c : E) : E :=
  F.cov z a (fun y => F.conn y b c) - F.cov z b (fun y => F.conn y a c)

lemma curv_swap (z : ℝ × V3) (a b c : E) :
    F.curv z a b c = -F.curv z b a c := by rw [curv, curv, neg_sub]

lemma curv_self (z : ℝ × V3) (a c : E) : F.curv z a a c = 0 := by rw [curv, sub_self]

lemma curv_1 (z : ℝ × V3) (a b c : E) :
    (F.curv z a b c).1 =
      fderiv ℝ (fun y => (F.conn y b c).1) z (foot a) + (F.conn z a (F.conn z b c)).1 -
      (fderiv ℝ (fun y => (F.conn y a c).1) z (foot b) + (F.conn z b (F.conn z a c)).1) := by
  simp only [curv, cov, Prod.fst_sub, Prod.fst_add, d_read_1 (F.conn_C1 _ _)]

lemma curv_2 (z : ℝ × V3) (a b c : E) :
    (F.curv z a b c).2.1 =
      fderiv ℝ (fun y => (F.conn y b c).2.1) z (foot a) + (F.conn z a (F.conn z b c)).2.1 -
      (fderiv ℝ (fun y => (F.conn y a c).2.1) z (foot b) + (F.conn z b (F.conn z a c)).2.1) := by
  simp only [curv, cov, Prod.snd_sub, Prod.fst_sub, Prod.snd_add, Prod.fst_add,
    d_read_2 (F.conn_C1 _ _)]

lemma curv_3 (z : ℝ × V3) (a b c : E) (e : V3) :
    (F.curv z a b c).2.2 ⬝ᵥ e =
      fderiv ℝ (fun y => (F.conn y b c).2.2 ⬝ᵥ e) z (foot a) +
        (F.conn z a (F.conn z b c)).2.2 ⬝ᵥ e -
      (fderiv ℝ (fun y => (F.conn y a c).2.2 ⬝ᵥ e) z (foot b) +
        (F.conn z b (F.conn z a c)).2.2 ⬝ᵥ e) := by
  simp only [curv, cov, Prod.snd_sub, Prod.snd_add, sub_dotProduct, add_dotProduct,
    d_read_3 (F.conn_C1 _ _)]

lemma conn_screen_ell (z : ℝ × V3) (e : V3) :
    F.conn z (horizontal e) ell = (F.W z ⬝ᵥ e, 0, F.rho z • e) := by
  rw [F.conn_symmetric, F.conn_ell]

lemma conn_screen_other (z : ℝ × V3) (e : V3) :
    F.conn z (horizontal e) other = (0, -(F.W z ⬝ᵥ e), F.piN z • e) := by
  rw [F.conn_symmetric, F.conn_other]

lemma foot_ell : foot ell = (1, 0) := rfl

lemma foot_horizontal (e : V3) : foot (horizontal e) = (0, e) := rfl

/-- Null bending of a single screen direction. -/
lemma curvature_focus (z : ℝ × V3) (e : V3) (he : e ⬝ᵥ e = 1) :
    (F.curv z (horizontal e) ell ell).2.2 ⬝ᵥ e = -(ds F.rho z + F.rho z ^ 2) := by
  rw [F.curv_3]
  simp only [F.conn_affine, F.conn_zero, F.conn_screen_ell, F.conn_ell_general,
    smul_dotProduct, smul_eq_mul, he, mul_one, zero_div, zero_smul, add_zero, Prod.snd_zero,
    zero_dotProduct, fderiv_const_apply, zero_apply, foot_ell]
  unfold ds
  ring

/-- Contribution with one normal index to the mixed Ricci component. -/
lemma curvature_mixed_normal (z : ℝ × V3) (e : V3) :
    (F.curv z (horizontal e) ell other).2.1 =
      fderiv ℝ F.W z (1, 0) ⬝ᵥ e + F.rho z * (F.W z ⬝ᵥ e) := by
  rw [F.curv_2]
  simp only [F.conn_ell_other, F.conn_screen_other, F.conn_screen_general,
    F.conn_ell_general, dotProduct_smul, smul_eq_mul, zero_mul, sub_zero, add_zero,
    fderiv_const_apply, zero_apply, foot_ell, dotProduct_comm e (F.W z)]
  rw [fderiv_fun_neg, neg_apply, d_read_vec F.hW1]
  field_simp [(F.q_pos z).ne']
  ring

lemma d_conn_screen_read (z : ℝ × V3) (a b : V3) (hb : b ⬝ᵥ b = 1) :
    fderiv ℝ (fun y => (F.conn y (horizontal b) (horizontal a)).2.2 ⬝ᵥ b) z (1, 0) =
      fderiv ℝ F.U z (1, 0) ⬝ᵥ a := by
  have he : (fun y => (F.conn y (horizontal b) (horizontal a)).2.2 ⬝ᵥ b) =
      (fun y => y.2 ⬝ᵥ b * (b ⬝ᵥ a) + F.U y ⬝ᵥ a) := by
    funext y
    simp only [F.conn_screen, add_dotProduct, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, hb, dotProduct_comm a b]
    ring
  have hf : ContDiff ℝ 1 (fun y : ℝ × V3 => y.2 ⬝ᵥ b) := contDiff_dot contDiff_snd contDiff_const
  rw [he, fderiv_fun_add (((hf.mul contDiff_const).differentiable one_ne_zero) _)
    (((F.hUread a).differentiable one_ne_zero) _), add_apply, d_read_mul hf,
    d_dot, zero_dotProduct, zero_mul, zero_add, d_read_vec F.U_C1]

lemma curvature_mixed_screen (z : ℝ × V3) (a b : V3) (ha : a ⬝ᵥ z.2 = 0)
    (hb : b ⬝ᵥ b = 1) (hbx : z.2 ⬝ᵥ b = 0) :
    (F.curv z (horizontal b) ell (horizontal a)).2.2 ⬝ᵥ b =
      fderiv ℝ F.rho z (0, b) * (a ⬝ᵥ b) - fderiv ℝ F.rho z (0, a) +
      F.rho z * (F.W z ⬝ᵥ a - (a ⬝ᵥ b) * (F.W z ⬝ᵥ b)) := by
  rw [F.curv_3, foot_ell, F.d_conn_screen_read z a b hb, F.dU_ell z ha]
  simp only [F.conn_ell, F.conn_screen, F.conn_screen_general, F.conn_ell_general,
    smul_dotProduct, smul_eq_mul, foot_horizontal, d_read_mul F.rho_C1]
  simp [sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_smul, hbx, hb,
    dotProduct_comm b a]
  field_simp [(F.q_pos z).ne']
  ring

/-- The mixed contribution to the screen trace of Ricci. -/
lemma curvature_cross (z : ℝ × V3) (a : V3) (ha : a ⬝ᵥ a = 1)
    (hU : F.W z ⬝ᵥ z.2 = 0) :
    (F.curv z ell (horizontal a) (horizontal a)).1 =
      F.q z * (ds F.p z / 2 + F.rho z * F.piN z) - fderiv ℝ F.W z (0, a) ⬝ᵥ a -
        (F.W z ⬝ᵥ a) ^ 2 + 2 * (F.U z ⬝ᵥ a) * (F.W z ⬝ᵥ a) - F.W z ⬝ᵥ F.U z := by
  rw [F.curv_1]
  simp only [F.conn_screen, F.conn_ell, F.conn_ell_general, F.conn_screen_general, ha,
    mul_one, one_smul, foot_ell, foot_horizontal]
  rw [F.dpiq, d_read_vec F.hW1]
  simp [dotProduct_add, dotProduct_sub, dotProduct_smul, hU, ha, piN]
  ring

lemma d_screen_normal (z : ℝ × V3) (a b : V3) (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    fderiv ℝ (fun y => (F.conn y (horizontal a) (horizontal a)).2.2 ⬝ᵥ b) z (0, b) =
      1 - fderiv ℝ F.U z (0, b) ⬝ᵥ b := by
  have he : (fun y => (F.conn y (horizontal a) (horizontal a)).2.2 ⬝ᵥ b) =
      (fun y => y.2 ⬝ᵥ b - F.U y ⬝ᵥ b) := by
    funext y
    simp [F.conn_screen, add_dotProduct, smul_dotProduct, ha, hab, sub_eq_add_neg]
  have hf : ContDiff ℝ 1 (fun y : ℝ × V3 => y.2 ⬝ᵥ b) := contDiff_dot contDiff_snd contDiff_const
  rw [he, fderiv_fun_sub ((hf.differentiable one_ne_zero) _)
    (((F.hUread b).differentiable one_ne_zero) _), sub_apply, d_dot, hb, d_read_vec F.U_C1]

lemma d_screen_tangent (z : ℝ × V3) (a b : V3) (hb : b ⬝ᵥ b = 1)
    (hab : a ⬝ᵥ b = 0) :
    fderiv ℝ (fun y => (F.conn y (horizontal b) (horizontal a)).2.2 ⬝ᵥ b) z (0, a) =
      fderiv ℝ F.U z (0, a) ⬝ᵥ a := by
  have he : (fun y => (F.conn y (horizontal b) (horizontal a)).2.2 ⬝ᵥ b) =
      (fun y => F.U y ⬝ᵥ a) := by
    funext y
    simp [F.conn_screen, add_dotProduct, smul_dotProduct, hb, hab, dotProduct_comm b a]
  rw [he, d_read_vec F.U_C1]

/-- The purely angular component, including the intrinsic curvature of the
round background (the leading one) and both second forms. -/
lemma curvature_screen (z : ℝ × V3) (a b : V3) (ha : a ⬝ᵥ a = 1)
    (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) (hbx : z.2 ⬝ᵥ b = 0)
    (hU : F.U z ⬝ᵥ z.2 = 0)
    (hu : F.U z ⬝ᵥ F.U z = (F.U z ⬝ᵥ a) ^ 2 + (F.U z ⬝ᵥ b) ^ 2) :
    (F.curv z (horizontal b) (horizontal a) (horizontal a)).2.2 ⬝ᵥ b =
      1 - fderiv ℝ F.U z (0, a) ⬝ᵥ a - fderiv ℝ F.U z (0, b) ⬝ᵥ b +
        2 * F.piN z * F.rho z * F.q z := by
  have hba : b ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans hab
  rw [F.curv_3, foot_horizontal, foot_horizontal, F.d_screen_normal z a b ha hb hab,
    F.d_screen_tangent z a b hb hab]
  simp only [F.conn_screen, F.conn_screen_general]
  simp [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, ha, hb, hab, hba, hbx, hU, hu,
    dotProduct_comm b z.2, dotProduct_comm b (F.U z)]
  ring

end Fields

end Collar

end

end NullPenrose.Characteristic
