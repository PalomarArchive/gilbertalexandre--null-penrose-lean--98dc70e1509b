module

public import NullPenrose.Characteristic.NullCollar

/-!
# Metric derivatives and the null Levi-Civita connection

The Koszul formula is checked against the ambient differential of the actual
collar metric. The product connection projects the ordinary angular derivative
orthogonally onto the unit sphere.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus

namespace Collar

/-- Tangent line used to compute the ambient differential. The angular
projection gives the associated product connection on the cylinder. -/
def line (z : ℝ × V3) (a : E) (t : ℝ) : E :=
  (z.1 + t * a.1, t * a.2.1, z.2 + t • a.2.2)

lemma line_zero (z : ℝ × V3) (a : E) : line z a 0 = atH z := by simp [line, atH]

lemma line_deriv (z : ℝ × V3) (a : E) : HasDerivAt (line z a) a 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  unfold line
  simpa only [one_mul, one_smul, Prod.mk.eta] using
    (((h.mul_const a.1).const_add z.1).prodMk
      ((h.mul_const a.2.1).prodMk ((h.smul_const a.2.2).const_add z.2)))

lemma foot_line (z : ℝ × V3) (a : E) :
    HasDerivAt (fun t => foot (line z a t)) (foot a) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa only [line, foot, one_mul, one_smul] using
    (((h.mul_const a.1).const_add z.1).prodMk ((h.smul_const a.2.2).const_add z.2))

lemma along_foot {G : ℝ × V3 → ℝ} (hG : ContDiff ℝ 1 G) (z : ℝ × V3) (a : E) :
    HasDerivAt (fun t => G (foot (line z a t))) (fderiv ℝ G z (foot a)) 0 :=
  ((hG.differentiable one_ne_zero) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 (foot_line z a)
    (by simp [line_zero, foot, atH])

namespace Fields

variable (F : Fields)

lemma dL_tangent (z : ℝ × V3) (a : E) (ha : Tan z.2 a) :
    fderiv ℝ F.L z (foot a) = a.1 * F.rho z + F.U z ⬝ᵥ a.2.2 := by
  have he : foot a = a.1 • ((1, 0) : ℝ × V3) + (0, a.2.2) := by simp [foot]
  rw [he, map_add, map_smul, smul_eq_mul, U, tproj_dot_tan ha, gx_dot]
  rfl

lemma scale_deriv (z : ℝ × V3) (a : E) (ha : Tan z.2 a) :
    HasDerivAt (fun t => F.scale (line z a t))
      (F.r z * (a.1 * F.rho z + F.U z ⬝ᵥ a.2.2 + a.2.1 * F.piN z)) 0 := by
  have hL := along_foot (F.hL.of_le (by norm_num)) z a
  have hp := along_foot F.piN_C1 z a
  have h := (hL.add (((hasDerivAt_id' (0 : ℝ)).mul_const a.2.1).mul hp)).exp
  simp only [Pi.add_apply, Pi.mul_apply, line_zero, zero_mul, one_mul, add_zero,
    F.dL_tangent z a ha] at h
  exact h

/-- Differential of an angular coefficient against a fixed ambient tangent. -/
lemma read_shift_C1 (c : V3) : ContDiff ℝ 1 (fun z => F.W z ⬝ᵥ c) :=
  contDiff_dot (F.hW.of_le (by norm_num)) contDiff_const

/-- Directional derivative of the metric restricted to the hypersurface. -/
def dg (z : ℝ × V3) (a b c : E) : ℝ :=
  2 * F.q z * (a.1 * F.rho z + F.U z ⬝ᵥ a.2.2 + a.2.1 * F.piN z) * (b.2.2 ⬝ᵥ c.2.2) +
  2 * a.2.1 * (b.1 * (F.W z ⬝ᵥ c.2.2) + c.1 * (F.W z ⬝ᵥ b.2.2))

lemma metric_line (z : ℝ × V3) (a b c : E) (ha : Tan z.2 a) :
    HasDerivAt (fun t => F.metric (line z a t) b c) (F.dg z a b c) 0 := by
  have hS := F.scale_deriv z a ha
  have hS2 := hS.pow 2
  have hY := (hasDerivAt_id' (0 : ℝ)).mul_const a.2.1
  have hQ : ContDiff ℝ 1 (fun z => F.W z ⬝ᵥ F.W z) :=
    contDiff_dot (F.hW.of_le (by norm_num)) (F.hW.of_le (by norm_num))
  have hW := (along_foot (F.read_shift_C1 c.2.2) z a).const_mul b.1
  have hV := (along_foot (F.read_shift_C1 b.2.2) z a).const_mul c.1
  have h₁ := (hS2.mul_const (b.2.2 ⬝ᵥ c.2.2)).const_add (-(b.1 * c.2.1 + b.2.1 * c.1))
  have h₂ := (hY.const_mul 2).mul (hW.add hV)
  have hn : ((fun t => F.scale (line z a t)) ^ 2) 0 ≠ 0 := pow_ne_zero 2 (F.scale_pos _).ne'
  have h₃ := ((((hY.pow 2).const_mul 4).div hS2 hn).mul_const b.1).mul_const c.1
  have h := (h₁.add h₂).add (h₃.mul (along_foot hQ z a))
  convert h using 1
  · funext t
    rw [F.metric_expanded]
    rfl
  simp only [dg, q, line_zero, F.scale_atH, show foot (atH z) = z from rfl,
    Pi.pow_apply, Pi.add_apply, Pi.div_apply]
  ring

theorem metric_deriv (z : ℝ × V3) (a b c : E) (ha : Tan z.2 a) :
    fderiv ℝ (fun y => F.metric y b c) (atH z) a = F.dg z a b c :=
  ((((F.metric_C2 b c).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv z a) (line_zero z a).symm).unique (F.metric_line z a b c ha)

/-- The difference from the flat-times-round product connection, evaluated at
the null hypersurface. Its two normal components are kept separate from its
screen projection. -/
def Γ (z : ℝ × V3) (a b : E) : E := (
  F.piN z * F.q z * (a.2.2 ⬝ᵥ b.2.2) +
    a.1 * (F.W z ⬝ᵥ b.2.2) + b.1 * (F.W z ⬝ᵥ a.2.2),
  F.rho z * F.q z * (a.2.2 ⬝ᵥ b.2.2) -
    a.2.1 * (F.W z ⬝ᵥ b.2.2) - b.2.1 * (F.W z ⬝ᵥ a.2.2),
  F.rho z • (a.1 • b.2.2 + b.1 • a.2.2) +
    F.piN z • (a.2.1 • b.2.2 + b.2.1 • a.2.2) +
    ((a.1 * b.2.1 + b.1 * a.2.1) / F.q z) • F.W z +
    (F.U z ⬝ᵥ a.2.2) • b.2.2 + (F.U z ⬝ᵥ b.2.2) • a.2.2 -
    (a.2.2 ⬝ᵥ b.2.2) • F.U z)

lemma Γ_tan (z : ℝ × V3) (hx : z.2 ⬝ᵥ z.2 = 1) {a b : E}
    (ha : Tan z.2 a) (hb : Tan z.2 b) : Tan z.2 (F.Γ z a b) := by
  simp only [Tan] at ha hb
  simp [Tan, Γ, sub_dotProduct, add_dotProduct, smul_dotProduct, ha, hb, F.tangent z hx, F.U_tan z hx]

lemma Γ_symmetric (z : ℝ × V3) (a b : E) : F.Γ z a b = F.Γ z b a := by
  simp only [Γ, dotProduct_comm b.2.2 a.2.2]
  ext i <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Koszul's identity for the product connection, checked in every tangent
direction. Normal parts of the ambient derivative are orthogonal to the
tangent space, so the metric differential here is the intrinsic one. -/
theorem koszul (z : ℝ × V3) {a b c : E} (ha : Tan z.2 a) (hb : Tan z.2 b)
    (hc : Tan z.2 c) :
    2 * F.metric (atH z) (F.Γ z a b) c =
      fderiv ℝ (fun y => F.metric y b c) (atH z) a +
      fderiv ℝ (fun y => F.metric y a c) (atH z) b -
      fderiv ℝ (fun y => F.metric y a b) (atH z) c := by
  rw [F.metric_deriv z _ _ _ ha, F.metric_deriv z _ _ _ hb, F.metric_deriv z _ _ _ hc,
    F.metric_atH]
  simp only [Γ, dg, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
  field_simp [(F.q_pos z).ne']
  ring

lemma Γ_unique (z : ℝ × V3) (hx : z.2 ⬝ᵥ z.2 = 1) {a b w : E}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hw : Tan z.2 w)
    (he : ∀ c, Tan z.2 c → 2 * F.metric (atH z) w c =
      fderiv ℝ (fun y => F.metric y b c) (atH z) a +
      fderiv ℝ (fun y => F.metric y a c) (atH z) b -
      fderiv ℝ (fun y => F.metric y a b) (atH z) c) : w = F.Γ z a b := by
  apply sub_eq_zero.mp
  apply F.nondegenerate (atH z) hx
  · have hg := F.Γ_tan z hx ha hb
    change (w.2.2 - (F.Γ z a b).2.2) ⬝ᵥ z.2 = 0
    rw [sub_dotProduct, show w.2.2 ⬝ᵥ z.2 = 0 from hw,
      show (F.Γ z a b).2.2 ⬝ᵥ z.2 = 0 from hg, sub_self]
  · intro c hc
    have h := (he c hc).trans (F.koszul z ha hb hc).symm
    rw [sub_eq_add_neg, ← neg_one_smul ℝ, F.metric_add, F.metric_smul]
    linarith

lemma Γ_metric (z : ℝ × V3) {a b c : E} (ha : Tan z.2 a) (hb : Tan z.2 b)
    (hc : Tan z.2 c) :
    fderiv ℝ (fun y => F.metric y b c) (atH z) a =
      F.metric (atH z) (F.Γ z a b) c + F.metric (atH z) b (F.Γ z a c) := by
  have h := F.koszul z ha hb hc
  have h' := F.koszul z ha hc hb
  rw [F.metric_symm (atH z) b]
  rw [show (fun y => F.metric y c b) = (fun y => F.metric y b c)
    from funext (fun y => F.metric_symm y c b)] at h'
  linarith

lemma geodesic (z : ℝ × V3) : F.Γ z ell ell = 0 := by simp [Γ, ell]

lemma transverse_geodesic (z : ℝ × V3) : F.Γ z other other = 0 := by simp [Γ, other]

lemma Γ_ell_other (z : ℝ × V3) :
    F.Γ z ell other = (0, 0, (1 / F.q z) • F.W z) := by simp [Γ, ell, other]

lemma Γ_ell (z : ℝ × V3) (e : V3) :
    F.Γ z ell (horizontal e) = (F.W z ⬝ᵥ e, 0, F.rho z • e) := by simp [Γ, ell, horizontal]

lemma Γ_other (z : ℝ × V3) (e : V3) :
    F.Γ z other (horizontal e) = (0, -(F.W z ⬝ᵥ e), F.piN z • e) := by
  simp [Γ, other, horizontal]

lemma Γ_screen (z : ℝ × V3) (e f : V3) :
    F.Γ z (horizontal e) (horizontal f) =
      (F.piN z * F.q z * (e ⬝ᵥ f), F.rho z * F.q z * (e ⬝ᵥ f),
      (F.U z ⬝ᵥ e) • f + (F.U z ⬝ᵥ f) • e - (e ⬝ᵥ f) • F.U z) := by
  simp [Γ, horizontal]

end Fields

end Collar

end

end NullPenrose.Characteristic
