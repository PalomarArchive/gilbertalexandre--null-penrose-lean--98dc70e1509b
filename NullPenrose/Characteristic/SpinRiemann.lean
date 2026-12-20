module

public import NullPenrose.Characteristic.SpinCurvature

/-!
# Riemann components with a radial differentiation direction

The curvature is the commutator of the induced connection on the
null hypersurface. The screen vectors supplied to the formulas are
actual vectors in the tetrad space. The differentiation directions are
coordinate vectors in the source tangent space.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

lemma tan_horizontal {x a : V3} (h : a ⬝ᵥ x = 0) : Tan x (horizontal a) := h

namespace Data

variable (D : Data)

lemma spin_l (z : Base) (v : Spin) :
    D.spin z ell v = (D.w z ⬝ᵥ v.2.2, 0, v.2.1 • D.w z) := by
  simp [spin, ell, h, F, G, eta]

lemma spin_screen (z : Base) (a : V3) (v : Spin) :
    D.spin z (horizontal a) v =
      ((D.twist z ⬝ᵥ a) * v.1 + D.transShape z (D.frameE z a) ⬝ᵥ v.2.2,
       -((D.twist z ⬝ᵥ a) * v.2.1) + D.V z a ⬝ᵥ v.2.2,
       v.1 • D.V z a + v.2.1 • D.transShape z (D.frameE z a) +
         D.eta z a • crossProduct z.2 v.2.2) := by
  simp [spin, horizontal, h, F, G]

lemma spin_screen_l (z : Base) (a : V3) :
    D.spin z (horizontal a) ell = (D.twist z ⬝ᵥ a, 0, D.V z a) := by
  rw [D.spin_screen]
  simp [ell]

lemma spin_screen_n (z : Base) (a : V3) :
    D.spin z (horizontal a) other =
      (0, -(D.twist z ⬝ᵥ a), D.transShape z (D.frameE z a)) := by
  rw [D.spin_screen]
  simp [other]

lemma spin_screen_t (z : Base) (a v : V3) :
    D.spin z (horizontal a) (horizontal v) =
      (D.transShape z (D.frameE z a) ⬝ᵥ v, D.V z a ⬝ᵥ v,
        D.eta z a • crossProduct z.2 v) := by
  rw [D.spin_screen]
  simp [horizontal]

lemma read_screen {z : Base} (hx : z.2 ∈ S2) {a b : Event} {v : Spin}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hv : Tan z.2 v)
    (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0) {d : V3} (hd : d ⬝ᵥ z.2 = 0) :
    (D.curvature z a b v).2.2 ⬝ᵥ d =
      (v.2.2 ⬝ᵥ b.2.2 * (a.2.2 ⬝ᵥ d) - v.2.2 ⬝ᵥ a.2.2 * (b.2.2 ⬝ᵥ d)) +
      (fderiv ℝ (fun y => (D.spin y b v).2.2 ⬝ᵥ d) z (foot a) -
       fderiv ℝ (fun y => (D.spin y a v).2.2 ⬝ᵥ d) z (foot b)) +
      ((D.spin z a (D.spin z b v)).2.2 ⬝ᵥ d - (D.spin z b (D.spin z a v)).2.2 ⬝ᵥ d) := by
  rw [D.commutator hx ha hb hv ha₀ hb₀]
  simp only [horizontal, proj, Prod.snd_add, Prod.snd_sub, add_dotProduct, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, tproj_dot_tan hd, spinJet,
    Collar.d_read_3 (D.spin_C1 b v), Collar.d_read_3 (D.spin_C1 a v)]

lemma read_l {z : Base} (hx : z.2 ∈ S2) {a b : Event} {v : Spin}
    (ha : Tan z.2 a) (hb : Tan z.2 b) (hv : Tan z.2 v)
    (ha₀ : a.2.1 = 0) (hb₀ : b.2.1 = 0) :
    (D.curvature z a b v).1 =
      (fderiv ℝ (fun y => (D.spin y b v).1) z (foot a) -
       fderiv ℝ (fun y => (D.spin y a v).1) z (foot b)) +
      ((D.spin z a (D.spin z b v)).1 - (D.spin z b (D.spin z a v)).1) := by
  rw [D.commutator hx ha hb hv ha₀ hb₀]
  simp only [horizontal, proj, Prod.fst_add, Prod.fst_sub, zero_add, spinJet,
    Collar.d_read_1 (D.spin_C1 b v), Collar.d_read_1 (D.spin_C1 a v)]

lemma read_apply {M : Base → Endo} (hM : ContDiff ℝ 1 M) (z u : Base) (a d : V3) :
    fderiv ℝ (fun y => M y a ⬝ᵥ d) z u = fderiv ℝ M z u a ⬝ᵥ d := by
  rw [Collar.d_read_vec (hM.clm_apply contDiff_const)]
  exact congrArg (· ⬝ᵥ d) (Collar.read_deriv (ContinuousLinearMap.apply ℝ V3 a) hM z u)

lemma R_lal {z : Base} (hx : z.2 ∈ S2) {a d : V3} (ha : a ⬝ᵥ z.2 = 0)
    (hd : d ⬝ᵥ z.2 = 0) :
    (D.curvature z ell (horizontal a) ell).2.2 ⬝ᵥ d = radial D.V z a ⬝ᵥ d := by
  rw [D.read_screen hx (Collar.tan_ell _) (tan_horizontal ha) (Collar.tan_ell _) rfl rfl hd]
  simp only [D.spin_screen_l, D.spin_l, D.spin_screen]
  simp [ell, horizontal, foot, read_apply D.V_C1, radial]

lemma R_lal_time {z : Base} (hx : z.2 ∈ S2) {a : V3} (ha : a ⬝ᵥ z.2 = 0) :
    (D.curvature z ell (horizontal a) ell).1 =
    radial D.twist z ⬝ᵥ a + D.w z ⬝ᵥ D.V z a := by
  rw [D.read_l hx (Collar.tan_ell _) (tan_horizontal ha) (Collar.tan_ell _) rfl rfl]
  simp only [D.spin_screen_l, D.spin_l, D.spin_screen]
  have ht : ContDiff ℝ 1 D.twist := D.twist_C2.of_le (by norm_num)
  simp [ell, foot, Collar.d_read_vec ht, radial]

lemma turn_rate (z : Base) (a v d : V3) :
    fderiv ℝ (fun y => (D.eta y a • crossProduct y.2 v) ⬝ᵥ d) z (1,0) =
      (crossProduct z.2 (radial D.H z) ⬝ᵥ a) * (crossProduct z.2 v ⬝ᵥ d) := by
  rcases z with ⟨s,x⟩
  have h : ContDiff ℝ 1 (fun y => (D.eta y a • crossProduct y.2 v) ⬝ᵥ d) :=
    contDiff_dot ((D.eta_C1 a).smul (cross_smooth contDiff_snd contDiff_const)) contDiff_const
  have hh := radial_deriv (D.H_C1.differentiable one_ne_zero (s,x))
  have hj := (crossBL x).hasFDerivAt.comp_hasDerivAt s hh
  have hη := hasDerivAt_dot hj (hasDerivAt_const s a)
  have hq := hasDerivAt_dot (hη.smul_const (crossProduct x v)) (hasDerivAt_const s d)
  exact (radial_deriv (h.differentiable one_ne_zero (s,x))).unique
    (hq.congr_deriv (by simp [crossBL_apply, smul_dotProduct]))

lemma R_alt {z : Base} (hx : z.2 ∈ S2) {a v d : V3} (ha : a ⬝ᵥ z.2 = 0)
    (hv : v ⬝ᵥ z.2 = 0) (hd : d ⬝ᵥ z.2 = 0) :
    (D.curvature z (horizontal a) ell (horizontal v)).2.2 ⬝ᵥ d =
      -(crossProduct z.2 (radial D.H z) ⬝ᵥ a) * (crossProduct z.2 v ⬝ᵥ d) +
      (D.w z ⬝ᵥ v) * (D.V z a ⬝ᵥ d) - (D.V z a ⬝ᵥ v) * (D.w z ⬝ᵥ d) := by
  rw [D.read_screen hx (tan_horizontal ha) (Collar.tan_ell _) (tan_horizontal hv) rfl rfl hd]
  simp only [D.spin_screen_t, D.spin_l, D.spin_screen]
  simp only [ell, horizontal, foot]
  rw [D.turn_rate]
  simp [smul_dotProduct]
  ring

def second (z : Base) := (D.transShape z).comp (D.frameE z)

lemma second_C2 : ContDiff ℝ 2 D.second := D.transShape_C2.clm_comp D.frameE_C2

lemma R_lan {z : Base} (hx : z.2 ∈ S2) {a d : V3} (ha : a ⬝ᵥ z.2 = 0)
    (hd : d ⬝ᵥ z.2 = 0) :
    (D.curvature z ell (horizontal a) other).2.2 ⬝ᵥ d =
      radial D.second z a ⬝ᵥ d - fderiv ℝ D.w z (0,a) ⬝ᵥ d -
      (D.W z ⬝ᵥ a) * (D.w z ⬝ᵥ d) -
      D.eta z a * (crossProduct z.2 (D.w z) ⬝ᵥ d) := by
  rw [D.read_screen hx (Collar.tan_ell _) (tan_horizontal ha) (Collar.tan_other _) rfl rfl hd]
  simp only [D.spin_screen_n, D.spin_l, D.spin_screen]
  have hp : ContDiff ℝ 1 D.second := D.second_C2.of_le (by norm_num)
  have hw : ContDiff ℝ 1 D.w := D.w_C2.of_le (by norm_num)
  have he (y : Base) : D.transShape y (D.frameE y a) = D.second y a := rfl
  simp [other, ell, horizontal, foot, he, read_apply hp, Collar.d_read_vec hw, radial,
    smul_dotProduct, twist, tproj_dot_tan ha]
  ring

end Data

end Horizon

end

end NullPenrose.ShearedFit
