module

public import NullPenrose.Characteristic.SkyFields
public import NullPenrose.SphereMaximum

/-!
# A global Lorentzian collar for round null levels

Use ambient sphere coordinates, so the metric is defined simultaneously on
all angular charts. Its restriction to `{y = 0, |x| = 1}` gives the null
cylinder. The angular shift and its first transverse derivative encode the
connection. All coefficients are genuine C² functions of the four local
coordinates.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus

namespace Collar

/-- Product coordinates `(s,y,x)`, with the unit vector `x` labeling the
angular direction. The hypersurface is `y = 0`. -/
abbrev E := ℝ × ℝ × V3

def foot (a : E) : ℝ × V3 := (a.1, a.2.2)
def atH (z : ℝ × V3) : E := (z.1, 0, z.2)
def ell : E := (1, 0, 0)
def other : E := (0, 1, 0)
def horizontal (e : V3) : E := (0, 0, e)

/-- Angular components are vectors in the round tangent plane. -/
def Tan (x : V3) (a : E) : Prop := a.2.2 ⬝ᵥ x = 0

def proj (x : V3) (a : E) : E := (a.1, a.2.1, tproj x a.2.2)

lemma tan_ell (x : V3) : Tan x ell := by simp [Tan, ell]
lemma tan_other (x : V3) : Tan x other := by simp [Tan, other]

lemma proj_tan {x : V3} (hx : x ⬝ᵥ x = 1) (a : E) : Tan x (proj x a) :=
  tproj_tangent hx _

lemma proj_eq {x : V3} {a : E} (ha : Tan x a) : proj x a = a := by
  simp only [Tan] at ha
  simp [proj, tproj, ha]

/-- The free metric coefficients are the log radius, shift one-form and
transverse logarithmic derivative of the area density. No null constraints
or curvature formulas are fields of this record. -/
structure Fields where
  L : ℝ × V3 → ℝ
  W : ℝ × V3 → V3
  p : ℝ × V3 → ℝ
  hL : ContDiff ℝ 2 L
  hW : ContDiff ℝ 2 W
  hp : ContDiff ℝ 2 p
  tangent : ∀ z, z.2 ⬝ᵥ z.2 = 1 → W z ⬝ᵥ z.2 = 0

namespace Fields

variable (F : Fields)

def r (z : ℝ × V3) : ℝ := exp (F.L z)
def q (z : ℝ × V3) : ℝ := F.r z ^ 2
def rho (z : ℝ × V3) : ℝ := ds F.L z
def U (z : ℝ × V3) : V3 := tproj z.2 (gx F.L z)
def piN (z : ℝ × V3) : ℝ := F.p z / 2

lemma r_pos (z : ℝ × V3) : 0 < F.r z := exp_pos _
lemma q_pos (z : ℝ × V3) : 0 < F.q z := pow_pos (F.r_pos z) _
lemma r_C2 : ContDiff ℝ 2 F.r := contDiff_exp.comp F.hL
lemma q_C2 : ContDiff ℝ 2 F.q := F.r_C2.pow 2
lemma rho_C1 : ContDiff ℝ 1 F.rho :=
  (F.hL.fderiv_right (by norm_num)).clm_apply contDiff_const
lemma U_C1 : ContDiff ℝ 1 F.U := contDiff_tproj contDiff_snd (contDiff_gx F.hL)
lemma piN_C1 : ContDiff ℝ 1 F.piN := (F.hp.of_le (by norm_num)).div_const _

lemma U_tan (z : ℝ × V3) (hx : z.2 ⬝ᵥ z.2 = 1) : F.U z ⬝ᵥ z.2 = 0 :=
  tproj_tangent hx _

lemma U_slice (s : ℝ) :
    tgrad (fun x => F.L (s, x)) = fun x => F.U (s, x) := by
  funext x
  rw [tgrad, grad_slice (F.hL.differentiable (by norm_num))]
  rfl

/-- The conformal radius off the null surface. -/
def scale (y : E) : ℝ := exp (F.L (foot y) + y.2.1 * F.piN (foot y))

/-- Angular shift of the coordinate vector `∂ₛ`. -/
def shift (y : E) : V3 :=
  (2 * y.2.1 / F.scale y ^ 2) • F.W (foot y)

/-- The linear isomorphism to the product null frame at each event. -/
def frame (y a : E) : E :=
  (a.1, a.2.1, F.scale y • (a.2.2 + a.1 • F.shift y))

def unframe (y a : E) : E :=
  (a.1, a.2.1, (F.scale y)⁻¹ • a.2.2 - a.1 • F.shift y)

lemma scale_pos (y : E) : 0 < F.scale y := exp_pos _

lemma frame_left (y : E) : Function.LeftInverse (F.unframe y) (F.frame y) := by
  intro a
  simp [unframe, frame, smul_smul, (F.scale_pos y).ne']

lemma frame_right (y : E) : Function.RightInverse (F.unframe y) (F.frame y) := by
  intro a
  simp [frame, unframe, smul_smul, (F.scale_pos y).ne']

lemma frame_add (y a b : E) : F.frame y (a + b) = F.frame y a + F.frame y b := by
  simp only [frame, Prod.fst_add, Prod.snd_add, add_smul, smul_add, Prod.mk_add_mk]
  congr 2
  abel

lemma frame_smul (y a : E) (c : ℝ) : F.frame y (c • a) = c • F.frame y a := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change F.scale y • (c • a.2.2 + (c * a.1) • F.shift y) =
    c • F.scale y • (a.2.2 + a.1 • F.shift y)
  rw [← smul_smul, ← smul_add, smul_comm]

lemma shift_tan (y : E) (hy : y.2.2 ⬝ᵥ y.2.2 = 1) : F.shift y ⬝ᵥ y.2.2 = 0 := by
  erw [shift, smul_dotProduct, F.tangent (foot y) hy, smul_zero]

lemma frame_tan (y a : E) (hy : y.2.2 ⬝ᵥ y.2.2 = 1) : Tan y.2.2 (F.frame y a) ↔ Tan y.2.2 a := by
  simp [Tan, frame, smul_dotProduct, add_dotProduct, F.shift_tan y hy, (F.scale_pos y).ne']

/-- The Lorentzian product form on the two null coordinates and the screen. -/
def flat (a b : E) : ℝ :=
  -(a.1 * b.2.1 + a.2.1 * b.1) + a.2.2 ⬝ᵥ b.2.2

/-- Global metric in the Gaussian null collar. -/
def metric (y a b : E) : ℝ := flat (F.frame y a) (F.frame y b)

lemma metric_symm (y a b : E) : F.metric y a b = F.metric y b a := by
  rw [metric, metric, flat, flat, dotProduct_comm]
  ring

lemma metric_add (y a b c : E) :
    F.metric y (a + b) c = F.metric y a c + F.metric y b c := by
  simp only [metric, F.frame_add, flat, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

lemma metric_smul (y a b : E) (c : ℝ) :
    F.metric y (c • a) b = c * F.metric y a b := by
  simp only [metric, F.frame_smul, flat, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

/-- A global null frame identifies every tangent space with signature
`(-,+,+,+)` by taking the sum and difference of the two null coordinates. -/
theorem lorentz (y a : E) :
    F.metric y a a = -((F.frame y a).1 + (F.frame y a).2.1) ^ 2 / 2 +
      ((F.frame y a).1 - (F.frame y a).2.1) ^ 2 / 2 +
      (F.frame y a).2.2 ⬝ᵥ (F.frame y a).2.2 := by
  rw [metric, flat]
  ring

lemma metric_expanded (y a b : E) :
    F.metric y a b =
      -(a.1 * b.2.1 + a.2.1 * b.1) + F.scale y ^ 2 * (a.2.2 ⬝ᵥ b.2.2) +
      2 * y.2.1 * (a.1 * (F.W (foot y) ⬝ᵥ b.2.2) + b.1 * (F.W (foot y) ⬝ᵥ a.2.2)) +
      4 * y.2.1 ^ 2 / F.scale y ^ 2 * a.1 * b.1 * (F.W (foot y) ⬝ᵥ F.W (foot y)) := by
  simp only [metric, frame, flat, shift, smul_dotProduct, dotProduct_smul,
    add_dotProduct, dotProduct_add, smul_eq_mul, dotProduct_comm a.2.2 (F.W (foot y))]
  field_simp [(F.scale_pos y).ne']
  ring

lemma scale_C2 : ContDiff ℝ 2 F.scale := by
  have hc : ContDiff ℝ 2 foot := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hp : ContDiff ℝ 2 F.piN := F.hp.div_const _
  exact contDiff_exp.comp ((F.hL.comp hc).add
    ((contDiff_fst.comp contDiff_snd).mul (hp.comp hc)))

lemma shift_C2 : ContDiff ℝ 2 F.shift := by
  have hc : ContDiff ℝ 2 foot := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  exact ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).div (F.scale_C2.pow 2)
    (fun y => pow_ne_zero 2 (F.scale_pos y).ne')).smul (F.hW.comp hc)

lemma metric_C2 (a b : E) : ContDiff ℝ 2 fun y => F.metric y a b := by
  have hc (c : E) : ContDiff ℝ 2 fun y => (F.frame y c).2.2 :=
    F.scale_C2.smul (contDiff_const.add ((contDiff_const (c := c.1)).smul F.shift_C2))
  exact (contDiff_const (c := -(a.1 * b.2.1 + a.2.1 * b.1))).add (contDiff_dot (hc a) (hc b))

lemma scale_atH (z : ℝ × V3) : F.scale (atH z) = F.r z := by
  simp [atH, foot, scale, r]

lemma metric_atH (z : ℝ × V3) (a b : E) :
    F.metric (atH z) a b = -(a.1 * b.2.1 + a.2.1 * b.1) + F.q z * (a.2.2 ⬝ᵥ b.2.2) := by
  rw [F.metric_expanded, F.scale_atH]
  simp [atH, q]

lemma null_pair (z : ℝ × V3) :
    F.metric (atH z) ell ell = 0 ∧ F.metric (atH z) other other = 0 ∧
      F.metric (atH z) ell other = -1 ∧
      ∀ e, F.metric (atH z) ell (horizontal e) = 0 ∧
        F.metric (atH z) other (horizontal e) = 0 := by
  simp [F.metric_atH, ell, other, horizontal]

lemma screen_metric (z : ℝ × V3) (e f : V3) :
    F.metric (atH z) (horizontal e) (horizontal f) = F.q z * (e ⬝ᵥ f) := by
  simp [F.metric_atH, horizontal]

lemma nondegenerate (y : E) (hy : y.2.2 ⬝ᵥ y.2.2 = 1) (a : E) (ha : Tan y.2.2 a)
    (hz : ∀ b, Tan y.2.2 b → F.metric y a b = 0) : a = 0 := by
  let w := F.frame y a
  let v : E := (-w.2.1, -w.1, w.2.2)
  have hv : Tan y.2.2 v := (F.frame_tan y a hy).mpr ha
  have hb : Tan y.2.2 (F.unframe y v) := by
    rw [← F.frame_tan y _ hy, F.frame_right y]
    exact hv
  have he := hz _ hb
  rw [metric, F.frame_right y] at he
  change -(w.1 * -w.1 + w.2.1 * -w.2.1) + w.2.2 ⬝ᵥ w.2.2 = 0 at he
  have hn := dot_self_nonneg' w.2.2
  have h1 : w.1 = 0 := by nlinarith [sq_nonneg w.2.1]
  have h2 : w.2.1 = 0 := by nlinarith [sq_nonneg w.1]
  have h3 := eq_zero_of_dot_self_le (w := w.2.2) (by nlinarith)
  have hw : F.frame y a = 0 := Prod.ext h1 (Prod.ext h2 h3)
  rw [← F.frame_left y a, hw]
  simp [unframe]

end Fields

end Collar

end

end NullPenrose.Characteristic
