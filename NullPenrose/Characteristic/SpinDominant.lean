module

public import NullPenrose.Characteristic.SpinRicci

/-!
# Testing the stress against all future causal directions

No division by the null contraction is used. This includes generators
on which the flux vanishes, even if it vanishes only at a single
point. The pointwise cone is equivalent to the spacetime test.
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

lemma quadratic_test {j e r : ℝ} (hr : 0 ≤ r) (hj : 0 ≤ j)
    (h : ∀ t : ℝ, 0 ≤ j * r + t^2 * e - t * r) : r ≤ 4 * j * e := by
  rcases hr.eq_or_lt with hr|hr
  · rw [← hr] at h ⊢
    have he : 0 ≤ e := by simpa using h 1
    exact mul_nonneg (mul_nonneg (by norm_num) hj) he
  by_cases he : e = 0
  · have hq := h (j+1)
    rw [he] at hq
    linarith
  have hq := h (r/(2*e))
  have ha := mul_nonneg hq (sq_nonneg (2*e))
  have hb : 0 ≤ e := by
    by_contra! hn
    have hh := h (j+1)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (j+1)) hn.le]
  field_simp at ha
  linarith only [nonneg_of_mul_nonneg_right ha (mul_pos hr (lt_of_le_of_ne hb (Ne.symm he)))]

lemma causal_pair {j e a b : ℝ} {J w : V3} (hj : 0 ≤ j) (he : 0 ≤ e)
    (hJ : J ⬝ᵥ J ≤ 4 * j * e) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : w ⬝ᵥ w ≤ 2 * a * b) : 0 ≤ a * (2*j) + b * e + J ⬝ᵥ w := by
  have hs := dot_self_nonneg' (crossProduct J w)
  rw [cross_dot_cross, dotProduct_comm w J] at hs
  have hq := mul_le_mul hJ hw (dot_self_nonneg' w) (by positivity)
  have ht : (J ⬝ᵥ w)^2 ≤ (a * (2*j) + b * e)^2 := by
    nlinarith only [hs, hq, sq_nonneg (a * (2*j) - b * e)]
  have hn : -(J ⬝ᵥ w) ≤ a * (2*j) + b * e :=
    le_of_sq_le_sq (by simpa using ht) (by positivity)
  linarith only [hn]

namespace Data

variable (D : Data)

def Future (z : Base) (a : Event) : Prop :=
  Tan z.2 a ∧ 0 ≤ a.1 ∧ 0 ≤ a.2.1 ∧ D.metric (atH z) a a ≤ 0

def stress (ν : ℝ) (z : Base) (u v : V3) (a : Event) :=
  a.1 * D.ricLL z u v + a.2.1 * (D.einstein z u v + 3 * ν) + D.ricLA z u v a.2.2

def Dominant (ν : ℝ) : Prop :=
  ∀ z, D.Tube z → ∀ u v, Frame u v z.2 →
    ∀ a, D.Future z a → 0 ≤ D.stress ν z u v a

def J (ν : ℝ) (z : Base) := dual (D.invE z) ((D.incoming ν).mixedRicci z)

def Cone (ν : ℝ) : Prop :=
  ∀ z, D.Tube z → 0 ≤ D.polar.j z ∧ 0 ≤ D.energy ν z ∧
    D.J ν z ⬝ᵥ D.J ν z ≤ 4 * D.polar.j z * D.energy ν z

lemma J_tan (ν : ℝ) {z : Base} (hx : z.2 ∈ S2) : D.J ν z ⬝ᵥ z.2 = 0 :=
  (plane_dual (D.invE_plane hx)).tangent _

lemma stress_eq {z : Base} (hz : D.Tube z) {u v : V3} (F : Frame u v z.2)
    (ν : ℝ) {a : Event} (ha : Tan z.2 a) :
    D.stress ν z u v a = a.1 * (2 * D.polar.j z) + a.2.1 * D.energy ν z +
      D.J ν z ⬝ᵥ D.frameE z a.2.2 := by
  rw [stress, D.ricLL_eq F, D.ricLA_eq ν hz F ha, ← D.energy_eq hz F,
    J, dual_dot, D.inv_frame hz ha, dotProduct_comm a.2.2]

lemma future_ell (z : Base) : D.Future z ell := by simp [Future, Tan, D.metric_origin, ell]
lemma future_other (z : Base) : D.Future z other := by simp [Future, Tan, D.metric_origin, other]

def test (ν t : ℝ) (z : Base) : Event :=
  (D.J ν z ⬝ᵥ D.J ν z / 2, t^2, D.invE z (-t • D.J ν z))

lemma test_lift (ν t : ℝ) {z : Base} (hz : D.Tube z) :
    D.frameE z (D.test ν t z).2.2 = -t • D.J ν z := by
  exact D.frame_inv hz (by rw [smul_dotProduct, D.J_tan ν hz.1, smul_zero])

lemma future_test (ν t : ℝ) {z : Base} (hz : D.Tube z) : D.Future z (D.test ν t z) := by
  refine ⟨(D.invE_plane hz.1).tangent _,
    div_nonneg (dot_self_nonneg' _) (by norm_num), sq_nonneg _, ?_⟩
  rw [D.metric_origin, D.test_lift ν t hz, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  simp only [test]
  exact le_of_eq (by ring)

variable {D}

theorem Dominant.cone {ν : ℝ} (h : D.Dominant ν) : D.Cone ν := by
  rintro ⟨s,x⟩ hz
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let z := (s,nVec θ φ)
  have F : Frame (eθ θ φ) (eφ θ φ) z.2 := frameS θ φ
  have hr (a : Event) (ha : D.Future z a) := (D.stress_eq hz F ν ha.1) ▸ h z hz _ _ F a ha
  have hj : 0 ≤ D.polar.j z := by
    have he := hr ell (D.future_ell _)
    simp [ell] at he
    linarith
  have he : 0 ≤ D.energy ν z := by simpa [other] using hr other (D.future_other _)
  refine ⟨hj, he, quadratic_test (dot_self_nonneg' _) hj (fun t => ?_)⟩
  have ht := hr (D.test ν t z) (D.future_test ν t hz)
  rw [D.test_lift ν t hz, dotProduct_smul, smul_eq_mul] at ht
  simp only [test] at ht
  linarith only [ht]

theorem Cone.dominant {ν : ℝ} (h : D.Cone ν) : D.Dominant ν := by
  intro z hz u v F a ha
  rw [D.stress_eq hz F ν ha.1]
  obtain ⟨hj,he,hJ⟩ := h z hz
  apply causal_pair hj he hJ ha.2.1 ha.2.2.1
  have hm := ha.2.2.2
  rw [D.metric_origin] at hm
  linarith only [hm]

end Data

end Horizon

end

end NullPenrose.ShearedFit
