module

public import NullPenrose.Uniformization.BondiScaledSky

/-!
# Angular interpolation on the sky

Bounded second derivatives and a decaying supremum norm give a
square-root improvement for tangential first derivatives. The proof
uses a unit curve through each point and a finite difference with a
step depending on radius.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

namespace AngularEstimate

open Real

lemma curve (x : Sph) {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    ∃ q : ℝ → V3, ContDiff ℝ 2 q ∧ (∀ t, ∃ y : Sph, pt y = q t) ∧
      q 0 = pt x ∧ HasDerivAt q v 0 := by
  let d := fun t : ℝ => 1 + t^2 * (v ⬝ᵥ v)
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hp (t : ℝ) : 0 < d t := by unfold d; positivity
  let q := fun t : ℝ => (√(d t))⁻¹ • (pt x + t • v)
  have hs : ContDiff ℝ 2 d := by unfold d; fun_prop
  refine ⟨q, ((hs.sqrt fun t => (hp t).ne').inv
    (fun t => (Real.sqrt_pos.mpr (hp t)).ne')).smul
      (contDiff_const.add (contDiff_id.smul contDiff_const)), ?_, ?_, ?_⟩
  · intro t
    have he : (pt x + t • v) ⬝ᵥ (pt x + t • v) = d t := by
      simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
        pt_dot_self,hv,dotProduct_comm v (pt x),smul_eq_mul,d]
      ring
    have hu : q t ⬝ᵥ q t = 1 := by
      unfold q
      rw [smul_dotProduct,dotProduct_smul,he,
        smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,Real.sq_sqrt (hp t).le,
        inv_mul_cancel₀ (hp t).ne']
    exact ⟨⟨CK.lift _,mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hu)⟩,rfl⟩
  · simp [q,d]
  · have hd : HasDerivAt d 0 0 := by
      simpa [d] using! ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (v ⬝ᵥ v)).const_add (1:ℝ))
    have hg := ((hd.sqrt (hp 0).ne').inv (Real.sqrt_pos.mpr (hp 0)).ne').smul
      ((hasDerivAt_const (0:ℝ) (pt x)).add ((hasDerivAt_id' (0:ℝ)).smul_const v))
    simpa only [Pi.inv_apply,d,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul,
      add_zero,zero_add,Real.sqrt_one,inv_one,zero_div,neg_zero,zero_smul,one_smul] using! hg

lemma difference {f g h : ℝ → ℝ} {A B d : ℝ} (hd : 1 ≤ d) (hb : 0 ≤ B)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (h₀ : ∀ t, d^2 * |f t| ≤ A) (h₂ : ∀ t ∈ Icc (0:ℝ) 1, |h t| ≤ B) :
    d * |g 0| ≤ 2*A + B := by
  have hp := lt_of_lt_of_le zero_lt_one hd
  have hi : 0 < d⁻¹ := inv_pos.mpr hp
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hi
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  have hs : d * |g c| ≤ 2*A := by
    rw [he,sub_zero,abs_div,abs_of_pos hi,div_inv_eq_mul]
    calc
      _ = d^2 * |f d⁻¹ - f 0| := by ring
      _ ≤ d^2 * (|f d⁻¹| + |f 0|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)
      _ ≤ 2*A := by rw [mul_add,two_mul]; exact add_le_add (h₀ _) (h₀ _)
  have hm : c ≤ 1 := hc.2.le.trans (inv_le_one_of_one_le₀ hd)
  have hl : d * |g c - g 0| ≤ B := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t (_ : t ∈ Icc (0:ℝ) 1) => (hg t).hasDerivWithinAt)
      (fun t ht => h₂ t (Ico_subset_Icc_self ht)) c ⟨hc.1.le,hm⟩
    rw [Real.norm_eq_abs,sub_zero] at hh
    refine (mul_le_mul_of_nonneg_left (hh.trans
      (mul_le_mul_of_nonneg_left hc.2.le hb)) hp.le).trans_eq ?_
    field_simp
  have hu : |g 0| ≤ |g c| + |g c - g 0| := by simpa using abs_sub (g c) (g c - g 0)
  exact (mul_le_mul_of_nonneg_left hu hp.le).trans ((mul_add _ _ _).trans_le (add_le_add hs hl))

variable {F : Base3 → ℝ} {q : ℝ → V3}

def velocity (q : ℝ → V3) (t : ℝ) : Base3 := (0,_root_.deriv q t)
def acceleration (q : ℝ → V3) (t : ℝ) : Base3 := (0,_root_.deriv (_root_.deriv q) t)

def first (F : Base3 → ℝ) (q : ℝ → V3) (r t : ℝ) :=
  fderiv ℝ F (r,q t) (velocity q t)

def second (F : Base3 → ℝ) (q : ℝ → V3) (r t : ℝ) :=
  fderiv ℝ (fderiv ℝ F) (r,q t) (velocity q t) (velocity q t) +
    fderiv ℝ F (r,q t) (acceleration q t)

lemma derivatives (h : ScaledOrder 0 2 F) (hq : ContDiff ℝ 2 q) (r t : ℝ) :
    HasDerivAt (fun s => F (r,q s)) (first F q r t) t ∧
    HasDerivAt (first F q r) (second F q r t) t := by
  have hd : ContDiff ℝ 1 (_root_.deriv q) := ContDiff.deriv' (by norm_num; exact hq)
  have hv := (hasDerivAt_const t r).prodMk ((hq.differentiable (by norm_num) t).hasDerivAt)
  have ha := (hasDerivAt_const t (0:ℝ)).prodMk ((hd.differentiable one_ne_zero t).hasDerivAt)
  exact ⟨(h.diff _).hasFDerivAt.comp_hasDerivAt t hv,
    ((h.ambient.diff _).hasFDerivAt.comp_hasDerivAt t hv).clm_apply ha⟩

lemma bounded (h : ScaledOrder 0 2 F) (hq : ContDiff ℝ 2 q)
    (hu : ∀ t, ∃ x : Sph, pt x = q t) :
    ∃ B ≥ 0, ∀ᶠ r : ℝ in atTop, ∀ t ∈ Icc (0:ℝ) 1, |second F q r t| ≤ B := by
  obtain ⟨C,hc,he⟩ := h.ambient.value.sky
  obtain ⟨D,hd,hf⟩ := h.ambient.ambient.value.sky
  simp only [pow_zero,one_smul] at he hf
  have hv : ContDiff ℝ 1 (_root_.deriv q) := ContDiff.deriv' (by norm_num; exact hq)
  have ha : ContDiff ℝ 0 (_root_.deriv (_root_.deriv q)) := ContDiff.deriv' (by simpa using hv)
  have hv' : Continuous (velocity q) := continuous_const.prodMk hv.continuous
  have ha' : Continuous (acceleration q) := continuous_const.prodMk ha.continuous
  have hb : Continuous (fun t => D * ‖velocity q t‖ * ‖velocity q t‖ + C * ‖acceleration q t‖) :=
    ((continuous_const.mul hv'.norm).mul hv'.norm).add (continuous_const.mul ha'.norm)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hb.continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  filter_upwards [he,hf] with r hr hr'
  intro t ht
  obtain ⟨x,hx⟩ := hu t
  have h₁ := hr x
  have h₂ := hr' x
  rw [hx] at h₁ h₂
  refine (abs_add_le _ _).trans ?_
  refine le_trans ?_ ((le_abs_self _).trans ((hB t ht).trans (le_max_left _ _)))
  apply add_le_add
  · refine ((fderiv ℝ (fderiv ℝ F) (r,q t) (velocity q t)).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (((fderiv ℝ (fderiv ℝ F) (r,q t)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (norm_nonneg _)
  exact ((fderiv ℝ F (r,q t)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))

lemma interpolate (h : ScaledOrder 0 2 F) {A : ℝ}
    (hs : ∀ᶠ r : ℝ in atTop, ∀ y : Sph, √r * |F (r,pt y)| ≤ A)
    (x : Sph) {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    ∃ B : ℝ, ∀ᶠ r : ℝ in atTop, √√r * |fderiv ℝ F (r,pt x) (0,v)| ≤ B := by
  obtain ⟨p,hp,hu,h₀,h₁⟩ := curve x hv
  obtain ⟨B,hb,h₂⟩ := bounded h hp hu
  refine ⟨2*A + B,?_⟩
  filter_upwards [hs,h₂,eventually_ge_atTop 1] with r hr hr' h₃
  have ht (t : ℝ) : (√√r)^2 * |F (r,p t)| ≤ A := by
    obtain ⟨y,hy⟩ := hu t
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),← hy]
    exact hr y
  have hm := difference (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h₃)) hb
    (fun t => (derivatives h hp r t).1) (fun t => (derivatives h hp r t).2) ht hr'
  simpa only [first,velocity,h₀,h₁.deriv] using hm

end AngularEstimate

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
