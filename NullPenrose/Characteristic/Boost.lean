module

public import NullPenrose.Characteristic.RoundDivergence

/-!
# Lorentz boosts of the round sphere

The null direction `(1,x)` is carried to `fac • (1,act)`. We extend the
positive denominator off the sphere to obtain global ambient C² representatives.
This keeps the sphere calculus free from poles of projective coordinate formulas.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

namespace Boost

/-- Time component of the image of the null direction `(1,x)`. -/
def raw (v : V3) (t : ℝ) (x : V3) : ℝ := cosh t + sinh t * (v ⬝ᵥ x)

/-- Spatial component. -/
def num (v : V3) (t : ℝ) (x : V3) : V3 :=
  x + ((cosh t - 1) * (v ⬝ᵥ x) + sinh t) • v

/-- The time component with a positive C² extension off the sphere. -/
def fac (v : V3) (t : ℝ) (x : V3) : ℝ :=
  Fid (2 * cosh t * raw v t x) / (2 * cosh t)

/-- The action on the sky. -/
def act (v : V3) (t : ℝ) (x : V3) : V3 :=
  (fac v t x)⁻¹ • num v t x

/-- Tangent field generating the boosts about `v`. -/
def field (v : V3) (x : V3) : V3 := tproj x v

lemma fac_pos (v : V3) (t : ℝ) (x : V3) : 0 < fac v t x :=
  div_pos (Fid_pos _) (mul_pos (by norm_num) (cosh_pos _))

lemma field_tangent (v x : V3) (hx : x ⬝ᵥ x = 1) : field v x ⬝ᵥ x = 0 :=
  tproj_tangent hx _

lemma field_C2 (v : V3) : ContDiff ℝ 2 (field v) := contDiff_tproj contDiff_id contDiff_const

lemma raw_joint (v : V3) :
    ContDiff ℝ 2 (fun p : ℝ × V3 => raw v p.1 p.2) :=
  (contDiff_cosh.comp contDiff_fst).add ((contDiff_sinh.comp contDiff_fst).mul
    (contDiff_dot contDiff_const contDiff_snd))

lemma num_joint (v : V3) :
    ContDiff ℝ 2 (fun p : ℝ × V3 => num v p.1 p.2) :=
  contDiff_snd.add (((((contDiff_cosh.comp contDiff_fst).sub contDiff_const).mul
    (contDiff_dot contDiff_const contDiff_snd)).add
      (contDiff_sinh.comp contDiff_fst)).smul contDiff_const)

lemma fac_joint (v : V3) :
    ContDiff ℝ 2 (fun p : ℝ × V3 => fac v p.1 p.2) := by
  have hc : ContDiff ℝ 2 (fun p : ℝ × V3 => 2 * cosh p.1) :=
    contDiff_const.mul (contDiff_cosh.comp contDiff_fst)
  exact (contDiff_Fid.comp (hc.mul (raw_joint v))).div hc
    (fun p => (mul_pos (by norm_num) (cosh_pos p.1)).ne')

lemma act_joint (v : V3) :
    ContDiff ℝ 2 (fun p : ℝ × V3 => act v p.1 p.2) :=
  ((fac_joint v).inv (fun p => (fac_pos v p.1 p.2).ne')).smul (num_joint v)

lemma raw_C2 (v : V3) (t : ℝ) : ContDiff ℝ 2 (raw v t) := contDiff_slice (raw_joint v) t

lemma num_C2 (v : V3) (t : ℝ) : ContDiff ℝ 2 (num v t) := contDiff_slice (num_joint v) t

lemma fac_C2 (v : V3) (t : ℝ) : ContDiff ℝ 2 (fac v t) := contDiff_slice (fac_joint v) t

lemma act_C2 (v : V3) (t : ℝ) : ContDiff ℝ 2 (act v t) := contDiff_slice (act_joint v) t

section Unit

variable {v x : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) (hx : x ⬝ᵥ x = 1)

include hv hx

lemma dot_sq : (v ⬝ᵥ x) ^ 2 ≤ 1 := by
  have h := dot_self_nonneg' (v - (v ⬝ᵥ x) • x)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hv, hx, dotProduct_comm x v] at h
  nlinarith

lemma raw_bound : 1 / 2 < 2 * cosh t * raw v t x := by
  rw [raw]
  nlinarith [sq_nonneg (cosh t + sinh t * (v ⬝ᵥ x)), cosh_sq_sub_sinh_sq t,
    mul_nonneg (sq_nonneg (sinh t)) (sub_nonneg.mpr (dot_sq hv hx))]

lemma fac_eq : fac v t x = raw v t x := by
  rw [fac, Fid_eq (raw_bound hv t hx).le]
  field_simp [(cosh_pos t).ne']

lemma fac_eq_local :
    (fun p : ℝ × V3 => fac v p.1 p.2) =ᶠ[𝓝 (t, x)]
      (fun p : ℝ × V3 => raw v p.1 p.2) := by
  have hc : Continuous fun p : ℝ × V3 => 2 * cosh p.1 * raw v p.1 p.2 :=
    (continuous_const.mul (continuous_cosh.comp continuous_fst)).mul (raw_joint v).continuous
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds (raw_bound hv t hx))] with p hp
  rw [fac, Fid_eq hp.le]
  field_simp [(cosh_pos p.1).ne']

lemma num_sq : num v t x ⬝ᵥ num v t x = fac v t x ^ 2 := by
  rw [fac_eq hv t hx, raw, num]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hv, hx, dotProduct_comm x v]
  linear_combination ((v ⬝ᵥ x) ^ 2 - 1) * cosh_sq_sub_sinh_sq t

/-- Lorentz boosts preserve the sphere of directions. -/
theorem act_unit : act v t x ⬝ᵥ act v t x = 1 := by
  rw [act, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, num_sq hv t hx]
  field_simp [(fac_pos v t x).ne']

omit hx in
lemma axis_num (x : V3) : v ⬝ᵥ num v t x = cosh t * (v ⬝ᵥ x) + sinh t := by
  rw [num, dotProduct_add, dotProduct_smul, smul_eq_mul, hv]
  ring

lemma fac_inverse : fac v (-t) (act v t x) = (fac v t x)⁻¹ := by
  rw [fac_eq hv _ (act_unit hv t hx), raw, cosh_neg, sinh_neg, act, dotProduct_smul,
    smul_eq_mul, axis_num hv]
  have h := (fac_pos v t x).ne'
  field_simp
  rw [fac_eq hv t hx, raw]
  linear_combination cosh_sq_sub_sinh_sq t

/-- Reversing rapidity gives the inverse map. -/
theorem act_inverse : act v (-t) (act v t x) = x := by
  rw [act, fac_inverse hv t hx, inv_inv, num, cosh_neg, sinh_neg]
  rw [act, dotProduct_smul, smul_eq_mul, axis_num hv]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(fac_pos v t x).ne']
  rw [fac_eq hv t hx, raw, num]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((v ⬝ᵥ x) * v i) * cosh_sq_sub_sinh_sq t

lemma fac_zero : fac v 0 x = 1 := by rw [fac_eq hv 0 hx]; simp [raw]

lemma act_zero : act v 0 x = x := by simp [act, fac_zero hv hx, num]

end Unit

/-- Continuous linear functional given by the axis. -/
def axial (v : V3) : V3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun e => v ⬝ᵥ e, fun e f => dotProduct_add v e f⟩,
    fun c e => dotProduct_smul c v e⟩

lemma d_axis (v x : V3) : HasFDerivAt (fun y => v ⬝ᵥ y) (axial v) x :=
  (axial v).hasFDerivAt

lemma d_raw (v : V3) (t : ℝ) (x e : V3) :
    fderiv ℝ (raw v t) x e = sinh t * (v ⬝ᵥ e) := by
  have h : HasFDerivAt (raw v t) (sinh t • axial v) x :=
    ((d_axis v x).const_mul (sinh t)).const_add (cosh t)
  rw [h.fderiv]
  rfl

lemma d_num (v : V3) (t : ℝ) (x e : V3) :
    fderiv ℝ (num v t) x e = e + ((cosh t - 1) * (v ⬝ᵥ e)) • v := by
  have h : HasFDerivAt (num v t)
      (ContinuousLinearMap.id ℝ V3 + ((cosh t - 1) • axial v).smulRight v) x :=
    (hasFDerivAt_id x).add ((((d_axis v x).const_mul (cosh t - 1)).add_const
      (sinh t)).smul_const v)
  rw [h.fderiv]
  rfl

lemma d_field (v x e : V3) :
    fderiv ℝ (field v) x e = -((v ⬝ᵥ x) • e + (v ⬝ᵥ e) • x) := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) v x).sub
    ((d_axis v x).smul (hasFDerivAt_id x))
  unfold field tproj
  erw [h.fderiv]
  simp only [zero_sub]
  rfl

lemma div_field (v : V3) (θ φ : ℝ) :
    divS (field v) θ φ = -2 * (v ⬝ᵥ nVec θ φ) := by
  simp only [divS, d_field, neg_dotProduct, add_dotProduct, smul_dotProduct,
    smul_eq_mul, nVec_dot_eθ, nVec_dot_eφ, eθ_dot_self, eφ_dot_self]
  ring

lemma fac_act (v : V3) (t : ℝ) (x : V3) :
    fac v t x • act v t x = num v t x := by
  rw [act, smul_smul, mul_inv_cancel₀ (fac_pos v t x).ne', one_smul]

section Derivative

variable {v x : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) (hx : x ⬝ᵥ x = 1)

include hv hx

lemma d_fac (e : V3) : fderiv ℝ (fac v t) x e = sinh t * (v ⬝ᵥ e) := by
  have he : fac v t =ᶠ[𝓝 x] raw v t :=
    (show Tendsto (fun y => (t, y)) (𝓝 x) (𝓝 (t, x)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (fac_eq_local hv t hx)
  rw [he.fderiv_eq, d_raw]

lemma grad_fac : tgrad (fac v t) x = sinh t • field v x := by
  have h : grad (fac v t) x = sinh t • v := by
    ext i
    rw [grad, d_fac hv t hx]
    simp
  rw [tgrad, h, field, tproj, tproj, smul_dotProduct, smul_eq_mul, smul_sub, smul_smul]

lemma d_num_decomp (e : V3) :
    fderiv ℝ (num v t) x e =
      fac v t x • fderiv ℝ (act v t) x e + (sinh t * (v ⬝ᵥ e)) • act v t x := by
  have hd := hasFDerivAt_smul_field ((fac_C2 v t).of_le (by norm_num))
    ((act_C2 v t).of_le (by norm_num)) x
  rw [funext (fac_act v t)] at hd
  rw [hd.fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, d_fac hv t hx]

lemma d_num_act {e : V3} (he : e ⬝ᵥ x = 0) :
    fderiv ℝ (num v t) x e ⬝ᵥ act v t x = sinh t * (v ⬝ᵥ e) := by
  rw [act, dotProduct_smul, smul_eq_mul]
  field_simp [(fac_pos v t x).ne']
  rw [d_num, fac_eq hv t hx, raw, num]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hv, he, dotProduct_comm e v]
  linear_combination ((v ⬝ᵥ e) * (v ⬝ᵥ x)) * cosh_sq_sub_sinh_sq t

lemma d_act_tan {e : V3} (he : e ⬝ᵥ x = 0) :
    fderiv ℝ (act v t) x e ⬝ᵥ act v t x = 0 := by
  have h := d_num_act hv t hx he
  rw [d_num_decomp hv t hx, add_dotProduct, smul_dotProduct, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, act_unit hv t hx, mul_one] at h
  exact (mul_eq_zero.mp (add_right_cancel (h.trans (zero_add _).symm))).resolve_left
    (fac_pos v t x).ne'

/-- The round metric pulls back by the reciprocal square of the time factor. -/
theorem conformal {e f : V3} (he : e ⬝ᵥ x = 0) (hf : f ⬝ᵥ x = 0) :
    fac v t x ^ 2 * (fderiv ℝ (act v t) x e ⬝ᵥ fderiv ℝ (act v t) x f) = e ⬝ᵥ f := by
  have h : fderiv ℝ (num v t) x e ⬝ᵥ fderiv ℝ (num v t) x f =
      e ⬝ᵥ f + sinh t ^ 2 * (v ⬝ᵥ e) * (v ⬝ᵥ f) := by
    rw [d_num, d_num]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hv, dotProduct_comm e v]
    linear_combination ((v ⬝ᵥ e) * (v ⬝ᵥ f)) * cosh_sq_sub_sinh_sq t
  rw [d_num_decomp hv t hx, d_num_decomp hv t hx] at h
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, d_act_tan hv t hx he, dotProduct_comm (act v t x) (fderiv ℝ (act v t) x f),
    d_act_tan hv t hx hf, act_unit hv t hx] at h
  linear_combination h

end Derivative

section Gradient

variable {v x : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) (hx : x ⬝ᵥ x = 1)

include hv hx

lemma grad_sq_le {p q : V3 → ℝ} (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (he : ∀ y, y ⬝ᵥ y = 1 → q (act v t y) = p y) :
    fac v t x ^ 2 * (tgrad p x ⬝ᵥ tgrad p x) ≤
      tgrad q (act v t x) ⬝ᵥ tgrad q (act v t x) := by
  have ha : ContDiff ℝ 1 (act v t) := (act_C2 v t).of_le (by norm_num)
  have hu := tgrad_tan p x hx
  have ht : tgrad (q ∘ act v t) x = tgrad p x := by
    obtain ⟨ω, _, rfl⟩ := exists_skyDomain_nVec hx
    exact tgrad_congr_S2 (hq.comp ha) hp (fun a b => he _ (nVec_unit a b)) _ _
  have hd : tgrad q (act v t x) ⬝ᵥ fderiv ℝ (act v t) x (tgrad p x) =
      tgrad p x ⬝ᵥ tgrad p x := by
    rw [tgrad_dot_tan (d_act_tan hv t hx hu), ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp x ((hq.differentiable one_ne_zero) _) ((ha.differentiable one_ne_zero) _),
      ← tgrad_dot_tan hu, ht]
  have h := dot_self_nonneg' (tgrad q (act v t x) -
    (fac v t x ^ 2) • fderiv ℝ (act v t) x (tgrad p x))
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (fderiv ℝ (act v t) x (tgrad p x)) (tgrad q (act v t x)),
    hd, conformal hv t hx hu hu] at h
  linarith

/-- Transformation of the squared tangential gradient of a scalar. -/
theorem grad_sq {p q : V3 → ℝ} (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (he : ∀ y, y ⬝ᵥ y = 1 → q (act v t y) = p y) :
    tgrad q (act v t x) ⬝ᵥ tgrad q (act v t x) =
      fac v t x ^ 2 * (tgrad p x ⬝ᵥ tgrad p x) := by
  refine le_antisymm ?_ (grad_sq_le hv t hx hp hq he)
  have h := grad_sq_le hv (-t) (act_unit hv t hx) hq hp (fun y hy => by
    have h' := he _ (act_unit hv (-t) hy)
    have hi := act_inverse hv (-t) hy
    rw [neg_neg] at hi
    exact h'.symm.trans (congrArg q hi))
  rw [fac_inverse hv t hx, act_inverse hv t hx, inv_pow,
    inv_mul_le_iff₀ (pow_pos (fac_pos v t x) 2)] at h
  exact h

end Gradient

/-- The angular gradient of the logarithmic scale. -/
def drift (v : V3) (t : ℝ) (x : V3) : V3 := (sinh t / fac v t x) • field v x

lemma drift_C2 (v : V3) (t : ℝ) : ContDiff ℝ 2 (drift v t) :=
  (contDiff_const.div (fac_C2 v t) (fun x => (fac_pos v t x).ne')).smul (field_C2 v)

lemma drift_tangent (v : V3) (t : ℝ) (x : V3) (hx : x ⬝ᵥ x = 1) :
    drift v t x ⬝ᵥ x = 0 := by
  rw [drift, smul_dotProduct, field_tangent v x hx, smul_zero]

lemma fac_drift (v : V3) (t : ℝ) (x : V3) :
    fac v t x • drift v t x = sinh t • field v x := by
  rw [drift, smul_smul, mul_div_cancel₀ _ (fac_pos v t x).ne']

lemma grad_fac_drift {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    {x : V3} (hx : x ⬝ᵥ x = 1) : tgrad (fac v t) x = fac v t x • drift v t x := by
  rw [fac_drift, grad_fac hv t hx]

/-- Liouville's equation for the logarithmic scale. -/
theorem div_drift {v : V3} (hv : v ⬝ᵥ v = 1) (t θ φ : ℝ) :
    divS (drift v t) θ φ = 1 / (fac v t (nVec θ φ)) ^ 2 - 1 := by
  let x := nVec θ φ
  have hx : x ⬝ᵥ x = 1 := nVec_unit _ _
  have hd := divS_scale ((fac_C2 v t).of_le (by norm_num))
    ((drift_C2 v t).of_le (by norm_num)) (drift_tangent v t) θ φ
  rw [funext (fac_drift v t), divS_scale contDiff_const
    ((field_C2 v).of_le (by norm_num)) (field_tangent v), div_field, tgrad_const,
    Pi.zero_apply, zero_dotProduct, add_zero, grad_fac hv t hx] at hd
  change sinh t * (-2 * (v ⬝ᵥ x)) = fac v t x * divS (drift v t) θ φ +
    (sinh t • field v x) ⬝ᵥ drift v t x at hd
  have hq : field v x ⬝ᵥ field v x = 1 - (v ⬝ᵥ x) ^ 2 := by
    simp only [field, tproj, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm x v, hv, hx]
    ring
  rw [show drift v t x = (sinh t / fac v t x) • field v x from rfl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hq] at hd
  change _ = 1 / fac v t x ^ 2 - 1
  have h := (fac_pos v t x).ne'
  field_simp at hd ⊢
  rw [fac_eq hv t hx, raw] at hd ⊢
  linear_combination -hd + cosh_sq_sub_sinh_sq t

end Boost

end

end NullPenrose.Characteristic
