module

public import NullPenrose.Characteristic.Boost

/-!
# Change of sky measure by a Lorentz boost

The C¹ weighted pullback satisfies a transport equation with generator in
divergence form. Differentiation under the compact sky integral and Stokes
give the change of variables for any boost axis and rapidity.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential


namespace Boost

/-- An ambient line with velocity the negative infinitesimal boost at its center. -/
def line (v : V3) (t : ℝ) (x : V3) (s : ℝ) : V3 := x - (s - t) • field v x

lemma line_center (v : V3) (t : ℝ) (x : V3) : line v t x t = x := by simp [line]

lemma line_deriv (v : V3) (t : ℝ) (x : V3) : HasDerivAt (line v t x) (-field v x) t := by
  have h := (hasDerivAt_const t x).sub
    (((hasDerivAt_id' t).sub_const t).smul_const (field v x))
  rw [one_smul, zero_sub] at h
  exact h

section Path

variable {v x : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) (hx : x ⬝ᵥ x = 1)

include hv

lemma height_deriv (x : V3) :
    HasDerivAt (fun s => v ⬝ᵥ line v t x s) ((v ⬝ᵥ x) ^ 2 - 1) t := by
  have h := (axial v).hasFDerivAt.comp_hasDerivAt t (line_deriv v t x)
  change HasDerivAt _ (v ⬝ᵥ -field v x) _ at h
  rw [dotProduct_neg, field, tproj, dotProduct_sub, dotProduct_smul, hv, smul_eq_mul] at h
  convert h using 1
  · rfl
  ring

lemma num_deriv (x : V3) :
    HasDerivAt (fun s => num v s (line v t x s)) ((v ⬝ᵥ x) • num v t x) t := by
  have h := (line_deriv v t x).add (((((hasDerivAt_cosh t).sub_const 1).mul
    (height_deriv hv t x)).add (hasDerivAt_sinh t)).smul_const v)
  rw [line_center] at h
  convert h using 1
  · rfl
  ext i
  simp only [num, field, tproj, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

include hx

lemma fac_deriv :
    HasDerivAt (fun s => fac v s (line v t x s)) ((v ⬝ᵥ x) * fac v t x) t := by
  have ht : Tendsto (fun s => (s, line v t x s)) (𝓝 t) (𝓝 (t, x)) := by
    simpa only [ContinuousAt, line_center] using
      ((hasDerivAt_id' t).continuousAt.prodMk (line_deriv v t x).continuousAt)
  have h := (hasDerivAt_cosh t).add ((hasDerivAt_sinh t).mul (height_deriv hv t x))
  rw [line_center] at h
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s => raw v s (line v t x s))
    ?_ (ht.eventually (fac_eq_local hv t hx))
  rw [fac_eq hv t hx, raw]
  convert h using 1
  · rfl
  ring

lemma act_deriv : HasDerivAt (fun s => act v s (line v t x s)) 0 t := by
  have hn : fac v t (line v t x t) ≠ 0 := (fac_pos _ _ _).ne'
  have h := ((fac_deriv hv t hx).inv hn).smul (num_deriv hv t x)
  rw [line_center] at h
  convert h using 1
  · rfl
  ext i
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.inv_apply, line_center, smul_eq_mul]
  field_simp [(fac_pos v t x).ne']
  ring

end Path


/-- The pullback of a density of weight two. -/
def density (v : V3) (f : V3 → ℝ) (p : ℝ × V3) : ℝ :=
  f (act v p.1 p.2) / fac v p.1 p.2 ^ 2

lemma density_C1 (v : V3) {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (density v f) :=
  (hf.comp ((act_joint v).of_le (by norm_num))).div
    (((fac_joint v).of_le (by norm_num) : ContDiff ℝ 1 _).pow 2)
    (fun p => pow_ne_zero 2 (fac_pos v p.1 p.2).ne')

lemma density_line {v x : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) (hx : x ⬝ᵥ x = 1)
    {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s => density v f (s, line v t x s))
      (-2 * (v ⬝ᵥ x) * density v f (t, x)) t := by
  have h := (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
    (act_deriv hv t hx)).div ((fac_deriv hv t hx).pow 2)
      (pow_ne_zero 2 (fac_pos v t (line v t x t)).ne')
  convert h using 1
  · rfl
  simp only [density, Function.comp_apply, map_zero, Pi.pow_apply, line_center]
  norm_num
  field_simp [(fac_pos v t x).ne']

/-- Differentiation in rapidity equals spherical divergence. -/
theorem density_rate {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) (θ φ : ℝ) :
    ds (density v f) (t, nVec θ φ) =
      divS (fun x => density v f (t, x) • field v x) θ φ := by
  let x := nVec θ φ
  have hd := (density_C1 v hf).differentiable one_ne_zero
  have h := (hd (t, x)).hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (line_deriv v t x)) (by simp [line_center])
  have he := h.unique (density_line hv t (show x ⬝ᵥ x = 1 from nVec_unit _ _) hf)
  change fderiv ℝ (density v f) (t, x) (1, -field v x) = _ at he
  rw [show ((1, -field v x) : ℝ × V3) = (1, 0) - (0, field v x) by simp,
    map_sub] at he
  rw [divS_smul_field (contDiff_slice (density_C1 v hf) t)
    ((field_C2 v).of_le (by norm_num)) (field_tangent v), div_field, fderiv_slice (hd _), ds]
  dsimp only [x] at he
  linarith

lemma density_rate_zero {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ ω : ℝ × ℝ, ds (density v f) (t, nVec ω.1 ω.2) ∂skyProb = 0 := by
  simp_rw [density_rate hv t hf]
  exact integral_divS_skyProb
    ((contDiff_slice (density_C1 v hf) t).smul ((field_C2 v).of_le (by norm_num)))
    (fun x hx => by
      rw [smul_dotProduct, field_tangent _ _ hx, smul_zero])

/-- Differentiation under the sky integral for a jointly C¹ field. -/
lemma deriv_sky {G : ℝ × V3 → ℝ} (hG : ContDiff ℝ 1 G) (t : ℝ) :
    HasDerivAt (fun s => ∫ ω : ℝ × ℝ, G (s, nVec ω.1 ω.2) ∂skyProb)
      (∫ ω : ℝ × ℝ, ds G (t, nVec ω.1 ω.2) ∂skyProb) t := by
  have hj : Continuous fun p : ℝ × ℝ × ℝ => ds G (p.1, nVec p.2.1 p.2.2) :=
    (continuous_ds hG).comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))
  obtain ⟨C, hC⟩ := (isCompact_closedBall t 1 |>.prod isCompact_skyDomain).exists_bound_of_continuousOn
    hj.continuousOn
  have hc (s : ℝ) : Continuous fun ω : ℝ × ℝ => G (s, nVec ω.1 ω.2) :=
    hG.continuous.comp (continuous_const.prodMk continuous_nVec)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := skyProb)
    (F := fun s ω => G (s, nVec ω.1 ω.2))
    (F' := fun s ω => ds G (s, nVec ω.1 ω.2))
    (bound := fun _ => C) (x₀ := t) (s := Metric.closedBall t 1)
    (Metric.closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    (integrable_skyProb (hc t).continuousOn)
    (hj.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (SphereGreenOperator.RotFamily.ae_skyDomain.mono fun ω hω s hs => hC (s, ω) ⟨hs, hω⟩)
    (integrable_const C) (Eventually.of_forall fun ω s _ =>
      hasDerivAt_ds (hG.differentiable one_ne_zero) s (nVec ω.1 ω.2))).2

/-- The Jacobian for the boost and hence the change of variables for C¹ functions. -/
theorem integral_comp_act {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ)
    {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ ω : ℝ × ℝ, f (act v t (nVec ω.1 ω.2)) / fac v t (nVec ω.1 ω.2) ^ 2 ∂skyProb =
      ∫ ω : ℝ × ℝ, f (nVec ω.1 ω.2) ∂skyProb := by
  let F := fun s => ∫ ω : ℝ × ℝ, density v f (s, nVec ω.1 ω.2) ∂skyProb
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    have h := deriv_sky (density_C1 v hf) s
    rw [density_rate_zero hv s hf] at h
    exact h
  have he : F t = F 0 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  refine he.trans ?_
  unfold F density
  simp only [act_zero hv (nVec_unit _ _), fac_zero hv (nVec_unit _ _), one_pow, div_one]

lemma inverse_mean {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    ∫ ω : ℝ × ℝ, 1 / fac v t (nVec ω.1 ω.2) ^ 2 ∂skyProb = 1 := by
  simpa using integral_comp_act hv t (f := fun _ => 1) contDiff_const

end Boost

end

end NullPenrose.Characteristic
