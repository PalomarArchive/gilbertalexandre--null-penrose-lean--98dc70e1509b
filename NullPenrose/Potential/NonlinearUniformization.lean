module

public import NullPenrose.Potential.SphericalPotential

/-!
# Nonlinear uniformization on `𝕊²`: the exponential map, conformal Killing fields, zonal metrics

`Uniformization.ConformalSphere.lemma13` is the inverse function step of `lem:unif` under the
hypothesis that the geometric map `Φ(λ, X) = e^{2λ}(exp X)^*γ` is strictly differentiable with
the spectral linearization. This module proves explicit geometric facts about that map and a
genuinely nonlinear uniformization theorem for a class of metrics, without the inverse function
theorem.

* **The exponential map of the round sphere** (`expS`): `exp_x(v) = cos|v| x + sinc|v| v`, an
  explicit formula. For unit `x` and tangent `v` it lands on the sphere (`expS_unit`); it fixes the
  base point (`expS_zero`); along tangent lines its velocity at `0` is `v`
  (`hasDerivAt_expS_line`), so `D exp_x(0) = id`; along a unit tangent `e` it is the great circle
  `cos s x + sin s e` (`expS_great_circle`), and along meridians `exp_{n(θ, φ)}(s e_θ) = n(θ + s, φ)`
  (`expS_meridian`).
* **Conformal Killing fields** (`deform`, `confKilling`): the deformation `⟨DX u, w⟩ + ⟨u, DX w⟩`
  is the Lie derivative `L_X γ` on tangent vectors. The three rotations `ω × x` are Killing
  (`deform_rotation`), the three boosts `w - (w·x) x` are conformal with factor `-2 w·x`
  (`deform_boost`, `divA_boost`), and every field of the six-parameter family
  `ω × x + w - (w·x) x` has vanishing trace-free deformation `(L_X γ)° = 0`
  (`confKilling_six`); the family is injective in `(ω, w)` (`six_injective`).
* **Zonal uniformization** (`zonal_uniformization`): for every continuous `a` with `1 + a > 0`,
  the zonal metric `h = (1 + a) dθ² + sin²θ dφ²`, written in the isothermal coordinate
  `u = log tan(θ/2)` as `(1 + a(u)) sin²θ du² + sin²θ dφ²`, is **exactly** `e^{2λ}(exp X)^*γ` for
  the explicit meridional field `X = (Ψ - θ) e_θ`, `Ψ = F(u + J(u))`, `F(u) = 2 arctan eᵘ`,
  `J(u) = ∫₀ᵘ (√(1 + a) - 1)`, and `λ = log cosh(u + J) - log cosh u`. The proof is the classical
  isothermal-coordinate integration, with no smallness of `a` and no inverse function theorem.
* **Bounds** (`zonal_bounds`, `zPsi_strictMono`): for `|a| ≤ M` supported in `[-R, R]`,
  `|λ|, |Ψ - θ|, |X| ≤ R M`; `Ψ` is a strictly increasing map of the meridian onto `(0, π)`.
* **Witness** (`zonal_witness`): the tent perturbation `a = ε max(0, 1 - |u|)`, for every `ε > 0`,
  satisfies all hypotheses, differs from the round metric, and has a nontrivial uniformization
  (`λ(1) > 0`, `Ψ(1) > F(1)`, `X(1, 0) ≠ 0`).

**Scope.** The general (non-zonal) `lem:unif` still uses the inverse-function hypothesis of
`lemma13`: its proof needs the bounded right inverse of the conformal Killing operator
`C^{1,α} → C^{0,α}` (Schauder estimates on `𝕊²`), which is not formalized.
-/

@[expose] public section

namespace NullPenrose.Potential

noncomputable section

open Real MeasureTheory Set Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator

/-! ## 1. The exponential map of the round sphere -/

/-- The Euclidean length `|v| = √(v·v)`. -/
def vlen (v : V3) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- **The exponential map of the round sphere**: `exp_x(v) = cos|v| x + sinc|v| v`. -/
def expS (x v : V3) : V3 := cos (vlen v) • x + sinc (vlen v) • v

lemma sinc_mul_self (r : ℝ) : sinc r * r = sin r := by
  rcases eq_or_ne r 0 with h | h
  · simp [h]
  · rw [sinc_of_ne_zero h]; field_simp

lemma vlen_smul (s : ℝ) (v : V3) : vlen (s • v) = |s| * vlen v := by
  unfold vlen
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]

lemma vlen_sq (v : V3) : vlen v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dot_self_nonneg' v)

lemma expS_zero (x : V3) : expS x 0 = x := by
  simp [expS, vlen]

/-- **The exponential map lands on the sphere.** -/
theorem expS_unit {x v : V3} (hx : x ⬝ᵥ x = 1) (hv : x ⬝ᵥ v = 0) :
    expS x v ⬝ᵥ expS x v = 1 := by
  unfold expS
  have hvx : v ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hv
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx,
    hv, hvx]
  rw [← vlen_sq v]
  have h1 := sinc_mul_self (vlen v)
  have h2 := sin_sq_add_cos_sq (vlen v)
  linear_combination (sinc (vlen v) * vlen v + sin (vlen v)) * h1 + h2

/-- **Great circles**: `exp_x(s e) = cos s x + sin s e` for a unit vector `e`. -/
theorem expS_great_circle (x : V3) {e : V3} (he : e ⬝ᵥ e = 1) (s : ℝ) :
    expS x (s • e) = cos s • x + sin s • e := by
  have hl : vlen e = 1 := by rw [vlen, he, Real.sqrt_one]
  unfold expS
  rw [vlen_smul, hl, mul_one, smul_smul]
  congr 1
  · rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, cos_neg]
  · congr 1
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h, sinc_mul_self]
    · rw [abs_of_nonpos h, sinc_neg]; exact sinc_mul_self s

/-- **Meridians**: `exp_{n(θ, φ)}(s e_θ) = n(θ + s, φ)`. -/
theorem expS_meridian (θ φ s : ℝ) : expS (nVec θ φ) (s • eθ θ φ) = nVec (θ + s) φ := by
  rw [expS_great_circle _ (eθ_dot_self θ φ)]
  ext i; fin_cases i <;> simp [nVec, eθ, sin_add, cos_add] <;> ring

/-- **`D exp_x(0) = id`**: along every line `t ↦ t v` the exponential map has velocity `v` at
`t = 0`. -/
theorem hasDerivAt_expS_line (x v : V3) : HasDerivAt (fun t : ℝ => expS x (t • v)) v 0 := by
  rcases eq_or_ne (vlen v) 0 with h0 | h0
  · have hv : v = 0 := by
      have : v ⬝ᵥ v = 0 := by rw [← vlen_sq, h0]; ring
      exact dotProduct_self_eq_zero.1 this
    subst hv
    simpa [expS_zero] using hasDerivAt_const (0 : ℝ) x
  · set r := vlen v
    have hr : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have e : (fun t : ℝ => expS x (t • v)) = fun t => cos (t * r) • x + (sin (t * r) / r) • v := by
      funext t
      unfold expS
      rw [vlen_smul, smul_smul]
      congr 1
      · rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, neg_mul, cos_neg]
      · congr 1
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
          rcases eq_or_ne t 0 with ht | ht
          · subst ht; simp
          · rw [sinc_of_ne_zero (mul_ne_zero ht hr.ne')]; field_simp
        · rw [abs_of_nonpos h, neg_mul, sinc_neg]
          rcases eq_or_ne t 0 with ht | ht
          · subst ht; simp
          · rw [sinc_of_ne_zero (mul_ne_zero ht hr.ne')]; field_simp
    rw [e]
    have h1 : HasDerivAt (fun t : ℝ => cos (t * r)) (-(sin (0 * r)) * r) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const r).cos
    have h2 : HasDerivAt (fun t : ℝ => sin (t * r) / r) (cos (0 * r) * r / r) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const r).sin).div_const r
    convert (h1.smul_const x).add (h2.smul_const v) using 1
    simp [hr.ne']

/-! ## 2. Conformal Killing fields -/

/-- The deformation `(L_X γ)(u, w) = ⟨DX u, w⟩ + ⟨u, DX w⟩` of an ambient field. -/
def deform (X : V3 → V3) (x u w : V3) : ℝ :=
  fderiv ℝ X x u ⬝ᵥ w + u ⬝ᵥ fderiv ℝ X x w

/-- The trace-free deformation `(L_X γ)°(u, w) = (L_X γ)(u, w) - div_S X ⟨u, w⟩`. -/
def confKilling (X : V3 → V3) (x u w : V3) : ℝ := deform X x u w - divA X x * (u ⬝ᵥ w)

/-- The rotation field `x ↦ ω × x`. -/
def rotField (ω : V3) (x : V3) : V3 := ω ⨯₃ x

/-- The boost field `x ↦ w - (w·x) x`. -/
def boostField (w : V3) (x : V3) : V3 := w - (w ⬝ᵥ x) • x

lemma hasFDerivAt_rotField (ω x : V3) : HasFDerivAt (rotField ω) (crossL ω) x :=
  (crossL ω).hasFDerivAt

/-- The derivative of the boost field, `u ↦ -((w·u) x + (w·x) u)`. -/
def boostD (w x : V3) : V3 →L[ℝ] V3 :=
  -((dotLV w).smulRight x + (w ⬝ᵥ x) • ContinuousLinearMap.id ℝ V3)

lemma boostD_apply (w x u : V3) : boostD w x u = -((w ⬝ᵥ u) • x + (w ⬝ᵥ x) • u) := rfl

lemma hasFDerivAt_boostField (w x : V3) : HasFDerivAt (boostField w) (boostD w x) x := by
  have h1 : HasFDerivAt (fun y : V3 => w ⬝ᵥ y) (dotLV w) x := (dotLV w).hasFDerivAt
  have h3 : HasFDerivAt (fun y : V3 => w - (w ⬝ᵥ y) • y)
      (0 - ((w ⬝ᵥ x) • ContinuousLinearMap.id ℝ V3 + (dotLV w).smulRight x)) x :=
    (hasFDerivAt_const w x).sub (h1.smul (hasFDerivAt_id x))
  refine h3.congr_fderiv ?_
  ext u : 1
  rw [boostD_apply]
  simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [add_comm]
  rfl

lemma fderiv_boostField (w x u : V3) :
    fderiv ℝ (boostField w) x u = -((w ⬝ᵥ u) • x + (w ⬝ᵥ x) • u) := by
  rw [(hasFDerivAt_boostField w x).fderiv, boostD_apply]

/-- **Rotations are Killing**: `L_{ω × x} γ = 0`. -/
theorem deform_rotation (ω x u w : V3) : deform (rotField ω) x u w = 0 := by
  unfold deform
  rw [(hasFDerivAt_rotField ω x).fderiv, crossL_apply, crossL_apply, dotProduct_comm (ω ⨯₃ u) w,
    triple_product_permutation w ω u, triple_product_permutation u ω w, ← cross_anticomm u w,
    dotProduct_neg]
  ring

/-- **Boosts are conformal Killing**: on tangent vectors, `L_{w - (w·x)x} γ = -2 (w·x) γ`. -/
theorem deform_boost (w x u v : V3) (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0) :
    deform (boostField w) x u v = -2 * (w ⬝ᵥ x) * (u ⬝ᵥ v) := by
  have hu' : u ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hu
  have hv' : v ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hv
  unfold deform
  rw [fderiv_boostField, fderiv_boostField]
  simp only [neg_dotProduct, dotProduct_neg, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hv, hu', mul_zero, zero_add]
  ring

lemma single_dot (i : Fin 3) (v : V3) : (v i) = v ⬝ᵥ Pi.single i 1 := by
  simp [dotProduct, Pi.single_apply]

/-- `div_S (w - (w·x) x) = -2 w·x` on the sphere. -/
theorem divA_boost (w x : V3) (hx : x ⬝ᵥ x = 1) : divA (boostField w) x = -2 * (w ⬝ᵥ x) := by
  unfold divA
  simp only [fderiv_boostField, Fin.sum_univ_three, neg_dotProduct, add_dotProduct,
    smul_dotProduct, smul_eq_mul, hx]
  have hw : w ⬝ᵥ x = w 0 * x 0 + w 1 * x 1 + w 2 * x 2 := dot3 w x
  simp [hw]
  ring

lemma cross_single_self (ω : V3) (i : Fin 3) : (ω ⨯₃ Pi.single i 1) i = 0 := by
  fin_cases i <;> simp [cross_apply]

lemma divA_rotField (ω x : V3) : divA (rotField ω) x = 0 := by
  unfold divA
  rw [(hasFDerivAt_rotField ω x).fderiv]
  simp only [crossL_apply, Fin.sum_univ_three, cross_single_self]
  rw [dotProduct_comm, dot_cross_self]
  ring

/-- The six-parameter family `ω × x + w - (w·x) x`. -/
def sixField (ω w : V3) (x : V3) : V3 := rotField ω x + boostField w x

/-- **The six conformal Killing fields**: every field of the family `ω × x + w - (w·x) x` has
vanishing trace-free deformation on the tangent planes of the sphere. -/
theorem confKilling_six (ω w x u v : V3) (hx : x ⬝ᵥ x = 1) (hu : x ⬝ᵥ u = 0)
    (hv : x ⬝ᵥ v = 0) : confKilling (sixField ω w) x u v = 0 := by
  have hR := hasFDerivAt_rotField ω x
  have hB := hasFDerivAt_boostField w x
  have hS : HasFDerivAt (sixField ω w) _ x := hR.add hB
  have hd : deform (sixField ω w) x u v =
      deform (rotField ω) x u v + deform (boostField w) x u v := by
    unfold deform
    rw [hS.fderiv, hR.fderiv, hB.fderiv]
    simp only [add_apply, add_dotProduct, dotProduct_add]
    ring
  have hdiv : divA (sixField ω w) x = divA (rotField ω) x + divA (boostField w) x := by
    unfold divA
    rw [hS.fderiv, hR.fderiv, hB.fderiv]
    simp only [add_apply, Pi.add_apply, Finset.sum_add_distrib, add_dotProduct]
    ring
  unfold confKilling
  rw [hd, hdiv, deform_rotation, deform_boost w x u v hu hv, divA_rotField, divA_boost w x hx]
  ring

/-- The six fields are independent: the family is injective in `(ω, w)` on the sphere. -/
theorem six_injective {ω w : V3} (h : ∀ x : V3, x ⬝ᵥ x = 1 → sixField ω w x = 0) :
    ω = 0 ∧ w = 0 := by
  have e : ∀ i : Fin 3, (Pi.single i 1 : V3) ⬝ᵥ Pi.single i 1 = 1 := fun i => by
    simp [dotProduct, Pi.single_apply]
  have h0 := h _ (e 0)
  have h1 := h _ (e 1)
  have h2 := h _ (e 2)
  simp only [sixField, rotField, boostField] at h0 h1 h2
  have c := fun (i : Fin 3) (hh : ω ⨯₃ Pi.single i 1 + (w - (w ⬝ᵥ Pi.single i 1) •
    (Pi.single i 1 : V3)) = 0) (j : Fin 3) => congrFun hh j
  have a01 := c 0 h0 1; have a02 := c 0 h0 2
  have a10 := c 1 h1 0; have a12 := c 1 h1 2
  have a20 := c 2 h2 0; have a21 := c 2 h2 1
  simp [cross_apply, dotProduct, Pi.single_apply] at a01 a02 a10 a12
  simp [cross_apply, dotProduct, Pi.single_apply] at a20 a21
  constructor
  · ext i; fin_cases i <;> simp <;> linarith
  · ext i; fin_cases i <;> simp <;> linarith

/-! ## 3. Zonal uniformization in isothermal coordinates

In the isothermal coordinate `u = log tan(θ/2)` of the round sphere, `θ = F(u) = 2 arctan eᵘ`,
`sin θ = 1/cosh u` and `dθ = sin θ du`, so `γ = sin²θ (du² + dφ²)`. A zonal metric
`h = (1 + a) dθ² + sin²θ dφ²` reads `h = (1 + a) sin²θ du² + sin²θ dφ²`. -/

/-- The colatitude of the isothermal (Mercator) coordinate: `F(u) = 2 arctan eᵘ`, the inverse of
`θ ↦ log tan(θ/2)`. -/
def merF (u : ℝ) : ℝ := 2 * arctan (exp u)

lemma inv_cosh_eq (u : ℝ) : (cosh u)⁻¹ = 2 * exp u / (1 + exp u ^ 2) := by
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

/-- **`sin θ = 1/cosh u`.** -/
lemma sin_merF (u : ℝ) : sin (merF u) = (cosh u)⁻¹ := by
  unfold merF
  have h1 : 0 < 1 + exp u ^ 2 := by positivity
  have hs : √(1 + exp u ^ 2) ^ 2 = 1 + exp u ^ 2 := Real.sq_sqrt h1.le
  rw [sin_two_mul, sin_arctan, cos_arctan, inv_cosh_eq,
    show 2 * (exp u / √(1 + exp u ^ 2)) * (1 / √(1 + exp u ^ 2))
      = 2 * exp u / √(1 + exp u ^ 2) ^ 2 by ring, hs]

/-- **`dθ/du = sin θ = 1/cosh u`.** -/
lemma hasDerivAt_merF (u : ℝ) : HasDerivAt merF (cosh u)⁻¹ u := by
  have h : HasDerivAt merF (2 * (1 / (1 + exp u ^ 2) * exp u)) u :=
    ((hasDerivAt_arctan (exp u)).comp u (Real.hasDerivAt_exp u)).const_mul 2
  refine h.congr_deriv ?_
  rw [inv_cosh_eq]
  ring

lemma merF_pos (u : ℝ) : 0 < merF u := by
  unfold merF; have := arctan_pos.2 (exp_pos u); linarith

lemma merF_lt_pi (u : ℝ) : merF u < π := by
  unfold merF; have := arctan_lt_pi_div_two (exp u); linarith

lemma merF_strictMono : StrictMono merF := fun x y h => by
  unfold merF; have := arctan_strictMono (exp_strictMono h); linarith

/-- `F` is onto `(0, π)`: `F(log tan(θ/2)) = θ`. -/
lemma merF_logTan {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : merF (log (tan (θ / 2))) = θ := by
  have ht : 0 < tan (θ / 2) := tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1])
    (by linarith [hθ.2])
  unfold merF
  rw [exp_log ht, arctan_tan (by linarith [hθ.1, pi_pos]) (by linarith [hθ.2])]
  ring

/-- `F` is `1`-Lipschitz. -/
lemma abs_merF_sub (x y : ℝ) : |merF x - merF y| ≤ |x - y| := by
  have hd : Differentiable ℝ merF := fun z => (hasDerivAt_merF z).differentiableAt
  have hb : ∀ z, deriv merF z ≤ 1 := fun z => by
    rw [(hasDerivAt_merF z).deriv]; exact inv_le_one_of_one_le₀ (one_le_cosh z)
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 (merF_strictMono.monotone h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    simpa using image_sub_le_mul_sub_of_deriv_le hd hb h
  · rw [abs_of_nonneg (sub_nonneg.2 (merF_strictMono.monotone h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    simpa using image_sub_le_mul_sub_of_deriv_le hd hb h

lemma cosh_add_le (x y : ℝ) : cosh (x + y) ≤ cosh x * exp |y| := by
  have h1 : sinh x * sinh y ≤ cosh x * sinh |y| :=
    calc sinh x * sinh y ≤ |sinh x * sinh y| := le_abs_self _
      _ = |sinh x| * sinh |y| := by rw [abs_mul, abs_sinh y]
      _ ≤ cosh x * sinh |y| := by
        apply mul_le_mul_of_nonneg_right _ (sinh_nonneg_iff.2 (abs_nonneg y))
        rw [abs_sinh, ← cosh_abs x]; exact le_of_lt (sinh_lt_cosh _)
  rw [cosh_add, ← cosh_abs y, ← Real.cosh_add_sinh |y|, mul_add]
  linarith

/-- `log ∘ cosh` is `1`-Lipschitz. -/
lemma abs_log_cosh_sub (x y : ℝ) : |log (cosh (x + y)) - log (cosh x)| ≤ |y| := by
  have hx := cosh_pos x
  have hxy := cosh_pos (x + y)
  have h1 : log (cosh (x + y)) ≤ log (cosh x) + |y| := by
    rw [← log_exp |y|, ← log_mul hx.ne' (exp_pos _).ne']
    exact log_le_log hxy (cosh_add_le x y)
  have h2 : log (cosh x) ≤ log (cosh (x + y)) + |y| := by
    rw [← log_exp |y|, ← log_mul hxy.ne' (exp_pos _).ne']
    have := cosh_add_le (x + y) (-y)
    rw [add_neg_cancel_right, abs_neg] at this
    exact log_le_log hx this
  rw [abs_sub_le_iff]; constructor <;> linarith

variable {a : ℝ → ℝ}

/-- The integrand of the meridional reparametrization: `√(1 + a) - 1`. -/
def zg (a : ℝ → ℝ) (s : ℝ) : ℝ := √(1 + a s) - 1

/-- `J(u) = ∫₀ᵘ (√(1 + a) - 1)`. -/
def zJ (a : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, zg a s

/-- The new isothermal coordinate `U = u + J(u)`, with `U' = √(1 + a)`. -/
def zU (a : ℝ → ℝ) (u : ℝ) : ℝ := u + zJ a u

/-- The new colatitude `Ψ = F ∘ U`. -/
def zPsi (a : ℝ → ℝ) (u : ℝ) : ℝ := merF (zU a u)

/-- The conformal factor `λ = log cosh U - log cosh u`. -/
def zLam (a : ℝ → ℝ) (u : ℝ) : ℝ := log (cosh (zU a u)) - log (cosh u)

/-- The meridional field `X = (Ψ - θ) e_θ` at `θ = F(u)`. -/
def zX (a : ℝ → ℝ) (u φ : ℝ) : V3 := (zPsi a u - merF u) • eθ (merF u) φ

lemma continuous_zg (ha : Continuous a) : Continuous (zg a) :=
  (continuous_const.add ha).sqrt.sub continuous_const

lemma hasDerivAt_zU (ha : Continuous a) (u : ℝ) : HasDerivAt (zU a) (√(1 + a u)) u := by
  have h := ((continuous_zg ha).integral_hasStrictDerivAt 0 u).hasDerivAt
  have h2 : HasDerivAt (fun x => x + ∫ s in (0 : ℝ)..x, zg a s) (1 + zg a u) u :=
    (hasDerivAt_id' u).add h
  exact h2.congr_deriv (by simp [zg])

lemma continuous_zU (ha : Continuous a) : Continuous (zU a) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_zU ha u).continuousAt

lemma zU_strictMono (ha : Continuous a) (hpos : ∀ s, 0 < 1 + a s) : StrictMono (zU a) :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_zU ha x).deriv]; exact Real.sqrt_pos.2 (hpos x)

/-- **`Ψ` is a strictly increasing map of the meridian into `(0, π)`.** -/
theorem zPsi_strictMono (ha : Continuous a) (hpos : ∀ s, 0 < 1 + a s) :
    StrictMono (zPsi a) ∧ ∀ u, zPsi a u ∈ Ioo 0 π :=
  ⟨merF_strictMono.comp (zU_strictMono ha hpos), fun _ => ⟨merF_pos _, merF_lt_pi _⟩⟩

lemma abs_zg_le (hpos : ∀ s, 0 < 1 + a s) (s : ℝ) : |zg a s| ≤ |a s| := by
  unfold zg
  have hr := Real.sqrt_nonneg (1 + a s)
  have hr2 : √(1 + a s) ^ 2 = 1 + a s := Real.sq_sqrt (hpos s).le
  calc |√(1 + a s) - 1| = |√(1 + a s) - 1| * 1 := (mul_one _).symm
    _ ≤ |√(1 + a s) - 1| * (√(1 + a s) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |√(1 + a s) ^ 2 - 1| := by
      rw [show √(1 + a s) ^ 2 - 1 = (√(1 + a s) - 1) * (√(1 + a s) + 1) by ring, abs_mul,
        abs_of_pos (by linarith : (0 : ℝ) < √(1 + a s) + 1)]
    _ = |a s| := by rw [hr2, add_sub_cancel_left]

/-- `‖J‖_∞ ≤ R sup|a|` for a perturbation supported in `[-R, R]`. -/
lemma abs_zJ_le (ha : Continuous a) (hpos : ∀ s, 0 < 1 + a s) {M R : ℝ} (hM : ∀ s, |a s| ≤ M)
    (hR : 0 ≤ R) (hsupp : ∀ s, R ≤ |s| → a s = 0) (u : ℝ) : |zJ a u| ≤ M * R := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hint : ∀ x y : ℝ, IntervalIntegrable (zg a) volume x y :=
    fun x y => (continuous_zg ha).intervalIntegrable x y
  have hle : ∀ v, |v| ≤ R → |zJ a v| ≤ M * R := fun v hv => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := v) (C := M)
      (f := zg a) (fun x _ => by rw [Real.norm_eq_abs]; exact (abs_zg_le hpos x).trans (hM x))
    rw [Real.norm_eq_abs, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv hM0)
  have hfar : ∀ c, (∀ x ∈ uIcc c u, R ≤ |x|) → zJ a u = zJ a c := fun c hc => by
    unfold zJ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 c) (hint c u),
      intervalIntegral.integral_congr (a := c) (b := u) (g := fun _ => (0 : ℝ))
        (fun x hx => by simp [zg, hsupp x (hc x hx)]), intervalIntegral.integral_zero, add_zero]
  rcases le_or_gt |u| R with hu | hu
  · exact hle u hu
  · rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0] at hu
      rw [hfar R fun x hx => by
        rw [uIcc_of_le hu.le] at hx
        rw [abs_of_nonneg (hR.trans hx.1)]; exact hx.1]
      exact hle R (by rw [abs_of_nonneg hR])
    · rw [abs_of_neg h0] at hu
      rw [hfar (-R) fun x hx => by
        rw [uIcc_of_ge (by linarith)] at hx
        rw [abs_of_nonpos (hx.2.trans (by linarith))]; linarith [hx.2]]
      exact hle (-R) (by rw [abs_neg, abs_of_nonneg hR])

lemma vlen_eθ (θ φ : ℝ) : vlen (eθ θ φ) = 1 := by
  unfold vlen; rw [eθ_dot_self, Real.sqrt_one]

/-- **Zonal uniformization.** For every continuous `a` with `1 + a > 0`, the zonal metric
`h = (1 + a(u)) sin²θ du² + sin²θ dφ²` (`θ = F(u)`), i.e. `h = (1 + a) dθ² + sin²θ dφ²`, equals
`e^{2λ}(exp X)^*γ` exactly: the map `(u, φ) ↦ exp_{n(F u, φ)}(X(u, φ)) = n(Ψ(u), φ)` has
`e^{2λ}|∂_u|² = (1 + a) sin²θ`, `e^{2λ}|∂_φ|² = sin²θ`, `⟨∂_u, ∂_φ⟩ = 0`. No smallness of `a`. -/
theorem zonal_uniformization (ha : Continuous a) (hpos : ∀ s, 0 < 1 + a s) (u φ : ℝ) :
    expS (nVec (merF u) φ) (zX a u φ) = nVec (zPsi a u) φ ∧
    ∃ Pu Pφ : V3,
      HasDerivAt (fun s => nVec (zPsi a s) φ) Pu u ∧
      HasDerivAt (fun t => nVec (zPsi a u) t) Pφ φ ∧
      exp (2 * zLam a u) * (Pu ⬝ᵥ Pu) = (1 + a u) * sin (merF u) ^ 2 ∧
      exp (2 * zLam a u) * (Pφ ⬝ᵥ Pφ) = sin (merF u) ^ 2 ∧
      Pu ⬝ᵥ Pφ = 0 := by
  refine ⟨by rw [zX, expS_meridian, add_sub_cancel], ?_⟩
  have hΨ : HasDerivAt (zPsi a) ((cosh (zU a u))⁻¹ * √(1 + a u)) u :=
    (hasDerivAt_merF (zU a u)).comp u (hasDerivAt_zU ha u)
  have hA := cosh_pos (zU a u)
  have hB := cosh_pos u
  have hE : exp (2 * zLam a u) = (cosh (zU a u) / cosh u) ^ 2 := by
    rw [two_mul, Real.exp_add, zLam, Real.exp_sub, Real.exp_log hA, Real.exp_log hB, sq]
  have hs : √(1 + a u) * √(1 + a u) = 1 + a u := Real.mul_self_sqrt (hpos u).le
  have hsinΨ : sin (zPsi a u) = (cosh (zU a u))⁻¹ := sin_merF _
  refine ⟨((cosh (zU a u))⁻¹ * √(1 + a u)) • eθ (zPsi a u) φ, sin (zPsi a u) • eφ (zPsi a u) φ,
    (hasDerivAt_nVec_θ (zPsi a u) φ).scomp u hΨ, hasDerivAt_nVec_φ (zPsi a u) φ, ?_, ?_, ?_⟩
  · rw [hE, smul_dotProduct, dotProduct_smul, eθ_dot_self, sin_merF, smul_eq_mul, smul_eq_mul]
    calc (cosh (zU a u) / cosh u) ^ 2 * ((cosh (zU a u))⁻¹ * √(1 + a u) *
          ((cosh (zU a u))⁻¹ * √(1 + a u) * 1))
        = (cosh (zU a u) / cosh u) ^ 2 * ((cosh (zU a u))⁻¹) ^ 2 *
          (√(1 + a u) * √(1 + a u)) := by ring
      _ = (1 + a u) * (cosh u)⁻¹ ^ 2 := by rw [hs]; field_simp
  · rw [hE, smul_dotProduct, dotProduct_smul, eφ_dot_self, sin_merF, smul_eq_mul, smul_eq_mul,
      hsinΨ]
    field_simp
  · rw [smul_dotProduct, dotProduct_smul, eθ_dot_eφ, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero]

/-- **Linear bounds** for a perturbation `|a| ≤ M` supported in `[-R, R]`:
`|λ|, |Ψ - θ|, |X| ≤ R M`; and `Ψ` maps the meridian onto `(0, π)`. -/
theorem zonal_bounds (ha : Continuous a) (hpos : ∀ s, 0 < 1 + a s) {M R : ℝ}
    (hM : ∀ s, |a s| ≤ M) (hR : 0 ≤ R) (hsupp : ∀ s, R ≤ |s| → a s = 0) :
    (∀ u φ, |zLam a u| ≤ M * R ∧ |zPsi a u - merF u| ≤ M * R ∧ vlen (zX a u φ) ≤ M * R) ∧
    ∀ θ ∈ Ioo 0 π, ∃ u, zPsi a u = θ := by
  have hJ := abs_zJ_le ha hpos hM hR hsupp
  refine ⟨fun u φ => ⟨?_, ?_, ?_⟩, fun θ hθ => ?_⟩
  · exact (abs_log_cosh_sub u (zJ a u)).trans (hJ u)
  · have := abs_merF_sub (zU a u) u
    rw [zU, add_sub_cancel_left] at this
    exact this.trans (hJ u)
  · rw [zX, vlen_smul, vlen_eθ, mul_one]
    have := abs_merF_sub (zU a u) u
    rw [zU, add_sub_cancel_left] at this
    exact this.trans (hJ u)
  · set y := log (tan (θ / 2))
    have hMR : 0 ≤ M * R := mul_nonneg (le_trans (abs_nonneg _) (hM 0)) hR
    have h1 : zU a (y - M * R) ≤ y := by
      unfold zU; linarith [(abs_le.1 (hJ (y - M * R))).2]
    have h2 : y ≤ zU a (y + M * R) := by
      unfold zU; linarith [(abs_le.1 (hJ (y + M * R))).1]
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (by linarith : y - M * R ≤ y + M * R)
      (continuous_zU ha).continuousOn ⟨h1, h2⟩
    exact ⟨u, by rw [zPsi, hu, merF_logTan hθ]⟩

/-- The tent perturbation `a = ε max(0, 1 - |u|)`. -/
def tentA (ε s : ℝ) : ℝ := ε * max 0 (1 - |s|)

/-- **Witness.** For every amplitude `ε > 0` (no smallness), the tent metric
`(1 + ε max(0, 1 - |u|)) dθ² + sin²θ dφ²` satisfies the hypotheses of `zonal_uniformization`
and `zonal_bounds` (`M = ε`, `R = 1`), differs from `γ` (`a(0) = ε`), and its uniformization is
nontrivial: `λ(1) > 0`, `Ψ(1) > F(1)`, `X(1, 0) ≠ 0`. -/
theorem zonal_witness {ε : ℝ} (hε : 0 < ε) :
    Continuous (tentA ε) ∧ (∀ s, 0 < 1 + tentA ε s) ∧ (∀ s, |tentA ε s| ≤ ε) ∧
    (∀ s, 1 ≤ |s| → tentA ε s = 0) ∧ tentA ε 0 = ε ∧
    0 < zLam (tentA ε) 1 ∧ merF 1 < zPsi (tentA ε) 1 ∧ zX (tentA ε) 1 0 ≠ 0 := by
  have hcont : Continuous (tentA ε) :=
    continuous_const.mul (continuous_const.max (continuous_const.sub continuous_abs))
  have hnn : ∀ s, 0 ≤ tentA ε s := fun s => mul_nonneg hε.le (le_max_left _ _)
  have hpos : ∀ s, 0 < 1 + tentA ε s := fun s => by linarith [hnn s]
  have hJ : 0 < zJ (tentA ε) 1 := by
    unfold zJ
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_zg hcont).intervalIntegrable 0 1) (fun x hx => ?_) zero_lt_one
    have hta : 0 < tentA ε x := by
      unfold tentA
      rw [abs_of_pos hx.1]
      exact mul_pos hε (lt_max_of_lt_right (by linarith [hx.2]))
    unfold zg
    rw [sub_pos, Real.lt_sqrt zero_le_one]
    linarith
  have hU : 1 < zU (tentA ε) 1 := by unfold zU; linarith
  have hΨ : merF 1 < zPsi (tentA ε) 1 := merF_strictMono hU
  refine ⟨hcont, hpos, fun s => ?_, fun s hs => ?_, by simp [tentA], ?_, hΨ, ?_⟩
  · rw [abs_of_nonneg (hnn s)]
    unfold tentA
    exact mul_le_of_le_one_right hε.le (max_le zero_le_one (by linarith [abs_nonneg s]))
  · unfold tentA
    rw [max_eq_left (by linarith), mul_zero]
  · unfold zLam
    rw [sub_pos]
    exact log_lt_log (cosh_pos _) (cosh_lt_cosh.2 (by
      rw [abs_one, abs_of_pos (by linarith)]; exact hU))
  · unfold zX
    refine smul_ne_zero (sub_ne_zero.2 hΨ.ne') fun h => ?_
    have := eθ_dot_self (merF 1) 0
    rw [h, dotProduct_zero] at this
    exact zero_ne_one this

end

end NullPenrose.Potential
