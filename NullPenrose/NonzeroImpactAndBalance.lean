module

public import NullPenrose.GeneralCoframeReduction
public import NullPenrose.SkyDivergence

/-!
# Nonzero impact and the cosmological balance

* **Far-end limits at arbitrary subcritical impact.** Along a comparison ray with `R(0) = a`,
  `s = travel(R(s))` (`travel_comp`), `R(s) - s → c` (`tendsto_R_sub`) and `l(s) → L`
  (`tendsto_lr`), so the intercept and the kernel length of the paper are the Schwarzschild
  `intercept a d`, `Lker a d`.
* **`eq:moment` for every impact `d ≥ 0`** (`BreakPath.moment`): for a one-break path (an arbitrary
  `C²` matrix field on `[0, T]` continued by the appended tail `s Id + A_∞`) and every sky vector `b`
  with `|b| = d`, `∫_0^∞ H₀ 𝒥E` (improper, with the break atom `H₀(T)(Id - E'(T⁻))`) equals
  `(𝒯 - Id)/L + c Id - A_∞`. Its complex-linear part gives the mean flux `H⁺ + u - c`
  (`mean_flux`), whose sky average vanishes for every `C¹` tangent field `b` (`sky_mean_flux`).
* **Row-primitive Green calculation at arbitrary impact** (`lem:transport` side, `prop:green`
  ingredients): `I_x`, `C_x = (𝒯_i - e_i)/L`, `V_x = f x - g I_x + (g l) C_x`; the identities
  `(V_x/g)' = (f/g²)(g x' - g' x + C_x)` (`hasDerivAt_Vx_div_g`), `(g x' - g' x + C_x)' =
  g(x'' - λ x)` (`hasDerivAt_fluxV`), `V_x'' + λ V_x = (f x')' + U x + d² k_a' I_x + K_a C_x`
  (`D2_Vx`), the endpoint values `V_x(0) = 0` (`Vx_zero`) and `V_x/g → 0` (`tendsto_Vx_div_g`),
  and the two-piece row-wedge integration by parts across the break with its atom
  (`wedge_two_piece`).
* **Transport algebra.** `eq:rho` for any coframe with symmetric `E'E⁻¹` and `E''E⁻¹` of trace
  `-2j` (`rho_identity`, `rho_transport`), the break jump `J(SE)J = S cof E = E h⁻¹ B*`
  (`transport_jump`), and the outer integration `eq:etaint` through the break (`etaint`).
* **`lem:balance` with a moving break** (`BalanceDatum.balance`, `balance_ge`): the moving-limit
  Leibniz rule and Stokes formula on `0 ≤ s ≤ T(θ, φ)` (`hasDerivAt_moving`, `moving_stokes`),
  `eq:movcurv` (`moving_curvature`), and `2𝓔 = 2𝓔_* + ν⟨u³ + 3∫_0^T((s + u)² - r²)⟩` with
  `2𝓔_*` as in `eq:flat` (tail cost `1/3` beyond the break); hence `2𝓔 ≥ 2𝓔_* + ν a∘³` under
  `r ≤ s + u` and `a∘² ≤ ⟨u²⟩`.
* **Hypothesized, not derived.** The differential geometry of `lem:eta` enters `BalanceDatum` only
  through its local coordinate consequences (`eq:gb` on each level and on the graph, `eq:cross`,
  the flux forms of `div_q w` and `div_γ Z`, `eq:dGamma`, `eq:graph`); the torsion step from
  `eq:etaint` to `eq:transport` and the final symmetrization `eq:greenresult` at `d > 0` are not
  formalized here.
* **Non-vacuity.** `balance_witness`: the Schwarzschild–AdS cone (`m = 1/2`, `ν = 1`) cut at the
  genuinely moving break `T(θ, φ) = 2 + cos θ / 2`, with `T(0, 0) = 5/2`, `T(π, 0) = 3/2`,
  `2𝓔_* = 0`, cosmological moment `1` and `2𝓔 = 1 = 2m`. `nonzero_impact_witness`: a ray with
  `a = 1`, `d = 1`, the non-adapted `b = (3/5, 4/5)` and a path whose shear derivative jumps at
  `T = 1`, instantiating `eq:moment`, `eq:Vx` and the row-primitive identities.
-/

@[expose] public section

namespace NullPenrose.NonzeroImpactAndBalance

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild

/-! ## 1. Far-end limits along a comparison ray of arbitrary subcritical impact -/

section RayLimits

variable {a d : ℝ} {R : ℝ → ℝ}

/-- `l(s) = ∫_0^s f/g² dt`, realized as `lker(R(s))`. -/
def lr (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := lker a d (R s)

lemma hasDerivAt_travel_comp (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun t => travel a d (R t)) 1 s := by
  have h := hr.subcrit
  have h1 : HasDerivAt (fun t => travel a d (R t)) (1 / D a d (R s) * D a d (R s)) s :=
    (h.hasDerivAt_primitive h.continuousOn_invD' (hr.hge s hs)).comp s (hr.hderiv s hs)
  rwa [one_div_mul_cancel (hr.D_pos' hs).ne'] at h1

/-- Along a ray from the horizon, the affine parameter is the travel time: `s(R(s)) = s`. -/
theorem travel_comp (hr : IsRay a d R) (hR0 : R 0 = a) {s : ℝ} (hs : 0 ≤ s) :
    travel a d (R s) = s := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => travel a d (R t) - t) (f' := fun _ => (0:ℝ)) (a := 0) (b := s)
    (fun t ht => by
      rw [uIcc_of_le hs] at ht
      simpa using (hasDerivAt_travel_comp hr ht.1).fun_sub (hasDerivAt_id' t))
    intervalIntegrable_const
  have h0 : travel a d (R 0) = 0 := by rw [hR0]; simp [travel]
  simp only [intervalIntegral.integral_zero, h0] at hint
  linarith

lemma sqrtΔ_mul_le (hr : IsRay a d R) (hR0 : R 0 = a) {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (Δc a d) * s ≤ R s := by
  have h := hr.subcrit
  have h1 := h.travel_le (hr.hge s hs)
  rw [travel_comp hr hR0 hs] at h1
  have hΔ : 0 < Real.sqrt (Δc a d) := Real.sqrt_pos.2 h.Δpos
  rw [le_div_iff₀ hΔ] at h1
  linarith

lemma sqrtΔ_pos (hr : IsRay a d R) : 0 < Real.sqrt (Δc a d) :=
  Real.sqrt_pos.2 hr.subcrit.Δpos

lemma sqrtΔ_le_one : Real.sqrt (Δc a d) ≤ 1 := by
  rw [Real.sqrt_le_one]; exact Δc_le_one a d

/-- The linear lower bound `R(s) ≥ (√Δ_c/2)(s + a)`. -/
lemma R_ge_lin (hr : IsRay a d R) (hR0 : R 0 = a) {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (Δc a d) / 2 * (s + a) ≤ R s := by
  have h1 := sqrtΔ_mul_le hr hR0 hs
  have h2 := hr.hge s hs
  have h3 : Real.sqrt (Δc a d) ≤ 1 := sqrtΔ_le_one
  have h4 := sqrtΔ_pos hr
  nlinarith [hr.ha]

lemma tendsto_R_atTop (hr : IsRay a d R) (hR0 : R 0 = a) : Tendsto R atTop atTop := by
  have hlin : Tendsto (fun s => Real.sqrt (Δc a d) * s) atTop atTop :=
    tendsto_id.const_mul_atTop (sqrtΔ_pos hr)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact sqrtΔ_mul_le hr hR0 hs

/-- **The intercept is the far limit `c = lim (R - s)` (`eq:kernels`)**, for every subcritical
impact. -/
theorem tendsto_R_sub (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (fun s => R s - s) atTop (𝓝 (intercept a d)) := by
  have h := hr.subcrit
  have hlim : Tendsto (fun X => ∫ t in a..X, (1 / D a d t - 1)) atTop
      (𝓝 (∫ t in Ioi a, (1 / D a d t - 1))) :=
    intervalIntegral_tendsto_integral_Ioi a h.integrableOn_delay tendsto_id
  have hψ : Tendsto (fun X => X - travel a d X) atTop (𝓝 (intercept a d)) := by
    refine (hlim.const_sub a).congr' ?_
    filter_upwards [eventually_ge_atTop a] with X hX
    rw [intervalIntegral.integral_sub
      (h.intervalIntegrable_of h.continuousOn_invD' le_rfl hX) intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, travel]
    ring
  refine (hψ.comp (tendsto_R_atTop hr hR0)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  simp [Function.comp, travel_comp hr hR0 hs]

/-- `l' = f/g²` along the ray. -/
lemma hasDerivAt_lr (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (lr a d R) (f a (R s) / g a d (R s) ^ 2) s := by
  have h := hr.subcrit
  have h1 : HasDerivAt (lr a d R) (lDens a d (R s) * D a d (R s)) s :=
    (h.hasDerivAt_primitive h.continuousOn_lDens' (hr.hge s hs)).comp s (hr.hderiv s hs)
  convert h1 using 1
  have hD := hr.D_pos' hs
  have hR := hr.R_pos hs
  unfold lDens g
  field_simp

lemma lr_zero (hR0 : R 0 = a) : lr a d R 0 = 0 := by simp [lr, lker, hR0]

lemma lr_nonneg (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ lr a d R s :=
  hr.subcrit.lker_nonneg (hr.hge s hs)

lemma lr_le (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) : lr a d R s ≤ Lker a d :=
  hr.subcrit.lker_le_Lker (hr.hge s hs)

/-- **`L = l(∞)` (`eq:kernels`)** for every subcritical impact. -/
theorem tendsto_lr (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (lr a d R) atTop (𝓝 (Lker a d)) :=
  (intervalIntegral_tendsto_integral_Ioi a hr.subcrit.integrableOn_lDens tendsto_id).comp
    (tendsto_R_atTop hr hR0)

lemma continuousOn_R (hr : IsRay a d R) : ContinuousOn R (Ici 0) := fun s hs =>
  (hr.hderiv s hs).continuousAt.continuousWithinAt

lemma tendsto_inv_R (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (fun s => 1 / R s) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_R_atTop hr hR0)).congr fun s => ?_
  simp only [Function.comp_apply, one_div]

lemma tendsto_f (hr : IsRay a d R) (hR0 : R 0 = a) : Tendsto (fun s => f a (R s)) atTop (𝓝 1) := by
  have := ((tendsto_inv_R hr hR0).const_mul a).const_sub 1
  simp only [mul_zero, sub_zero] at this
  refine this.congr' (Eventually.of_forall fun s => ?_)
  unfold f; ring

lemma tendsto_D (hr : IsRay a d R) (hR0 : R 0 = a) : Tendsto (fun s => D a d (R s)) atTop (𝓝 1) := by
  have hQ : Tendsto (fun s => Q a d (R s)) atTop (𝓝 1) := by
    have h1 := (((tendsto_f hr hR0).mul_const (d ^ 2)).mul ((tendsto_inv_R hr hR0).pow 2)).const_sub 1
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
    refine h1.congr' (Eventually.of_forall fun s => ?_)
    unfold Q; ring
  have := (Real.continuous_sqrt.tendsto 1).comp hQ
  rw [Real.sqrt_one] at this
  exact this.congr fun s => rfl

/-- `s/R(s) → 1`. -/
lemma tendsto_s_div_R (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (fun s => s / R s) atTop (𝓝 1) := by
  have h := ((tendsto_R_sub hr hR0).mul (tendsto_inv_R hr hR0)).const_sub 1
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_R_atTop hr hR0).eventually (eventually_gt_atTop 0)] with s hs
  field_simp
  ring

/-- `R(D - 1) → 0`. -/
lemma tendsto_R_mul_D_sub (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (fun s => R s * (D a d (R s) - 1)) atTop (𝓝 0) := by
  have h := ((((tendsto_f hr hR0).mul_const (d ^ 2)).mul (tendsto_inv_R hr hR0)).div
    ((tendsto_D hr hR0).add_const 1) (by norm_num)).neg
  simp only [mul_zero, zero_div, neg_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have hR := hr.R_pos hs
  have hD := hr.D_pos' hs
  have hsq : D a d (R s) ^ 2 = Q a d (R s) := D_sq hr.ha hr.hd0 hr.hd (hr.hge s hs)
  have hne : D a d (R s) + 1 ≠ 0 := by linarith
  have hR' : R s ≠ 0 := hR.ne'
  unfold Q at hsq
  have hsq2 : D a d (R s) ^ 2 * R s ^ 2 = R s ^ 2 - f a (R s) * d ^ 2 := by
    rw [hsq]; field_simp
  simp only [Pi.div_apply]
  rw [neg_eq_iff_eq_neg, div_eq_iff hne]
  field_simp
  linear_combination hsq2

/-- `k_a s → 0`, in the strong form `k_a(R(s)) · s → 0`. -/
lemma tendsto_k_mul_s (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (fun s => k a (R s) * s) atTop (𝓝 0) := by
  have h := ((tendsto_s_div_R hr hR0).mul ((tendsto_inv_R hr hR0).pow 2)).const_mul a
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have hR := hr.R_pos hs
  unfold k; field_simp

lemma tendsto_k (hr : IsRay a d R) (hR0 : R 0 = a) : Tendsto (fun s => k a (R s)) atTop (𝓝 0) := by
  have h := ((tendsto_inv_R hr hR0).pow 3).const_mul a
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  unfold k; field_simp

/-- `f s/g → 1`. -/
lemma tendsto_f_s_div_g (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (fun s => f a (R s) * s / g a d (R s)) atTop (𝓝 1) := by
  have h := ((tendsto_f hr hR0).mul (tendsto_s_div_R hr hR0)).div (tendsto_D hr hR0) one_ne_zero
  simp only [mul_one, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have hR := hr.R_pos hs
  have hD := hr.D_pos' hs
  simp only [Pi.div_apply]
  unfold g; field_simp

lemma tendsto_f_div_g (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (fun s => f a (R s) / g a d (R s)) atTop (𝓝 0) := by
  have h := ((tendsto_f hr hR0).mul (tendsto_inv_R hr hR0)).div (tendsto_D hr hR0) one_ne_zero
  simp only [mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have hR := hr.R_pos hs
  have hD := hr.D_pos' hs
  simp only [Pi.div_apply]
  unfold g; field_simp

/-- `g - g' s → c`. -/
lemma tendsto_g_sub (hr : IsRay a d R) (hR0 : R 0 = a) :
    Tendsto (fun s => g a d (R s) - (1 - k a (R s) * d ^ 2 / 2) * s) atTop
      (𝓝 (intercept a d)) := by
  have h := ((tendsto_R_sub hr hR0).add (tendsto_R_mul_D_sub hr hR0)).add
    ((tendsto_k_mul_s hr hR0).mul_const (d ^ 2 / 2))
  simp only [add_zero, zero_mul] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  unfold g; ring

end RayLimits

/-! ## 2. `eq:moment` for every subcritical impact, with the break atom -/

section Moment

open NullPenrose.Matrix2x2 NullPenrose.GeneralCoframeReduction

variable {a d : ℝ} {R : ℝ → ℝ}

/-- The harmonic ramp `H₀ = g l/L` (`eq:ramp`) along a ray of arbitrary impact. -/
def H0 (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := g a d (R s) * lr a d R s / Lker a d

/-- `H₀' = (g' l + f/g)/L`. -/
def H0d (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((1 - k a (R s) * d ^ 2 / 2) * lr a d R s + f a (R s) / g a d (R s)) / Lker a d

/-- `H₀'' = (λ g l + k_a)/L`. -/
def H0dd (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ :=
  (lam a d (R s) * (g a d (R s) * lr a d R s) + k a (R s)) / Lker a d

lemma hasDerivAt_H0 (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (H0 a d R) (H0d a d R s) s :=
  (hasDerivAt_gl hr hs (hasDerivAt_lr hr hs)).div_const _

lemma hasDerivAt_H0d (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (H0d a d R) (H0dd a d R s) s :=
  (hasDerivAt_glp hr hs (hasDerivAt_lr hr hs)).div_const _

lemma H0_zero (hR0 : R 0 = a) : H0 a d R 0 = 0 := by simp [H0, lr_zero hR0]

lemma f_self {a : ℝ} (ha : 0 < a) : f a a = 0 := by simp [f, div_self ha.ne']

lemma H0d_zero (hr : IsRay a d R) (hR0 : R 0 = a) : H0d a d R 0 = 0 := by
  simp [H0d, lr_zero hR0, hR0, f_self hr.ha]

lemma continuousOn_H0 (hr : IsRay a d R) : ContinuousOn (H0 a d R) (Ici 0) := fun _ hs =>
  (hasDerivAt_H0 hr hs).continuousAt.continuousWithinAt

lemma continuousOn_H0d (hr : IsRay a d R) : ContinuousOn (H0d a d R) (Ici 0) := fun _ hs =>
  (hasDerivAt_H0d hr hs).continuousAt.continuousWithinAt

lemma H0_nonneg (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ H0 a d R s := by
  have := hr.subcrit.Lker_pos
  have := lr_nonneg hr hs
  have : 0 ≤ g a d (R s) := (mul_pos (hr.R_pos hs) (hr.D_pos' hs)).le
  unfold H0; positivity

lemma H0_le_R (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) : H0 a d R s ≤ R s := by
  have hL := hr.subcrit.Lker_pos
  have hl0 := lr_nonneg hr hs
  have hl := lr_le hr hs
  have hR := hr.R_pos hs
  have hD1 := D_le_one (d := d) hr.ha (hr.hge s hs)
  have hD0 := hr.D_pos' hs
  unfold H0 g
  rw [div_le_iff₀ hL]
  calc R s * D a d (R s) * lr a d R s ≤ R s * 1 * Lker a d := by gcongr
    _ = R s * Lker a d := by ring

lemma bb_apply (b : Fin 2 → ℝ) (i j : Fin 2) : bb b i j = b i * b j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma Lamb_apply (a R : ℝ) (b : Fin 2 → ℝ) (i j : Fin 2) :
    Lamb a R b i j =
      3 * a / (2 * R ^ 5) * ((b 0 ^ 2 + b 1 ^ 2) * (1 : M2) i j - 2 * (b i * b j)) := by
  simp [Lamb, Matrix.smul_apply, Matrix.sub_apply, bb_apply]

lemma Kmat_apply (a d R l : ℝ) (b : Fin 2 → ℝ) (i j : Fin 2) :
    Kmat a d R l b i j = (k a R - d ^ 2 * kpr a d R * l) * (1 : M2) i j +
      kpr a d R * l * (b i * b j) := by
  simp [Kmat, Matrix.smul_apply, Matrix.add_apply, bb_apply]

lemma mul_apply2 (M N : M2) (i j : Fin 2) : (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The kernel identity along the ray**: `H₀'' Id + H₀ Λ_b = 𝒦/L` for every `b` with
`|b| = d`. -/
lemma kernel_ray (hr : IsRay a d R) {b : Fin 2 → ℝ} (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) {s : ℝ}
    (hs : 0 ≤ s) :
    H0dd a d R s • (1 : M2) + H0 a d R s • Lamb a (R s) b =
      (1 / Lker a d) • Kmat a d (R s) (lr a d R s) b := by
  rw [← kernel_matrix_identity a d (R s) (lr a d R s) b hb (hr.R_pos hs).ne']
  ext i j
  simp only [H0dd, H0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma kernel_ray_apply (hr : IsRay a d R) {b : Fin 2 → ℝ} (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2)
    {s : ℝ} (hs : 0 ≤ s) (E : M2) (i j : Fin 2) :
    H0dd a d R s * E i j + H0 a d R s * (Lamb a (R s) b * E) i j =
      1 / Lker a d * (Kmat a d (R s) (lr a d R s) b * E) i j := by
  have h := congrArg (fun M => (M * E) i j) (kernel_ray hr hb hs)
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] at h
  exact h

/-- Entrywise interval integral of a matrix path. -/
def mInt (F : ℝ → M2) (t₀ t₁ : ℝ) : M2 := Matrix.of fun i j => ∫ s in t₀..t₁, F s i j

/-- Entrywise improper integral `∫_t^∞` of a matrix path. -/
def mIoi (F : ℝ → M2) (t : ℝ) : M2 := Matrix.of fun i j => ∫ s in Ioi t, F s i j

/-- A **one-break matrix path** (`def:class`, `(D1)`–`(D2)`): `C²` on `[0, T]` up to the
break, continuous at `T`, and linear `E = s Id + A_∞` on `[T, ∞)`. The one-sided derivatives
`E'(T⁻) = E₁(T)` and `E'(T⁺) = Id` may differ: `[E'](T) = Id - E₁(T)` is the break atom. -/
structure BreakPath where
  T : ℝ
  hT : 0 < T
  A : M2
  E : ℝ → M2
  E₁ : ℝ → M2
  E₂ : ℝ → M2
  hE : ∀ s ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => E t i j) (E₁ s i j) s
  hEc : ∀ i j, ContinuousOn (fun t => E t i j) (Icc 0 T)
  hE₁ : ∀ s ∈ Ioo 0 T, ∀ i j, HasDerivAt (fun t => E₁ t i j) (E₂ s i j) s
  hE₁c : ∀ i j, ContinuousOn (fun t => E₁ t i j) (Icc 0 T)
  hE₂c : ∀ i j, ContinuousOn (fun t => E₂ t i j) (Icc 0 T)
  htail : ∀ s, T ≤ s → E s = s • (1 : M2) + A

namespace BreakPath

variable (P : BreakPath)

lemma tail_apply {s : ℝ} (hs : P.T ≤ s) (i j : Fin 2) :
    P.E s i j = s * (1 : M2) i j + P.A i j := by
  rw [P.htail s hs]; simp

lemma continuousOn_E (i j : Fin 2) : ContinuousOn (fun t => P.E t i j) (Ici 0) := by
  have h2 : ContinuousOn (fun t => P.E t i j) (Ici P.T) :=
    ((continuous_id.mul continuous_const).add continuous_const).continuousOn.congr
      fun s hs => P.tail_apply hs i j
  have := (P.hEc i j).union_of_isClosed h2 isClosed_Icc isClosed_Ici
  rwa [Icc_union_Ici_eq_Ici P.hT.le] at this

/-- The crude entry bound `|A₁₁| + |A₁₂| + |A₂₁| + |A₂₂|`. -/
def nA : ℝ := |P.A 0 0| + |P.A 0 1| + |P.A 1 0| + |P.A 1 1|

lemma nA_nonneg : 0 ≤ P.nA := by unfold nA; positivity

lemma abs_A_le (i j : Fin 2) : |P.A i j| ≤ P.nA := by
  unfold nA
  fin_cases i <;> fin_cases j <;> simp <;> linarith [abs_nonneg (P.A 0 0),
    abs_nonneg (P.A 0 1), abs_nonneg (P.A 1 0), abs_nonneg (P.A 1 1)]

lemma abs_tail_le {s : ℝ} (hs : P.T ≤ s) (i j : Fin 2) : |P.E s i j| ≤ s + P.nA := by
  have hs0 : 0 ≤ s := le_trans P.hT.le hs
  rw [P.tail_apply hs]
  have h1 : |(1 : M2) i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp
  calc |s * (1 : M2) i j + P.A i j| ≤ |s * (1 : M2) i j| + |P.A i j| := abs_add_le _ _
    _ ≤ s * 1 + P.nA := by
        rw [abs_mul, abs_of_nonneg hs0]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hs0) (P.abs_A_le i j)
    _ = s + P.nA := by ring

end BreakPath

/-! ### Decay bounds and integrability on the tail -/

lemma inv_R_le (hr : IsRay a d R) (hR0 : R 0 = a) {s : ℝ} (hs : 0 ≤ s) :
    1 / R s ≤ 2 / Real.sqrt (Δc a d) * (1 / (s + a)) := by
  have h1 := R_ge_lin hr hR0 hs
  have hΔ := sqrtΔ_pos hr
  have hsa : 0 < s + a := by linarith [hr.ha]
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (hr.R_pos hs) (by positivity)]
  nlinarith

lemma lin_le_R (hr : IsRay a d R) (hR0 : R 0 = a) {B : ℝ} (hB : 0 ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    s + B ≤ (1 / Real.sqrt (Δc a d) + B / a) * R s := by
  have h1 := sqrtΔ_mul_le hr hR0 hs
  have h2 := hr.hge s hs
  have hΔ := sqrtΔ_pos hr
  have ha := hr.ha
  have e1 : s ≤ 1 / Real.sqrt (Δc a d) * R s := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hΔ]; linarith
  have e2 : B ≤ B / a * R s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
  linarith

/-- The majorant `K (s + B)/R³ ≤ C/(s + a)²`. -/
lemma le_R3_majorant (hr : IsRay a d R) (hR0 : R 0 = a) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    {s : ℝ} (hs : 0 ≤ s) :
    K * (s + B) / R s ^ 3 ≤
      K * (1 / Real.sqrt (Δc a d) + B / a) * (2 / Real.sqrt (Δc a d)) ^ 2 * (1 / (s + a) ^ 2) := by
  have hR := hr.R_pos hs
  have hlin := lin_le_R hr hR0 hB hs
  have hinv := inv_R_le hr hR0 hs
  have hC : 0 ≤ 1 / Real.sqrt (Δc a d) + B / a := by
    have := sqrtΔ_pos hr; have := hr.ha; positivity
  have hinv0 : 0 ≤ 1 / R s := by positivity
  calc K * (s + B) / R s ^ 3 ≤ K * ((1 / Real.sqrt (Δc a d) + B / a) * R s) / R s ^ 3 := by
        gcongr
    _ = K * (1 / Real.sqrt (Δc a d) + B / a) * (1 / R s) ^ 2 := by field_simp
    _ ≤ K * (1 / Real.sqrt (Δc a d) + B / a) * (2 / Real.sqrt (Δc a d) * (1 / (s + a))) ^ 2 := by
        gcongr
    _ = _ := by rw [mul_pow, one_div_pow]; ring

lemma integrableOn_of_le_R3 (hr : IsRay a d R) (hR0 : R 0 = a) {φ : ℝ → ℝ} {t K B : ℝ}
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hB : 0 ≤ B) (hc : ContinuousOn φ (Ioi t))
    (hbd : ∀ s ∈ Ioi t, |φ s| ≤ K * (s + B) / R s ^ 3) : IntegrableOn φ (Ioi t) := by
  have hint := ((PerRayDerivations.integrableOn_inv_sq hr.ha).mono_set
    (Ioi_subset_Ioi ht)).const_mul
    (K * (1 / Real.sqrt (Δc a d) + B / a) * (2 / Real.sqrt (Δc a d)) ^ 2)
  refine hint.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 ≤ s := le_trans ht (le_of_lt hs)
  rw [Real.norm_eq_abs]
  exact le_trans (hbd s hs) (le_R3_majorant hr hR0 hK hB hs0)

lemma abs_b_le {b : Fin 2 → ℝ} (hd0 : 0 ≤ d) (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) (i : Fin 2) :
    |b i| ≤ d := by
  have h : b i ^ 2 ≤ d ^ 2 := by
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
  have := sq_le_sq.mp h
  rwa [abs_of_nonneg hd0] at this

lemma abs_one_apply_le (i j : Fin 2) : |(1 : M2) i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp

lemma abs_Lamb_le {b : Fin 2 → ℝ} (hd0 : 0 ≤ d) (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) {Rv : ℝ}
    (ha : 0 < a) (hR : 0 < Rv) (i j : Fin 2) :
    |Lamb a Rv b i j| ≤ 9 * a * d ^ 2 / (2 * Rv ^ 5) := by
  rw [Lamb_apply, ← hb, abs_mul, abs_of_pos (by positivity : 0 < 3 * a / (2 * Rv ^ 5))]
  have h1 := abs_one_apply_le i j
  have hi := abs_b_le hd0 hb i
  have hj := abs_b_le hd0 hb j
  have h2 : |d ^ 2 * (1 : M2) i j - 2 * (b i * b j)| ≤ 3 * d ^ 2 := by
    calc |d ^ 2 * (1 : M2) i j - 2 * (b i * b j)| ≤ |d ^ 2 * (1 : M2) i j| + |2 * (b i * b j)| :=
          abs_sub _ _
      _ = d ^ 2 * |(1 : M2) i j| + 2 * (|b i| * |b j|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg d), abs_two]
      _ ≤ d ^ 2 * 1 + 2 * (d * d) := by
          gcongr
      _ = 3 * d ^ 2 := by ring
  calc 3 * a / (2 * Rv ^ 5) * |d ^ 2 * (1 : M2) i j - 2 * (b i * b j)|
      ≤ 3 * a / (2 * Rv ^ 5) * (3 * d ^ 2) := by gcongr
    _ = 9 * a * d ^ 2 / (2 * Rv ^ 5) := by ring

lemma abs_kpr_le (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) :
    |kpr a d (R s)| ≤ 3 / R s ^ 3 := by
  have hR := hr.R_pos hs
  have hD0 := hr.D_pos' hs
  have hD1 := D_le_one (d := d) hr.ha (hr.hge s hs)
  have haR := hr.hge s hs
  unfold kpr
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hR 4), abs_of_pos hD0,
    abs_of_neg (by norm_num : (-3 : ℝ) < 0), abs_of_pos hr.ha]
  rw [div_le_div_iff₀ (pow_pos hR 4) (pow_pos hR 3)]
  have : a * D a d (R s) ≤ R s * 1 := mul_le_mul haR hD1 hD0.le hR.le
  nlinarith [pow_pos hR 3]

lemma abs_Kmat_le (hr : IsRay a d R) {b : Fin 2 → ℝ} (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) {s : ℝ}
    (hs : 0 ≤ s) (i j : Fin 2) :
    |Kmat a d (R s) (lr a d R s) b i j| ≤ (a + 6 * d ^ 2 * Lker a d) / R s ^ 3 := by
  have hR := hr.R_pos hs
  have hkp := abs_kpr_le hr hs
  have hl0 := lr_nonneg hr hs
  have hl := lr_le hr hs
  have hi := abs_b_le hr.hd0 hb i
  have hj := abs_b_le hr.hd0 hb j
  have h1 := abs_one_apply_le i j
  have hk : |k a (R s)| = a / R s ^ 3 := by unfold k; rw [abs_of_pos (by have := hr.ha; positivity)]
  rw [Kmat_apply]
  have hbij : |b i * b j| ≤ d ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hi hj (abs_nonneg _) hr.hd0
  calc |(k a (R s) - d ^ 2 * kpr a d (R s) * lr a d R s) * (1 : M2) i j +
        kpr a d (R s) * lr a d R s * (b i * b j)|
      ≤ (|k a (R s)| + d ^ 2 * |kpr a d (R s)| * lr a d R s) * 1 +
          |kpr a d (R s)| * lr a d R s * d ^ 2 := by
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · rw [abs_mul]
          refine mul_le_mul (le_trans (abs_sub _ _) ?_) h1 (abs_nonneg _) (by positivity)
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg d), abs_of_nonneg hl0]
        · rw [abs_mul, abs_mul, abs_of_nonneg hl0]
          exact mul_le_mul_of_nonneg_left hbij (by positivity)
    _ ≤ (a / R s ^ 3 + d ^ 2 * (3 / R s ^ 3) * Lker a d) * 1 +
          3 / R s ^ 3 * Lker a d * d ^ 2 := by
        rw [hk]; gcongr
    _ = (a + 6 * d ^ 2 * Lker a d) / R s ^ 3 := by field_simp; ring

lemma abs_mul_apply_le {M N : M2} {c e : ℝ} (hM : ∀ i j, |M i j| ≤ c) (hN : ∀ i j, |N i j| ≤ e)
    (i j : Fin 2) : |(M * N) i j| ≤ 2 * c * e := by
  have hc : 0 ≤ c := le_trans (abs_nonneg _) (hM 0 0)
  rw [mul_apply2]
  calc |M i 0 * N 0 j + M i 1 * N 1 j| ≤ |M i 0| * |N 0 j| + |M i 1| * |N 1 j| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ c * e + c * e := by gcongr <;> first | exact hM _ _ | exact hN _ _
    _ = 2 * c * e := by ring

lemma continuousOn_Lamb (hr : IsRay a d R) (b : Fin 2 → ℝ) (i j : Fin 2) :
    ContinuousOn (fun s => Lamb a (R s) b i j) (Ici 0) := by
  have h5 : ContinuousOn (fun s => 3 * a / (2 * R s ^ 5)) (Ici 0) :=
    continuousOn_const.div (continuousOn_const.mul ((continuousOn_R hr).pow 5))
      fun s hs => by have := hr.R_pos hs; positivity
  exact (h5.mul continuousOn_const).congr fun s _ => Lamb_apply a (R s) b i j

lemma continuousOn_Kmat (hr : IsRay a d R) (b : Fin 2 → ℝ) (i j : Fin 2) :
    ContinuousOn (fun s => Kmat a d (R s) (lr a d R s) b i j) (Ici 0) := by
  have hk : ContinuousOn (fun s => k a (R s)) (Ici 0) := fun s hs =>
    (hr.hasDerivAt_k hs).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun s => D a d (R s)) (Ici 0) := fun s hs =>
    (hr.hasDerivAt_D hs).continuousAt.continuousWithinAt
  have hkp : ContinuousOn (fun s => kpr a d (R s)) (Ici 0) :=
    (continuousOn_const.mul hD).div ((continuousOn_R hr).pow 4) fun s hs => by
      have := hr.R_pos hs; positivity
  have hl : ContinuousOn (lr a d R) (Ici 0) := fun s hs =>
    (hasDerivAt_lr hr hs).continuousAt.continuousWithinAt
  exact (((hk.sub ((continuousOn_const.mul hkp).mul hl)).mul continuousOn_const).add
    ((hkp.mul hl).mul continuousOn_const)).congr fun s _ => Kmat_apply a d (R s) _ b i j

/-! ### The moment identity -/

/-- The moment `𝒯 = ∫_0^∞ 𝒦 E` (`eq:M`). -/
def Tmom (a d : ℝ) (R : ℝ → ℝ) (b : Fin 2 → ℝ) (P : BreakPath) : M2 :=
  mIoi (fun s => Kmat a d (R s) (lr a d R s) b * P.E s) 0

namespace BreakPath

variable (P : BreakPath)

lemma continuousOn_mul {F : ℝ → M2}
    (hF : ∀ i j, ContinuousOn (fun s => F s i j) (Ici 0)) (i j : Fin 2) :
    ContinuousOn (fun s => (F s * P.E s) i j) (Ici 0) := by
  have h := ((hF i 0).mul (P.continuousOn_E 0 j)).add ((hF i 1).mul (P.continuousOn_E 1 j))
  exact h.congr fun s _ => mul_apply2 _ _ i j

lemma integrableOn_KE (hr : IsRay a d R) (hR0 : R 0 = a) {b : Fin 2 → ℝ}
    (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) (i j : Fin 2) :
    IntegrableOn (fun s => (Kmat a d (R s) (lr a d R s) b * P.E s) i j) (Ioi 0) := by
  have hc := P.continuousOn_mul (fun i j => continuousOn_Kmat hr b i j) i j
  have hL := hr.subcrit.Lker_pos
  have h1 : IntegrableOn (fun s => (Kmat a d (R s) (lr a d R s) b * P.E s) i j) (Ioc 0 P.T) :=
    (hc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun s => (Kmat a d (R s) (lr a d R s) b * P.E s) i j) (Ioi P.T) := by
    refine integrableOn_of_le_R3 hr hR0 (K := 2 * (a + 6 * d ^ 2 * Lker a d)) (B := P.nA)
      P.hT.le (by have := hr.ha; positivity) P.nA_nonneg
      (hc.mono fun s hs => le_trans P.hT.le (le_of_lt hs)) fun s hs => ?_
    have hs0 : 0 ≤ s := le_trans P.hT.le (le_of_lt hs)
    have := abs_mul_apply_le (fun i j => abs_Kmat_le hr hb hs0 i j)
      (fun i j => P.abs_tail_le (le_of_lt hs) i j) i j
    calc _ ≤ _ := this
      _ = 2 * (a + 6 * d ^ 2 * Lker a d) * (s + P.nA) / R s ^ 3 := by ring
  rw [← Ioc_union_Ioi_eq_Ioi P.hT.le]
  exact h1.union h2

lemma integrableOn_H0LE (hr : IsRay a d R) (hR0 : R 0 = a) {b : Fin 2 → ℝ}
    (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) (i j : Fin 2) :
    IntegrableOn (fun s => H0 a d R s * (Lamb a (R s) b * P.E s) i j) (Ioi P.T) := by
  have hc := (continuousOn_H0 hr).mul
    (P.continuousOn_mul (fun i j => continuousOn_Lamb hr b i j) i j)
  refine integrableOn_of_le_R3 hr hR0 (K := 9 * d ^ 2) (B := P.nA) P.hT.le (by positivity)
    P.nA_nonneg (hc.mono fun s hs => le_trans P.hT.le (le_of_lt hs)) fun s hs => ?_
  have hs0 : 0 ≤ s := le_trans P.hT.le (le_of_lt hs)
  have hR := hr.R_pos hs0
  have haR := hr.hge s hs0
  have hLE := abs_mul_apply_le (fun i j => abs_Lamb_le hr.hd0 hb hr.ha hR i j)
    (fun i j => P.abs_tail_le (le_of_lt hs) i j) i j
  have hH := H0_le_R hr hs0
  have hH0 := H0_nonneg hr hs0
  have hsB : 0 ≤ s + P.nA := by linarith [P.nA_nonneg]
  rw [abs_mul, abs_of_nonneg hH0]
  calc H0 a d R s * |(Lamb a (R s) b * P.E s) i j|
      ≤ R s * (2 * (9 * a * d ^ 2 / (2 * R s ^ 5)) * (s + P.nA)) :=
        mul_le_mul hH hLE (abs_nonneg _) hR.le
    _ = a / R s * (9 * d ^ 2 * (s + P.nA) / R s ^ 3) := by field_simp
    _ ≤ 1 * (9 * d ^ 2 * (s + P.nA) / R s ^ 3) := by
        gcongr
        rw [div_le_one hR]; exact haR
    _ = 9 * d ^ 2 * (s + P.nA) / R s ^ 3 := one_mul _

/-- The far boundary value of the integration by parts:
`H₀ Id - H₀'(S Id + A_∞) → (c - 1/L) Id - A_∞`. -/
lemma tendsto_far (hr : IsRay a d R) (hR0 : R 0 = a) (i j : Fin 2) :
    Tendsto (fun S => H0 a d R S * (1 : M2) i j - H0d a d R S * P.E S i j) atTop
      (𝓝 ((intercept a d - 1 / Lker a d) * (1 : M2) i j - P.A i j)) := by
  have hL := hr.subcrit.Lker_pos
  have hg' : Tendsto (fun S => 1 - k a (R S) * d ^ 2 / 2) atTop (𝓝 1) := by
    have := (((tendsto_k hr hR0).mul_const (d ^ 2)).div_const 2).const_sub 1
    simp only [zero_mul, zero_div, sub_zero] at this
    exact this
  have hE := (((((tendsto_lr hr hR0).mul (tendsto_g_sub hr hR0)).sub
    (tendsto_f_s_div_g hr hR0)).mul_const ((1 : M2) i j)).sub
    (((hg'.mul (tendsto_lr hr hR0)).add (tendsto_f_div_g hr hR0)).mul_const (P.A i j))).div_const
      (Lker a d)
  have e : ((Lker a d * intercept a d - 1) * (1 : M2) i j - (1 * Lker a d + 0) * P.A i j) /
      Lker a d = (intercept a d - 1 / Lker a d) * (1 : M2) i j - P.A i j := by
    field_simp; ring
  rw [e] at hE
  refine hE.congr' ?_
  filter_upwards [eventually_ge_atTop P.T] with S hS
  have hS0 : 0 ≤ S := le_trans P.hT.le hS
  have hg := mul_pos (hr.R_pos hS0) (hr.D_pos' hS0)
  rw [P.tail_apply hS]
  unfold H0 H0d
  simp only [g] at hg ⊢
  field_simp
  ring

/-- **`eq:moment` for every subcritical impact, entrywise.** Along a comparison ray from the
horizon (`R(0) = a`, so `L` and `c` are the Schwarzschild `Lker` and `intercept`), for every sky
vector `b` with `|b| = d` and every one-break path,
`∫_0^T H₀(E'' + Λ_b E) + ∫_T^∞ H₀ Λ_b E + H₀(T)[E'](T) = (𝒯 - Id)/L + c Id - A_∞`. -/
theorem moment_entry (hr : IsRay a d R) (hR0 : R 0 = a) {b : Fin 2 → ℝ}
    (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) (i j : Fin 2) :
    (∫ s in (0:ℝ)..P.T, H0 a d R s * (P.E₂ s i j + (Lamb a (R s) b * P.E s) i j)) +
      (∫ s in Ioi P.T, H0 a d R s * (Lamb a (R s) b * P.E s) i j) +
      H0 a d R P.T * ((1 : M2) i j - P.E₁ P.T i j) =
    1 / Lker a d * ((∫ s in Ioi (0:ℝ), (Kmat a d (R s) (lr a d R s) b * P.E s) i j) -
      (1 : M2) i j) + intercept a d * (1 : M2) i j - P.A i j := by
  have hL := hr.subcrit.Lker_pos
  have hT := P.hT
  have hKEi := P.integrableOn_KE hr hR0 hb i j
  have hHLi := P.integrableOn_H0LE hr hR0 hb i j
  have hKEc := P.continuousOn_mul (fun i j => continuousOn_Kmat hr b i j) i j
  have hLEc := P.continuousOn_mul (fun i j => continuousOn_Lamb hr b i j) i j
  have hIcc : Icc 0 P.T ⊆ Ici 0 := Icc_subset_Ici_self
  -- inner integration by parts on `[0, T]`
  have hin_c : ContinuousOn (fun s => H0 a d R s * P.E₁ s i j - H0d a d R s * P.E s i j)
      (Icc 0 P.T) :=
    (((continuousOn_H0 hr).mono hIcc).mul (P.hE₁c i j)).sub
      (((continuousOn_H0d hr).mono hIcc).mul (P.hEc i j))
  have hin_d : ∀ s ∈ Ioo 0 P.T,
      HasDerivAt (fun s => H0 a d R s * P.E₁ s i j - H0d a d R s * P.E s i j)
        (H0 a d R s * (P.E₂ s i j + (Lamb a (R s) b * P.E s) i j) -
          1 / Lker a d * (Kmat a d (R s) (lr a d R s) b * P.E s) i j) s := fun s hs => by
    have h := ((hasDerivAt_H0 hr hs.1.le).mul (P.hE₁ s hs i j)).fun_sub
      ((hasDerivAt_H0d hr hs.1.le).mul (P.hE s hs i j))
    convert h using 1
    linear_combination kernel_ray_apply hr hb hs.1.le (P.E s) i j
  have hin_split : IntervalIntegrable
      (fun s => H0 a d R s * (P.E₂ s i j + (Lamb a (R s) b * P.E s) i j)) volume 0 P.T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT.le]
    exact ((continuousOn_H0 hr).mono hIcc).mul ((P.hE₂c i j).add (hLEc.mono hIcc))
  have hKEin : IntervalIntegrable
      (fun s => 1 / Lker a d * (Kmat a d (R s) (lr a d R s) b * P.E s) i j) volume 0 P.T :=
    (GeneralCoframeReduction.intervalIntegrable_of_integrableOn hKEi le_rfl hT.le).const_mul _
  have hFTCin := integral_eq_sub_of_hasDerivAt_of_le hT.le hin_c hin_d (hin_split.sub hKEin)
  rw [intervalIntegral.integral_sub hin_split hKEin, intervalIntegral.integral_const_mul] at hFTCin
  simp only [H0_zero hR0, H0d_zero hr hR0, zero_mul, sub_zero] at hFTCin
  -- outer integration by parts on `[T, S]`
  have hout : ∀ S, P.T ≤ S →
      (∫ s in P.T..S, H0 a d R s * (Lamb a (R s) b * P.E s) i j) -
        1 / Lker a d * (∫ s in P.T..S, (Kmat a d (R s) (lr a d R s) b * P.E s) i j) =
      (H0 a d R S * (1 : M2) i j - H0d a d R S * P.E S i j) -
        (H0 a d R P.T * (1 : M2) i j - H0d a d R P.T * P.E P.T i j) := fun S hS => by
    have hsub : Icc P.T S ⊆ Ici 0 := fun t ht => le_trans hT.le ht.1
    have hc : ContinuousOn (fun s => H0 a d R s * (1 : M2) i j - H0d a d R s * P.E s i j)
        (Icc P.T S) :=
      (((continuousOn_H0 hr).mono hsub).mul continuousOn_const).sub
        (((continuousOn_H0d hr).mono hsub).mul ((P.continuousOn_E i j).mono hsub))
    have hd : ∀ s ∈ Ioo P.T S,
        HasDerivAt (fun s => H0 a d R s * (1 : M2) i j - H0d a d R s * P.E s i j)
          (H0 a d R s * (Lamb a (R s) b * P.E s) i j -
            1 / Lker a d * (Kmat a d (R s) (lr a d R s) b * P.E s) i j) s := fun s hs => by
      have hs0 : 0 ≤ s := le_trans hT.le hs.1.le
      have hEd : HasDerivAt (fun t => P.E t i j) ((1 : M2) i j) s := by
        have hlin : HasDerivAt (fun t => t * (1 : M2) i j + P.A i j) ((1 : M2) i j) s := by
          simpa using ((hasDerivAt_id' s).mul_const ((1 : M2) i j)).add_const (P.A i j)
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hs.1] with t ht
        exact P.tail_apply (le_of_lt ht) i j
      have h := ((hasDerivAt_H0 hr hs0).mul_const ((1 : M2) i j)).fun_sub
        ((hasDerivAt_H0d hr hs0).mul hEd)
      convert h using 1
      linear_combination kernel_ray_apply hr hb hs0 (P.E s) i j
    have hi1 : IntervalIntegrable (fun s => H0 a d R s * (Lamb a (R s) b * P.E s) i j)
        volume P.T S := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hS]
      exact hHLi.mono_set Ioc_subset_Ioi_self
    have hi2 : IntervalIntegrable (fun s => (Kmat a d (R s) (lr a d R s) b * P.E s) i j)
        volume P.T S :=
      GeneralCoframeReduction.intervalIntegrable_of_integrableOn hKEi hT.le hS
    have := integral_eq_sub_of_hasDerivAt_of_le hS hc hd (hi1.sub (hi2.const_mul _))
    rw [intervalIntegral.integral_sub hi1 (hi2.const_mul _),
      intervalIntegral.integral_const_mul] at this
    exact this
  -- pass to the limit `S → ∞`
  have hlimL := ((intervalIntegral_tendsto_integral_Ioi P.T hHLi tendsto_id).const_add
    (∫ s in (0:ℝ)..P.T, H0 a d R s * (P.E₂ s i j + (Lamb a (R s) b * P.E s) i j))).add_const
    (H0 a d R P.T * ((1 : M2) i j - P.E₁ P.T i j))
  have hlimR := (P.tendsto_far hr hR0 i j).add
    ((intervalIntegral_tendsto_integral_Ioi 0 hKEi tendsto_id).const_mul (1 / Lker a d))
  have heq : ∀ᶠ S in atTop,
      (∫ s in (0:ℝ)..P.T, H0 a d R s * (P.E₂ s i j + (Lamb a (R s) b * P.E s) i j)) +
        (∫ s in P.T..id S, H0 a d R s * (Lamb a (R s) b * P.E s) i j) +
        H0 a d R P.T * ((1 : M2) i j - P.E₁ P.T i j) =
      (H0 a d R S * (1 : M2) i j - H0d a d R S * P.E S i j) +
        1 / Lker a d * ∫ s in (0:ℝ)..id S, (Kmat a d (R s) (lr a d R s) b * P.E s) i j := by
    filter_upwards [eventually_ge_atTop P.T] with S hS
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (GeneralCoframeReduction.intervalIntegrable_of_integrableOn hKEi le_rfl hT.le)
      (GeneralCoframeReduction.intervalIntegrable_of_integrableOn hKEi hT.le hS)
    simp only [id]
    rw [← hsplit]
    have hET := P.tail_apply le_rfl i j
    linear_combination hFTCin + hout S hS
  have := tendsto_nhds_unique (hlimL.congr' heq) hlimR
  linear_combination this

/-- **`eq:moment` for every subcritical impact** (matrix form, with the break atom
`H₀(T)[E'](T)`): `∫_0^∞ H₀ 𝒥E = (𝒯 - Id)/L + c Id - A_∞`, where `𝒥E = E'' + Λ_b E`. -/
theorem moment (hr : IsRay a d R) (hR0 : R 0 = a) {b : Fin 2 → ℝ}
    (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) :
    mInt (fun s => H0 a d R s • (P.E₂ s + Lamb a (R s) b * P.E s)) 0 P.T +
      mIoi (fun s => H0 a d R s • (Lamb a (R s) b * P.E s)) P.T +
      H0 a d R P.T • ((1 : M2) - P.E₁ P.T) =
    (1 / Lker a d) • (Tmom a d R b P - 1) + intercept a d • (1 : M2) - P.A := by
  ext i j
  have := P.moment_entry hr hR0 hb i j
  simp only [mInt, mIoi, Tmom, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, smul_eq_mul]
  linear_combination this

end BreakPath

/-! ### The mean flux at nonzero impact -/

lemma plus_sub (N M : M2) : plus (N - M) = plus N - plus M := by
  apply Complex.ext <;> simp [plus] <;> ring

lemma plus_one : plus (1 : M2) = 1 := by
  apply Complex.ext <;> simp [plus]

/-- **The mean flux identity (`eq:moment`, complex-linear part, `fit_plus`).** If
`M = L H + 𝒯 - Id` has `M⁺ = ζ` and `A_∞⁺ = u`, then the far flux
`-∫_0^∞ H₀ A₀ + ζ/L = (ζ - (𝒯 - 1)⁺)/L + u - c` equals `H⁺ + u - c`, for every subcritical `b`. -/
theorem mean_flux (P : BreakPath) (hr : IsRay a d R) (hR0 : R 0 = a) {b : Fin 2 → ℝ}
    (hb : d ^ 2 = b 0 ^ 2 + b 1 ^ 2) {H : M2} {ζ : ℂ} {u : ℝ}
    (hfit : plus (Lker a d • H + Tmom a d R b P - 1) = ζ) (hu : plus P.A = u) :
    -plus (mInt (fun s => H0 a d R s • (P.E₂ s + Lamb a (R s) b * P.E s)) 0 P.T +
        mIoi (fun s => H0 a d R s • (Lamb a (R s) b * P.E s)) P.T +
        H0 a d R P.T • ((1 : M2) - P.E₁ P.T)) + ζ / (Lker a d : ℂ) =
      plus H + ((u - intercept a d : ℝ) : ℂ) := by
  have hL : (Lker a d : ℂ) ≠ 0 := by exact_mod_cast hr.subcrit.Lker_pos.ne'
  rw [P.moment hr hR0 hb, plus_sub, plus_add, plus_smul, plus_smul, plus_sub, plus_one, hu,
    ← hfit, plus_sub, plus_add, plus_smul, plus_one]
  push_cast
  field_simp
  ring

/-- The frame matrix of the covariant derivative `H = ∇b`, `H_{ij} = ⟨D_{e_j} b, e_i⟩` in the
frame `(e_θ, e_φ)`, of an ambient field tangent to the unit sphere. -/
def Hframe (b : SphereCalculus.V3 → SphereCalculus.V3) (θ φ : ℝ) : M2 :=
  !![fderiv ℝ b (SphereCalculus.nVec θ φ) (SphereCalculus.eθ θ φ) ⬝ᵥ SphereCalculus.eθ θ φ,
     fderiv ℝ b (SphereCalculus.nVec θ φ) (SphereCalculus.eφ θ φ) ⬝ᵥ SphereCalculus.eθ θ φ;
     fderiv ℝ b (SphereCalculus.nVec θ φ) (SphereCalculus.eθ θ φ) ⬝ᵥ SphereCalculus.eφ θ φ,
     fderiv ℝ b (SphereCalculus.nVec θ φ) (SphereCalculus.eφ θ φ) ⬝ᵥ SphereCalculus.eφ θ φ]

/-- `H⁺ = (div b + i curl b)/2`. -/
lemma plus_Hframe (b : SphereCalculus.V3 → SphereCalculus.V3) (θ φ : ℝ) :
    plus (Hframe b θ φ) =
      ((SphereCalculus.divS b θ φ / 2 : ℝ) : ℂ) +
        ((SphereCalculus.curlS b θ φ / 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;>
    simp [plus, Hframe, SphereCalculus.divS, SphereCalculus.curlS]

/-- **The averaged far flux vanishes for every smooth subcritical `b`.** For an ambient `C¹`
field `b` tangent to the unit sphere and continuous `u`, `c` with `⟨c⟩ = ⟨u⟩` (`fit_mean`),
`⟨H⁺ + u - c⟩ = 0` on the normalized sky (Stokes for the divergence and the curl). -/
theorem sky_mean_flux {b : SphereCalculus.V3 → SphereCalculus.V3} (hb : ContDiff ℝ 1 b)
    (htan : ∀ x : SphereCalculus.V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) {u c : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u SphereCalculus.skyDomain) (hc : ContinuousOn c SphereCalculus.skyDomain)
    (hfit : ∫ p, c p ∂SphereCalculus.skyProb = ∫ p, u p ∂SphereCalculus.skyProb) :
    ∫ p, (plus (Hframe b p.1 p.2) + ((u p - c p : ℝ) : ℂ)) ∂SphereCalculus.skyProb = 0 := by
  have hdc := SphereCalculus.continuous_divS hb
  have hcc := SphereCalculus.continuous_curlS hb
  have hre : Integrable (fun p : ℝ × ℝ => SphereCalculus.divS b p.1 p.2 / 2 + (u p - c p))
      SphereCalculus.skyProb :=
    SphereCalculus.integrable_skyProb ((hdc.continuousOn.div_const 2).add (hu.sub hc))
  have him : Integrable (fun p : ℝ × ℝ => SphereCalculus.curlS b p.1 p.2 / 2)
      SphereCalculus.skyProb :=
    SphereCalculus.integrable_skyProb (hcc.continuousOn.div_const 2)
  have e : (fun p : ℝ × ℝ => plus (Hframe b p.1 p.2) + ((u p - c p : ℝ) : ℂ)) = fun p =>
      ((SphereCalculus.divS b p.1 p.2 / 2 + (u p - c p) : ℝ) : ℂ) +
        ((SphereCalculus.curlS b p.1 p.2 / 2 : ℝ) : ℂ) * Complex.I := by
    funext p; rw [plus_Hframe]; push_cast; ring
  rw [e, integral_add hre.ofReal (him.ofReal.mul_const _), MeasureTheory.integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal]
  have h1 : ∫ p, (SphereCalculus.divS b p.1 p.2 / 2 + (u p - c p)) ∂SphereCalculus.skyProb = 0 := by
    have hi1 : Integrable (fun p : ℝ × ℝ => SphereCalculus.divS b p.1 p.2 / 2)
        SphereCalculus.skyProb := (SphereCalculus.integrable_skyProb hdc.continuousOn).div_const 2
    have hi2 : Integrable (fun p : ℝ × ℝ => u p - c p) SphereCalculus.skyProb :=
      (SphereCalculus.integrable_skyProb hu).sub (SphereCalculus.integrable_skyProb hc)
    rw [integral_add hi1 hi2, MeasureTheory.integral_div,
      SphereCalculus.integral_divS_skyProb hb htan,
      integral_sub (SphereCalculus.integrable_skyProb hu) (SphereCalculus.integrable_skyProb hc),
      hfit]
    simp
  have h2 : ∫ p, SphereCalculus.curlS b p.1 p.2 / 2 ∂SphereCalculus.skyProb = 0 := by
    rw [MeasureTheory.integral_div, SphereCalculus.integral_curlS_skyProb hb]; simp
  rw [h1, h2]; simp

end Moment

/-! ## 3. The row primitive `V_x` of `prop:green` at arbitrary subcritical impact -/

section RowPrimitive

open NullPenrose.Matrix2x2

variable {a d : ℝ} {R : ℝ → ℝ}

/-- `I_x(s) = ∫_0^s k_a x dt`, componentwise for a row `x : ℝ → ℝ²`. -/
def Ix (a : ℝ) (R : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  fun m => ∫ t in (0:ℝ)..s, k a (R t) * x t m

/-- **The row primitive** `V_x = f x - g I_x + (g l) C_x` (`eq:primitive`). -/
def Vx (a d : ℝ) (R : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ) (C : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  f a (R s) • x s - g a d (R s) • Ix a R x s + (g a d (R s) * lr a d R s) • C

/-- `V_x' = f x' - g' I_x + (g' l + f/g) C_x`. -/
def Vx₁ (a d : ℝ) (R : ℝ → ℝ) (x x₁ : ℝ → Fin 2 → ℝ) (C : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  f a (R s) • x₁ s - Green.gp a d R s • Ix a R x s +
    (Green.gp a d R s * lr a d R s + f a (R s) / g a d (R s)) • C

/-- `V_x'' = (k g) x' + f x'' - λ g I_x - g' k x + (λ g l + g' f/g² + (k g² - f g')/g²) C_x`. -/
def Vx₂ (a d : ℝ) (R : ℝ → ℝ) (x x₁ x₂ : ℝ → Fin 2 → ℝ) (C : Fin 2 → ℝ) (s : ℝ) :
    Fin 2 → ℝ :=
  (k a (R s) * g a d (R s)) • x₁ s + f a (R s) • x₂ s -
    (lam a d (R s) * g a d (R s)) • Ix a R x s - (Green.gp a d R s * k a (R s)) • x s +
    (lam a d (R s) * g a d (R s) * lr a d R s +
      Green.gp a d R s * (f a (R s) / g a d (R s) ^ 2) +
      (k a (R s) * g a d (R s) * g a d (R s) - f a (R s) * Green.gp a d R s) /
        g a d (R s) ^ 2) • C

/-- The regular flux `g x' - g' x + C_x`, equal to `(g²/f)(V_x/g)'` wherever `f ≠ 0`. -/
def fluxV (a d : ℝ) (R : ℝ → ℝ) (x x₁ : ℝ → Fin 2 → ℝ) (C : Fin 2 → ℝ) (s : ℝ) :
    Fin 2 → ℝ :=
  g a d (R s) • x₁ s - Green.gp a d R s • x s + C

lemma continuousOn_k (hr : IsRay a d R) : ContinuousOn (fun s => k a (R s)) (Ici 0) :=
  fun _ hs => (hr.hasDerivAt_k hs).continuousAt.continuousWithinAt

lemma hasDerivAt_Ix (hr : IsRay a d R) {x : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Ici 0))
    {s : ℝ} (hs : 0 < s) : HasDerivAt (Ix a R x) (k a (R s) • x s) s := by
  rw [hasDerivAt_pi]
  intro m
  have hc : ContinuousOn (fun t => k a (R t) * x t m) (Ici 0) :=
    (continuousOn_k hr).mul ((continuous_apply m).comp_continuousOn hxc)
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · refine ContinuousOn.intervalIntegrable (hc.mono ?_)
    rw [uIcc_of_le hs.le]
    exact fun t ht => ht.1
  · exact (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs
  · exact hc.continuousAt (Ici_mem_nhds hs)

lemma Ix_zero (x : ℝ → Fin 2 → ℝ) : Ix a R x 0 = 0 := by funext m; simp [Ix]

/-- `V_x(0) = 0` (`eq:Vx` at the vertex): `f(0) = 0`, `I_x(0) = 0`, `l(0) = 0`. -/
theorem Vx_zero (hr : IsRay a d R) (hR0 : R 0 = a) (x : ℝ → Fin 2 → ℝ) (C : Fin 2 → ℝ) :
    Vx a d R x C 0 = 0 := by
  simp [Vx, hR0, f_self hr.ha, Ix_zero, lr_zero hR0]

section Pointwise

variable (hr : IsRay a d R) {x x₁ x₂ : ℝ → Fin 2 → ℝ} (C : Fin 2 → ℝ) {s : ℝ}

include hr in
/-- `V_x' = V_x₁`: the terms containing `x` from `f'` and `I_x'` cancel. -/
theorem hasDerivAt_Vx (hs : 0 < s) (hxc : ContinuousOn x (Ici 0))
    (hx : HasDerivAt x (x₁ s) s) : HasDerivAt (Vx a d R x C) (Vx₁ a d R x x₁ C s) s := by
  have hf := hr.hasDerivAt_f hs.le
  have hg := hr.hasDerivAt_g hs.le
  have hI := hasDerivAt_Ix hr hxc hs
  have hl := hasDerivAt_lr hr hs.le
  have hpos := Green.g_pos hr hs.le
  rw [hasDerivAt_pi] at hx hI ⊢
  intro m
  have h := (((hf.mul (hx m)).sub (hg.mul (hI m))).add ((hg.mul hl).mul_const (C m)))
  simp only [Vx, Vx₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  convert h using 1
  simp only [Pi.smul_apply, smul_eq_mul, Green.gp]
  field_simp
  ring

include hr in
/-- **`eq:primitive`, first identity**: `(V_x/g)' = (f/g²)(g x' - g' x + C_x) = f (x/g)' + C_x f/g²`. -/
theorem hasDerivAt_Vx_div_g (hs : 0 < s) (hxc : ContinuousOn x (Ici 0))
    (hx : HasDerivAt x (x₁ s) s) :
    HasDerivAt (fun t => (g a d (R t))⁻¹ • Vx a d R x C t)
      ((f a (R s) / g a d (R s) ^ 2) • fluxV a d R x x₁ C s) s := by
  have hg := hr.hasDerivAt_g hs.le
  have hpos := Green.g_pos hr hs.le
  have hV := hasDerivAt_Vx hr C hs hxc hx
  have hinv := hg.inv hpos.ne'
  have h := hinv.fun_smul hV
  rw [hasDerivAt_pi] at h ⊢
  intro m
  convert h m using 1
  simp only [Vx, Vx₁, fluxV, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Green.gp,
    Pi.inv_apply]
  field_simp
  ring

include hr in
/-- **`eq:primitive`, second identity** (`𝒜 V_x = D₁ x`): the flux `g x' - g' x + C_x`, which is
`(g²/f)(V_x/g)'`, has derivative `g (x'' - λ x)`; hence `g⁻¹((g²/f)(V_x/g)')' = x'' - λ x`. -/
theorem hasDerivAt_fluxV (hs : 0 ≤ s) (hx : HasDerivAt x (x₁ s) s)
    (hx₁ : HasDerivAt x₁ (x₂ s) s) :
    HasDerivAt (fluxV a d R x x₁ C) (g a d (R s) • (x₂ s - lam a d (R s) • x s)) s := by
  have hg := hr.hasDerivAt_g hs
  have hg' := hr.hasDerivAt_g' hs
  rw [hasDerivAt_pi] at hx hx₁ ⊢
  intro m
  have h := ((hg.mul (hx₁ m)).sub (hg'.mul (hx m))).add_const (C m)
  simp only [fluxV, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Green.gp]
  convert h using 1
  ring

include hr in
/-- The flux is `(g²/f)(V_x/g)'` wherever `f ≠ 0` (in particular for `s > 0`). -/
theorem fluxV_eq (hs : 0 ≤ s) (hf0 : f a (R s) ≠ 0) :
    (g a d (R s) ^ 2 / f a (R s)) • ((f a (R s) / g a d (R s) ^ 2) • fluxV a d R x x₁ C s) =
      fluxV a d R x x₁ C s := by
  have hpos := Green.g_pos hr hs
  rw [smul_smul]
  have : g a d (R s) ^ 2 / f a (R s) * (f a (R s) / g a d (R s) ^ 2) = 1 := by field_simp
  rw [this, one_smul]

include hr in
theorem hasDerivAt_Vx₁ (hs : 0 < s) (hxc : ContinuousOn x (Ici 0))
    (hx₁ : HasDerivAt x₁ (x₂ s) s) :
    HasDerivAt (Vx₁ a d R x x₁ C) (Vx₂ a d R x x₁ x₂ C s) s := by
  have hf := hr.hasDerivAt_f hs.le
  have hg := hr.hasDerivAt_g hs.le
  have hg' := hr.hasDerivAt_g' hs.le
  have hI := hasDerivAt_Ix hr hxc hs
  have hl := hasDerivAt_lr hr hs.le
  have hpos := Green.g_pos hr hs.le
  rw [hasDerivAt_pi] at hx₁ hI ⊢
  intro m
  have h := ((hf.mul (hx₁ m)).sub (hg'.mul (hI m))).add
    (((hg'.mul hl).add (hf.div hg hpos.ne')).mul_const (C m))
  simp only [Vx₁, Vx₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Green.gp]
  convert h using 1
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **`eq:P`** (`D₂ V_x = 𝔓 x + K_a C_x` with `D₂ = ∂² + λ`): at arbitrary impact,
`V_x'' + λ V_x = (f x')' + U x + d² k_a' I_x + K_a C_x`, where `(f x')' = k_a g x' + f x''`. -/
theorem D2_Vx (hs : 0 ≤ s) (hr : IsRay a d R) :
    Vx₂ a d R x x₁ x₂ C s + lam a d (R s) • Vx a d R x C s =
      ((k a (R s) * g a d (R s)) • x₁ s + f a (R s) • x₂ s) + U a d (R s) • x s +
        (d ^ 2 * Green.kp a d R s) • Ix a R x s + Green.Kray a d R (lr a d R) s • C := by
  have hR := hr.R_pos hs
  have hD := hr.D_pos' hs
  funext m
  simp only [Vx₂, Vx, U, Green.Kray, Green.kp, Green.gp, lam, g, k, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

end Pointwise

/-! ### Continuity along the ray -/

section Cont

variable (hr : IsRay a d R)
include hr

lemma cont_f : ContinuousOn (fun s => f a (R s)) (Ici 0) := fun _ hs =>
  (hr.hasDerivAt_f hs).continuousAt.continuousWithinAt
lemma cont_g : ContinuousOn (fun s => g a d (R s)) (Ici 0) := fun _ hs =>
  (hr.hasDerivAt_g hs).continuousAt.continuousWithinAt
lemma cont_gp : ContinuousOn (Green.gp a d R) (Ici 0) := fun _ hs =>
  (hr.hasDerivAt_g' hs).continuousAt.continuousWithinAt
lemma cont_lr : ContinuousOn (lr a d R) (Ici 0) := fun _ hs =>
  (hasDerivAt_lr hr hs).continuousAt.continuousWithinAt
lemma cont_kp : ContinuousOn (Green.kp a d R) (Ici 0) :=
  (continuousOn_const.mul (fun _ hs => (hr.hasDerivAt_D hs).continuousAt.continuousWithinAt)).div
    ((continuousOn_R hr).pow 4) fun s hs => by have := hr.R_pos hs; positivity
lemma cont_lam : ContinuousOn (fun s => lam a d (R s)) (Ici 0) :=
  continuousOn_const.div (continuousOn_const.mul ((continuousOn_R hr).pow 5)) fun s hs => by
    have := hr.R_pos hs; positivity
lemma cont_U : ContinuousOn (fun s => U a d (R s)) (Ici 0) :=
  ((cont_f hr).mul (cont_lam hr)).sub ((continuousOn_k hr).mul (cont_gp hr))
lemma cont_Kray : ContinuousOn (Green.Kray a d R (lr a d R)) (Ici 0) :=
  (continuousOn_k hr).sub ((continuousOn_const.mul (cont_kp hr)).mul (cont_lr hr))

lemma cont_Ix {x : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Ici 0)) {X : ℝ} (hX : 0 ≤ X) :
    ContinuousOn (Ix a R x) (Icc 0 X) := by
  rw [continuousOn_pi]
  intro m
  have hc : ContinuousOn (fun t => k a (R t) * x t m) (Ici 0) :=
    (continuousOn_k hr).mul ((continuous_apply m).comp_continuousOn hxc)
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := X)
    (f := fun t => k a (R t) * x t m)
    ((hc.mono (by rw [uIcc_of_le hX]; exact Icc_subset_Ici_self)).integrableOn_compact isCompact_uIcc)
  rw [uIcc_of_le hX] at h
  exact h

lemma cont_Vx {x : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Ici 0)) (C : Fin 2 → ℝ) {X : ℝ}
    (hX : 0 ≤ X) : ContinuousOn (Vx a d R x C) (Icc 0 X) :=
  ((((cont_f hr).mono Icc_subset_Ici_self).smul (hxc.mono Icc_subset_Ici_self)).sub
    (((cont_g hr).mono Icc_subset_Ici_self).smul (cont_Ix hr hxc hX))).add
    ((((cont_g hr).mono Icc_subset_Ici_self).mul ((cont_lr hr).mono Icc_subset_Ici_self)).smul
      continuousOn_const)

lemma cont_Vx₁ {x x₁ : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Ici 0)) (C : Fin 2 → ℝ) {X : ℝ}
    (hX : 0 ≤ X) {S : Set ℝ} (hS : S ⊆ Icc 0 X) (hx₁ : ContinuousOn x₁ S) :
    ContinuousOn (Vx₁ a d R x x₁ C) S := by
  have hS' : S ⊆ Ici 0 := fun t ht => (hS ht).1
  exact ((((cont_f hr).mono hS').smul hx₁).sub (((cont_gp hr).mono hS').smul
    ((cont_Ix hr hxc hX).mono hS))).add
    (((((cont_gp hr).mono hS').mul ((cont_lr hr).mono hS')).add
      (((cont_f hr).mono hS').div ((cont_g hr).mono hS') fun t ht =>
        (Green.g_pos hr (hS' ht)).ne')).smul continuousOn_const)

end Cont

/-! ### `V_x/g → 0` at the far end (`eq:Vx`) for the rows of a one-break path -/

namespace BreakPath

variable (P : BreakPath)

/-- Row `i` of the coframe path. -/
def row (i : Fin 2) : ℝ → Fin 2 → ℝ := fun s m => P.E s i m

lemma continuousOn_row (i : Fin 2) : ContinuousOn (P.row i) (Ici 0) := by
  rw [continuousOn_pi]; exact fun m => P.continuousOn_E i m

lemma row_tail {s : ℝ} (hs : P.T ≤ s) (i : Fin 2) :
    P.row i s = s • (fun m => (1 : M2) i m) + fun m => P.A i m := by
  funext m; simp [row, P.tail_apply hs]

lemma integrableOn_kE (hr : IsRay a d R) (hR0 : R 0 = a) (i m : Fin 2) :
    IntegrableOn (fun s => k a (R s) * P.E s i m) (Ioi 0) := by
  have hc : ContinuousOn (fun s => k a (R s) * P.E s i m) (Ici 0) :=
    (continuousOn_k hr).mul (P.continuousOn_E i m)
  have h1 : IntegrableOn (fun s => k a (R s) * P.E s i m) (Ioc 0 P.T) :=
    (hc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun s => k a (R s) * P.E s i m) (Ioi P.T) := by
    refine integrableOn_of_le_R3 hr hR0 (K := a) (B := P.nA) P.hT.le hr.ha.le P.nA_nonneg
      (hc.mono fun s hs => le_trans P.hT.le (le_of_lt hs)) fun s hs => ?_
    have hs0 : 0 ≤ s := le_trans P.hT.le (le_of_lt hs)
    have hR := hr.R_pos hs0
    rw [abs_mul, abs_of_pos (by unfold k; have := hr.ha; positivity : 0 < k a (R s))]
    calc k a (R s) * |P.E s i m| ≤ k a (R s) * (s + P.nA) :=
          mul_le_mul_of_nonneg_left (P.abs_tail_le (le_of_lt hs) i m)
            (by unfold k; have := hr.ha; positivity)
      _ = a * (s + P.nA) / R s ^ 3 := by unfold k; field_simp
  rw [← Ioc_union_Ioi_eq_Ioi P.hT.le]
  exact h1.union h2

/-- The row moment `𝒯_i = ∫_0^∞ k_a E_i`. -/
def Trow (a : ℝ) (R : ℝ → ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  fun m => ∫ s in Ioi (0:ℝ), k a (R s) * P.E s i m

/-- In the adapted basis `b = d e¹`, `𝒦 = diag(k_a, K_a)`, so the first row of `𝒯` is `𝒯₁`. -/
lemma Tmom_adapted_row0 (m : Fin 2) :
    Tmom a d R ![d, 0] P 0 m = P.Trow a R 0 m := by
  simp only [Tmom, mIoi, Matrix.of_apply, Trow]
  congr 1; funext s
  rw [GeneralCoframeReduction.Kmat_adapted, mul_apply2]
  simp

/-- The ramp coefficient `C_x = (𝒯_i - e_i)/L`. -/
def Cx (a d : ℝ) (R : ℝ → ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  (1 / Lker a d) • (P.Trow a R i - fun m => (1 : M2) i m)

/-- **`eq:Vx`, far end**: for every row of a one-break path, `V_x/g → 0` at infinity (the ramp
`C_x g l` corrects the far Dirichlet value `e_i - 𝒯_i` of `f x - g I_x`). With `V_x(0) = 0`
(`Vx_zero`), `V_x/g` vanishes at both ends. -/
theorem tendsto_Vx_div_g (hr : IsRay a d R) (hR0 : R 0 = a) (i : Fin 2) :
    Tendsto (fun s => (g a d (R s))⁻¹ • Vx a d R (P.row i) (P.Cx a d R i) s) atTop (𝓝 0) := by
  have hL := hr.subcrit.Lker_pos
  rw [tendsto_pi_nhds]
  intro m
  have hI : Tendsto (fun s => Ix a R (P.row i) s m) atTop (𝓝 (P.Trow a R i m)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (P.integrableOn_kE hr hR0 i m) tendsto_id
  have h := ((((tendsto_f_s_div_g hr hR0).mul_const ((1 : M2) i m)).add
    ((tendsto_f_div_g hr hR0).mul_const (P.A i m))).sub hI).add
    ((tendsto_lr hr hR0).mul_const (P.Cx a d R i m))
  have e : 1 * (1 : M2) i m + 0 * P.A i m - P.Trow a R i m + Lker a d * P.Cx a d R i m = 0 := by
    simp only [Cx, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop P.T] with s hs
  have hs0 : 0 ≤ s := le_trans P.hT.le hs
  have hpos := Green.g_pos hr hs0
  simp only [Vx, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, P.row_tail hs i]
  field_simp

end BreakPath

/-! ### The row-wedge integration by parts across the break -/

/-- The wedge `u ∧ v = u₁ v₂ - u₂ v₁` of two rows. -/
def wedge (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

lemma contOn_wedge {u v : ℝ → Fin 2 → ℝ} {S : Set ℝ} (hu : ContinuousOn u S)
    (hv : ContinuousOn v S) : ContinuousOn (fun s => wedge (u s) (v s)) S := by
  unfold wedge
  exact (((continuous_apply 0).comp_continuousOn hu).mul
    ((continuous_apply 1).comp_continuousOn hv)).sub
    (((continuous_apply 1).comp_continuousOn hu).mul ((continuous_apply 0).comp_continuousOn hv))

/-- `f'' = (k_a g)' = 2U - (3/2) d² k_a²` along the ray (`IsRay.hasDerivAt_f'_U`). -/
def fpp (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := 2 * U a d (R s) - 3 / 2 * d ^ 2 * k a (R s) ^ 2

/-- The quadratic part of the integrand of `𝒫(E)` in the adapted basis `b = d e¹`,
`-f x'∧y' + (f''/2 - d² k_a²/4) x∧y - d² k_a I_x∧y'`. -/
def Qd (a d : ℝ) (R : ℝ → ℝ) (x x₁ y y₁ : ℝ → Fin 2 → ℝ) (s : ℝ) : ℝ :=
  -(f a (R s) * wedge (x₁ s) (y₁ s)) +
    (fpp a d R s / 2 - d ^ 2 * k a (R s) ^ 2 / 4) * wedge (x s) (y s) -
    d ^ 2 * k a (R s) * wedge (Ix a R x s) (y₁ s)

/-- The boundary bracket `-f x'∧y - d² k_a I_x∧y + V_x'∧y - V_x∧y'`. -/
def Bk (a d : ℝ) (R : ℝ → ℝ) (x x₁ y y₁ : ℝ → Fin 2 → ℝ) (C : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  -(f a (R s) * wedge (x₁ s) (y s)) - d ^ 2 * k a (R s) * wedge (Ix a R x s) (y s) +
    wedge (Vx₁ a d R x x₁ C s) (y s) - wedge (Vx a d R x C s) (y₁ s)

/-- **The pointwise integration by parts of `prop:green` at arbitrary impact**: on each smooth
piece, `(bracket)' = Q(x, y) + K_a C_x∧y - V_x∧D₂y`, with `D₂ = ∂² + λ`. -/
theorem hasDerivAt_Bk (hr : IsRay a d R) {x x₁ x₂ y y₁ y₂ : ℝ → Fin 2 → ℝ} (C : Fin 2 → ℝ)
    {s : ℝ} (hs : 0 < s) (hxc : ContinuousOn x (Ici 0)) (hx : HasDerivAt x (x₁ s) s)
    (hx₁ : HasDerivAt x₁ (x₂ s) s) (hy : HasDerivAt y (y₁ s) s) (hy₁ : HasDerivAt y₁ (y₂ s) s) :
    HasDerivAt (Bk a d R x x₁ y y₁ C)
      (Qd a d R x x₁ y y₁ s + Green.Kray a d R (lr a d R) s * wedge C (y s) -
        wedge (Vx a d R x C s) (y₂ s + lam a d (R s) • y s)) s := by
  have hf := hr.hasDerivAt_f hs.le
  have hk := hr.hasDerivAt_k hs.le
  have hI := hasDerivAt_Ix hr hxc hs
  have hV := hasDerivAt_Vx hr C hs hxc hx
  have hV₁ := hasDerivAt_Vx₁ hr C hs hxc hx₁
  have hD2 := D2_Vx (x := x) (x₁ := x₁) (x₂ := x₂) C hs.le hr
  have h0 := congrFun hD2 0
  have h1 := congrFun hD2 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Green.kp] at h0 h1
  rw [hasDerivAt_pi] at hx₁ hy hy₁ hI hV hV₁
  have hx0 := hasDerivAt_pi.mp hx
  have hdk := hk.const_mul (d ^ 2)
  have h := ((((hf.mul ((hx₁ 0).mul (hy 1))).sub (hf.mul ((hx₁ 1).mul (hy 0)))).neg.sub
    ((hdk.mul (((hI 0).mul (hy 1)).sub ((hI 1).mul (hy 0)))))).add
    (((hV₁ 0).mul (hy 1)).sub ((hV₁ 1).mul (hy 0)))).sub
    (((hV 0).mul (hy₁ 1)).sub ((hV 1).mul (hy₁ 0)))
  unfold Bk wedge
  convert h using 1
  · funext t; simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.add_apply]; ring
  · simp only [Qd, fpp, wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
      Pi.sub_apply]
    linear_combination (-(y s 1)) * h0 + (y s 0) * h1

section TwoPiece

variable (hr : IsRay a d R)
include hr

lemma cont_pieces {x x₁ y y₁ y₂ : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Ici 0)) {X : ℝ}
    (hX : 0 ≤ X) {S : Set ℝ} (hS : S ⊆ Icc 0 X) (hx₁ : ContinuousOn x₁ S)
    (hy : ContinuousOn y S) (hy₁ : ContinuousOn y₁ S) (hy₂ : ContinuousOn y₂ S)
    (C : Fin 2 → ℝ) :
    ContinuousOn (Qd a d R x x₁ y y₁) S ∧
      ContinuousOn (fun s => Green.Kray a d R (lr a d R) s * wedge C (y s)) S ∧
      ContinuousOn (fun s => wedge (Vx a d R x C s) (y₂ s + lam a d (R s) • y s)) S ∧
      ContinuousOn (Bk a d R x x₁ y y₁ C) S := by
  have hS' : S ⊆ Ici 0 := fun t ht => (hS ht).1
  have hf := (cont_f hr).mono hS'
  have hk := (continuousOn_k hr).mono hS'
  have hI := (cont_Ix hr hxc hX).mono hS
  have hV := (cont_Vx hr hxc C hX).mono hS
  have hV₁ := cont_Vx₁ hr hxc C hX hS hx₁
  have hfpp : ContinuousOn (fpp a d R) S :=
    (continuousOn_const.mul ((cont_U hr).mono hS')).sub (continuousOn_const.mul (hk.pow 2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((hf.mul (contOn_wedge hx₁ hy₁)).neg).add (((hfpp.div_const 2).sub
      ((continuousOn_const.mul (hk.pow 2)).div_const 4)).mul
      (contOn_wedge (hxc.mono hS') hy))).sub ((continuousOn_const.mul hk).mul (contOn_wedge hI hy₁))
  · exact ((cont_Kray hr).mono hS').mul (contOn_wedge continuousOn_const hy)
  · exact contOn_wedge hV (hy₂.add (((cont_lam hr).mono hS').smul hy))
  · exact ((((hf.mul (contOn_wedge hx₁ hy)).neg).sub ((continuousOn_const.mul hk).mul
      (contOn_wedge hI hy))).add (contOn_wedge hV₁ hy)).sub (contOn_wedge hV hy₁)

/-- Integrating the pointwise identity over a smooth piece `[s₀, s₁] ⊆ [0, ∞)`. -/
lemma piece_ibp {x x₁ x₂ y y₁ y₂ : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Ici 0)) {s₀ s₁ : ℝ}
    (h0 : 0 ≤ s₀) (h01 : s₀ ≤ s₁) (hx₁c : ContinuousOn x₁ (Icc s₀ s₁))
    (hyc : ContinuousOn y (Icc s₀ s₁)) (hy₁c : ContinuousOn y₁ (Icc s₀ s₁))
    (hy₂c : ContinuousOn y₂ (Icc s₀ s₁))
    (hx : ∀ s ∈ Ioo s₀ s₁, HasDerivAt x (x₁ s) s) (hx₁ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt x₁ (x₂ s) s)
    (hy : ∀ s ∈ Ioo s₀ s₁, HasDerivAt y (y₁ s) s) (hy₁ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt y₁ (y₂ s) s)
    (C : Fin 2 → ℝ) :
    (∫ s in s₀..s₁, Qd a d R x x₁ y y₁ s) =
      Bk a d R x x₁ y y₁ C s₁ - Bk a d R x x₁ y y₁ C s₀ -
        (∫ s in s₀..s₁, Green.Kray a d R (lr a d R) s * wedge C (y s)) +
        ∫ s in s₀..s₁, wedge (Vx a d R x C s) (y₂ s + lam a d (R s) • y s) := by
  have hS : Icc s₀ s₁ ⊆ Icc 0 s₁ := fun t ht => ⟨le_trans h0 ht.1, ht.2⟩
  obtain ⟨hQ, hK, hW, hB⟩ :=
    cont_pieces hr hxc (le_trans h0 h01) hS hx₁c hyc hy₁c hy₂c C
  have hi : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc s₀ s₁) → IntervalIntegrable φ volume s₀ s₁ :=
    fun hφ => hφ.intervalIntegrable_of_Icc h01
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le h01 hB
    (fun s hs => hasDerivAt_Bk hr C (lt_of_le_of_lt h0 hs.1) hxc (hx s hs) (hx₁ s hs) (hy s hs)
      (hy₁ s hs)) ((hi hQ).add (hi hK) |>.sub (hi hW))
  rw [intervalIntegral.integral_sub ((hi hQ).add (hi hK)) (hi hW),
    intervalIntegral.integral_add (hi hQ) (hi hK)] at hFTC
  linarith

end TwoPiece

/-- The tail derivative rows `e_i` on `[T, ∞)`. -/
def erow (i : Fin 2) : ℝ → Fin 2 → ℝ := fun _ m => (1 : M2) i m

lemma hasDerivAt_erow (s : ℝ) (i : Fin 2) : HasDerivAt (erow i) (0 : Fin 2 → ℝ) s :=
  hasDerivAt_const s _

namespace BreakPath

variable (P : BreakPath)

/-- The inner derivative rows `E'(s)_i` on `[0, T]`. -/
def row₁ (i : Fin 2) : ℝ → Fin 2 → ℝ := fun s m => P.E₁ s i m
/-- The inner second-derivative rows `E''(s)_i` on `[0, T]`. -/
def row₂ (i : Fin 2) : ℝ → Fin 2 → ℝ := fun s m => P.E₂ s i m
lemma hasDerivAt_row_in {s : ℝ} (hs : s ∈ Ioo 0 P.T) (i : Fin 2) :
    HasDerivAt (P.row i) (P.row₁ i s) s := by
  rw [hasDerivAt_pi]; exact fun m => P.hE s hs i m

lemma hasDerivAt_row₁_in {s : ℝ} (hs : s ∈ Ioo 0 P.T) (i : Fin 2) :
    HasDerivAt (P.row₁ i) (P.row₂ i s) s := by
  rw [hasDerivAt_pi]; exact fun m => P.hE₁ s hs i m

lemma hasDerivAt_row_out {s : ℝ} (hs : P.T < s) (i : Fin 2) :
    HasDerivAt (P.row i) (erow i s) s := by
  rw [hasDerivAt_pi]
  intro m
  have hlin : HasDerivAt (fun t => t * (1 : M2) i m + P.A i m) ((1 : M2) i m) s := by
    simpa using ((hasDerivAt_id' s).mul_const ((1 : M2) i m)).add_const (P.A i m)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact P.tail_apply (le_of_lt ht) i m

lemma continuousOn_row₁ (i : Fin 2) : ContinuousOn (P.row₁ i) (Icc 0 P.T) := by
  rw [continuousOn_pi]; exact fun m => P.hE₁c i m

lemma continuousOn_row₂ (i : Fin 2) : ContinuousOn (P.row₂ i) (Icc 0 P.T) := by
  rw [continuousOn_pi]; exact fun m => P.hE₂c i m

/-- **The row-wedge integration by parts of `prop:green` across the break, at arbitrary
subcritical impact.** For the rows `x = E_i`, `y = E_j` of a one-break path and any constant
row `C`, integrating the quadratic part of `𝒫(E)` on the two smooth pieces gives the far bracket,
the bulk pairing `∫ V_x∧D₂y` including its atom `V_x(T)∧[y'](T)` at the break, and the ramp
term `-C∧∫ K_a y`. The vertex bracket vanishes (`f(0) = 0`, `I_x(0) = 0`, `V_x(0) = 0`), and
the jumps of `x'` cancel between `-f x'∧y` and `V_x'∧y`. -/
theorem wedge_two_piece (hr : IsRay a d R) (hR0 : R 0 = a) (i j : Fin 2) (C : Fin 2 → ℝ)
    {S : ℝ} (hS : P.T ≤ S) :
    (∫ s in (0:ℝ)..P.T, Qd a d R (P.row i) (P.row₁ i) (P.row j) (P.row₁ j) s) +
      (∫ s in P.T..S, Qd a d R (P.row i) (erow i) (P.row j) (erow j) s) =
    Bk a d R (P.row i) (erow i) (P.row j) (erow j) C S +
      wedge (Vx a d R (P.row i) C P.T) (erow j P.T - P.row₁ j P.T) +
      (∫ s in (0:ℝ)..P.T,
        wedge (Vx a d R (P.row i) C s) (P.row₂ j s + lam a d (R s) • P.row j s)) +
      (∫ s in P.T..S, wedge (Vx a d R (P.row i) C s) ((0 : Fin 2 → ℝ) + lam a d (R s) • P.row j s)) -
      ∫ s in (0:ℝ)..S, Green.Kray a d R (lr a d R) s * wedge C (P.row j s) := by
  have hT := P.hT
  have hxc := P.continuousOn_row i
  have hyc := P.continuousOn_row j
  have hin := piece_ibp (x₂ := P.row₂ i) hr hxc le_rfl hT.le (P.continuousOn_row₁ i)
    (hyc.mono Icc_subset_Ici_self) (P.continuousOn_row₁ j) (P.continuousOn_row₂ j)
    (fun s hs => P.hasDerivAt_row_in hs i) (fun s hs => P.hasDerivAt_row₁_in hs i)
    (fun s hs => P.hasDerivAt_row_in hs j) (fun s hs => P.hasDerivAt_row₁_in hs j) C
  have hsub : Icc P.T S ⊆ Ici 0 := fun t ht => le_trans hT.le ht.1
  have hout := piece_ibp (x₁ := erow i) (y₁ := erow j) (x₂ := fun _ => (0 : Fin 2 → ℝ))
    (y₂ := fun _ => (0 : Fin 2 → ℝ)) hr hxc
    hT.le hS continuousOn_const (hyc.mono hsub) continuousOn_const continuousOn_const
    (fun s hs => P.hasDerivAt_row_out hs.1 i) (fun s _ => hasDerivAt_erow s i)
    (fun s hs => P.hasDerivAt_row_out hs.1 j) (fun s _ => hasDerivAt_erow s j) C
  -- the vertex bracket vanishes
  have hB0 : Bk a d R (P.row i) (P.row₁ i) (P.row j) (P.row₁ j) C 0 = 0 := by
    have hV0 := Vx_zero hr hR0 (P.row i) C
    simp [Bk, Vx₁, hV0, hR0, f_self hr.ha, Ix_zero, lr_zero hR0, wedge]
  -- the jump of the bracket at the break
  have hjump : Bk a d R (P.row i) (P.row₁ i) (P.row j) (P.row₁ j) C P.T -
      Bk a d R (P.row i) (erow i) (P.row j) (erow j) C P.T =
      wedge (Vx a d R (P.row i) C P.T) (erow j P.T - P.row₁ j P.T) := by
    simp only [Bk, Vx₁, wedge, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hKi : IntervalIntegrable (fun s => Green.Kray a d R (lr a d R) s * wedge C (P.row j s))
      volume 0 S := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (le_trans hT.le hS)]
    exact ((cont_Kray hr).mono Icc_subset_Ici_self).mul
      (contOn_wedge continuousOn_const (hyc.mono Icc_subset_Ici_self))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hKi.mono_set (by
      rw [uIcc_of_le hT.le, uIcc_of_le (le_trans hT.le hS)]; exact Icc_subset_Icc le_rfl hS))
    (hKi.mono_set (by
      rw [uIcc_of_le hS, uIcc_of_le (le_trans hT.le hS)]; exact Icc_subset_Icc hT.le le_rfl))
  rw [hin, hout, ← hsplit, hB0]
  linear_combination hjump

end BreakPath

end RowPrimitive

/-! ## 4. `lem:transport`: the focusing identity `eq:rho`, the jump at the break, `eq:etaint` -/

section Transport

open NullPenrose.Matrix2x2
open scoped Matrix

/-- `h⁻¹ = r² q⁻¹ = det E · E⁻¹E⁻ᵀ = adj(E) adj(E)ᵀ/det E` for a coframe `E` (`q = EᵀE`,
`r² = det E`), written with `adj E = (cof E)ᵀ`. -/
def hinv (E : M2) : M2 := (E.det)⁻¹ • ((cof E)ᵀ * cof E)

/-- `B = E⁻¹E'` (`E' = E B`). -/
def Bop (E E₁ : M2) : M2 := (E.det)⁻¹ • ((cof E)ᵀ * E₁)

/-- `ρ = r'/r = (det E)'/(2 det E)`. -/
def rhoE (E E₁ : M2) : ℝ := frob (cof E) E₁ / (2 * E.det)

/-- The derivative of `ρ`, from `(det E)'' = cof E : E'' + 2 det E'`. -/
def rhoE' (E E₁ E₂ : M2) : ℝ :=
  (frob (cof E) E₂ + 2 * E₁.det) / (2 * E.det) - frob (cof E) E₁ ^ 2 / (2 * E.det ^ 2)

/-- The derivative of `h⁻¹`. -/
def hinv' (E E₁ : M2) : M2 :=
  -(frob (cof E) E₁ / E.det ^ 2) • ((cof E)ᵀ * cof E) +
    (E.det)⁻¹ • ((cof E₁)ᵀ * cof E + (cof E)ᵀ * cof E₁)

lemma cofT_mul_cof_apply (E : M2) (p q : Fin 2) :
    ((cof E)ᵀ * cof E) p q = cof E 0 p * cof E 0 q + cof E 1 p * cof E 1 q := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma hasDerivAt_cof_apply {E E₁ : ℝ → M2} {s : ℝ}
    (hE : ∀ i j, HasDerivAt (fun t => E t i j) (E₁ s i j) s) (m p : Fin 2) :
    HasDerivAt (fun t => cof (E t) m p) (cof (E₁ s) m p) s := by
  fin_cases m <;> fin_cases p <;> simp [cof]
  · exact hE 1 1
  · exact (hE 1 0).neg
  · exact (hE 0 1).neg
  · exact hE 0 0

/-- **The calculus of `ρ h⁻¹`**: entrywise, `(ρ h⁻¹)' = ρ' h⁻¹ + ρ (h⁻¹)'`, for a `C²` coframe
with `det E ≠ 0`. -/
theorem hasDerivAt_rho_hinv {E E₁ E₂ : ℝ → M2} {s : ℝ}
    (hE : ∀ i j, HasDerivAt (fun t => E t i j) (E₁ s i j) s)
    (hE₁ : ∀ i j, HasDerivAt (fun t => E₁ t i j) (E₂ s i j) s) (hdet : (E s).det ≠ 0)
    (p q : Fin 2) :
    HasDerivAt (fun t => rhoE (E t) (E₁ t) * hinv (E t) p q)
      (rhoE' (E s) (E₁ s) (E₂ s) * hinv (E s) p q +
        rhoE (E s) (E₁ s) * hinv' (E s) (E₁ s) p q) s := by
  have hd := hasDerivAt_det hE
  have hd2 := hasDerivAt_det_second hE hE₁
  have hc : ∀ m p, HasDerivAt (fun t => cof (E t) m p) (cof (E₁ s) m p) s :=
    hasDerivAt_cof_apply hE
  have hrho : HasDerivAt (fun t => rhoE (E t) (E₁ t)) (rhoE' (E s) (E₁ s) (E₂ s)) s := by
    have h := hd2.div (hd.const_mul 2) (mul_ne_zero two_ne_zero hdet)
    unfold rhoE rhoE'
    convert h using 1
    field_simp
  have hP : HasDerivAt (fun t => ((cof (E t))ᵀ * cof (E t)) p q)
      (((cof (E₁ s))ᵀ * cof (E s) + (cof (E s))ᵀ * cof (E₁ s)) p q) s := by
    simp only [cofT_mul_cof_apply, Matrix.add_apply]
    have h := ((hc 0 p).mul (hc 0 q)).add ((hc 1 p).mul (hc 1 q))
    convert h using 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    ring
  have hh : HasDerivAt (fun t => hinv (E t) p q) (hinv' (E s) (E₁ s) p q) s := by
    have h := (hd.inv hdet).mul hP
    simp only [hinv, hinv', Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    convert h using 1
    simp only [Pi.inv_apply, Matrix.add_apply]
    ring
  exact hrho.mul hh

/-- **`eq:rho` (`lem:transport`), algebraic core.** If `E'E⁻¹ = S₁` is symmetric and
`E''E⁻¹ = S₂` is symmetric of trace `-2j` (`eq:twist`), then
`ρ' h⁻¹ + ρ (h⁻¹)' = -(B h⁻¹ Bᵀ + j h⁻¹)`. -/
theorem rho_identity (E : M2) (hdet : E.det ≠ 0) (p₁ q₁ r₁ p₂ q₂ j : ℝ) :
    rhoE' E (!![p₁, q₁; q₁, r₁] * E) (!![p₂, q₂; q₂, -2 * j - p₂] * E) • hinv E +
        rhoE E (!![p₁, q₁; q₁, r₁] * E) • hinv' E (!![p₁, q₁; q₁, r₁] * E) =
      -(Bop E (!![p₁, q₁; q₁, r₁] * E) * hinv E * (Bop E (!![p₁, q₁; q₁, r₁] * E))ᵀ +
        j • hinv E) := by
  have hdet' : E 0 0 * E 1 1 - E 0 1 * E 1 0 ≠ 0 := by rwa [Matrix.det_fin_two] at hdet
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp only [rhoE, rhoE', hinv, hinv', Bop, frob_apply, cof, Matrix.det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
    field_simp <;> ring

/-- **`eq:rho` (`lem:transport`)**: along a `C²` coframe with `E'E⁻¹` symmetric and `E''E⁻¹`
symmetric of trace `-2j`, `-(ρ h⁻¹)' = B h⁻¹ Bᵀ + j h⁻¹` entrywise. -/
theorem rho_transport {E E₁ E₂ : ℝ → M2} {s p₁ q₁ r₁ p₂ q₂ j : ℝ}
    (hE : ∀ i j, HasDerivAt (fun t => E t i j) (E₁ s i j) s)
    (hE₁ : ∀ i j, HasDerivAt (fun t => E₁ t i j) (E₂ s i j) s) (hdet : (E s).det ≠ 0)
    (hS₁ : E₁ s = !![p₁, q₁; q₁, r₁] * E s) (hS₂ : E₂ s = !![p₂, q₂; q₂, -2 * j - p₂] * E s)
    (p q : Fin 2) :
    HasDerivAt (fun t => -(rhoE (E t) (E₁ t) * hinv (E t) p q))
      ((Bop (E s) (E₁ s) * hinv (E s) * (Bop (E s) (E₁ s))ᵀ + j • hinv (E s)) p q) s := by
  have h := (hasDerivAt_rho_hinv hE hE₁ hdet p q).neg
  have hid := congrArg (fun M : M2 => M p q) (rho_identity (E s) hdet p₁ q₁ r₁ p₂ q₂ j)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply] at hid
  rw [← hS₁, ← hS₂] at hid
  convert h using 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linarith

/-- **The jump at the break (`lem:transport`)**: for `[E'] = S E` with `S` symmetric and trace free
and `det E ≠ 0`, `[𝓛E] = J [E'] J ∇T = S cof(E) ∇T = E h⁻¹ [B]ᵀ ∇T = [r w̃]`, where
`[B] = E⁻¹ S E`. -/
theorem transport_jump {S : M2} (hS : SymTF S) (E : M2) (hdet : E.det ≠ 0) :
    J * (S * E) * J = S * cof E ∧
      S * cof E = E * hinv E * (Bop E (S * E))ᵀ := by
  refine ⟨seam_jump_general hS E, ?_⟩
  obtain ⟨h1, h2⟩ := hS
  have h2' : S 1 1 = -S 0 0 := by linarith
  have hpoly : E * ((cof E)ᵀ * cof E) * ((cof E)ᵀ * (S * E))ᵀ = (E.det ^ 2) • (S * cof E) := by
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp only [cof, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, h1, h2'] <;>
      ring
  have e : E * hinv E * (Bop E (S * E))ᵀ =
      ((E.det)⁻¹ * (E.det)⁻¹) • (E * ((cof E)ᵀ * cof E) * ((cof E)ᵀ * (S * E))ᵀ) := by
    simp only [hinv, Bop, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [e, hpoly, smul_smul]
  have : (E.det)⁻¹ * (E.det)⁻¹ * E.det ^ 2 = 1 := by field_simp
  rw [this, one_smul]

/-- **`eq:etaint` through the break.** If `Φ = η - *_q w` is continuous on `[0, ∞)`,
differentiable off the break with derivative `G` (`(η - *_q w)' = ι_{2Bh⁻¹w - h⁻¹J_m} dΩ`),
`G` integrable and `Φ → 0` at infinity, then `Φ(s) = -∫_s^∞ G` on both sides of the break. -/
theorem etaint {Φ G : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hc : ContinuousOn Φ (Ici 0))
    (hd : ∀ s, 0 < s → s ≠ T → HasDerivAt Φ (G s) s) (hG : IntegrableOn G (Ioi 0))
    (hlim : Tendsto Φ atTop (𝓝 0)) {s : ℝ} (hs : 0 ≤ s) :
    Φ s = -∫ t in Ioi s, G t := by
  have tail : ∀ c, T ≤ c → ∫ t in Ioi c, G t = 0 - Φ c := fun c hc' => by
    refine integral_Ioi_of_hasDerivAt_of_tendsto
      ((hc c (le_trans hT.le hc')).mono (Ici_subset_Ici.2 (le_trans hT.le hc')))
      (fun t ht => hd t (lt_of_lt_of_le hT (le_trans hc' (le_of_lt ht)))
        (ne_of_gt (lt_of_le_of_lt hc' ht)))
      (hG.mono_set (Ioi_subset_Ioi (le_trans hT.le hc'))) hlim
  rcases le_or_gt T s with hTs | hsT
  · rw [tail s hTs]; ring
  · have hsplit : ∫ t in Ioi s, G t = (∫ t in s..T, G t) + ∫ t in Ioi T, G t :=
      (intervalIntegral.integral_interval_add_Ioi (hG.mono_set (Ioi_subset_Ioi hs))
        (hG.mono_set (Ioi_subset_Ioi hT.le))).symm
    have hin : ∫ t in s..T, G t = Φ T - Φ s :=
      integral_eq_sub_of_hasDerivAt_of_le hsT.le (hc.mono fun t ht => le_trans hs ht.1)
        (fun t ht => hd t (lt_of_le_of_lt hs ht.1) (ne_of_lt ht.2))
        (GeneralCoframeReduction.intervalIntegrable_of_integrableOn hG hs hsT.le)
    rw [hsplit, hin, tail T le_rfl]
    ring

end Transport

/-! ## 5. Moving limits on the sky: Leibniz, Stokes (`eq:movstokes`), `eq:movcurv`, `lem:balance` -/

section Moving

/-- The `x`-derivative `∂ₓF(x, s) = D(F)(x, s)(1, 0)` of a jointly `C¹` function. -/
def pdx (F : ℝ → ℝ → ℝ) (x s : ℝ) : ℝ := fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (x, s) (1, 0)

variable {F : ℝ → ℝ → ℝ}

lemma hasDerivAt_pdx (hF : ContDiff ℝ 1 (fun q : ℝ × ℝ => F q.1 q.2)) (x s : ℝ) :
    HasDerivAt (fun x => F x s) (pdx F x s) x := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => F q.1 q.2)
      (fderiv ℝ (fun q : ℝ × ℝ => F q.1 q.2) (x, s)) (x, s) :=
    ((hF.differentiable one_ne_zero) (x, s)).hasFDerivAt
  have hc : HasDerivAt (fun x : ℝ => (x, s)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x s)
  exact hd.comp_hasDerivAt x hc

lemma continuous_pdx (hF : ContDiff ℝ 1 (fun q : ℝ × ℝ => F q.1 q.2)) :
    Continuous fun q : ℝ × ℝ => pdx F q.1 q.2 :=
  ((hF.continuous_fderiv one_ne_zero).comp (continuous_fst.prodMk continuous_snd)).clm_apply
    continuous_const

/-- Differentiation under a fixed-interval integral. -/
lemma hasDerivAt_param (hF : ContDiff ℝ 1 (fun q : ℝ × ℝ => F q.1 q.2)) (x₀ y : ℝ) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..y, F x s) (∫ s in (0:ℝ)..y, pdx F x₀ s) x₀ := by
  have hpc := continuous_pdx hF
  have hFc : Continuous fun q : ℝ × ℝ => F q.1 q.2 := hF.continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := (0:ℝ)) (b := y))).exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ => pdx F q.1 q.2) (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ uIcc 0 y)
    hpc.continuousOn
  have hFx : ∀ x, Continuous fun s => F x s := fun x =>
    hFc.comp (continuous_const.prodMk continuous_id)
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := y) (F := F) (F' := pdx F) (x₀ := x₀)
    (bound := fun _ => C) (s := Ioo (x₀ - 1) (x₀ + 1))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x => (hFx x).aestronglyMeasurable)
    ((hFx x₀).intervalIntegrable _ _)
    ((hpc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun t ht x hx => hC (x, t) ⟨Ioo_subset_Icc_self hx, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (ae_of_all _ fun t _ x _ => hasDerivAt_pdx hF x t)
  exact h.2

/-- **The moving-limit Leibniz rule.** For a jointly `C¹` integrand and a differentiable upper
limit, `∂ₓ ∫_0^{T(x)} F(x, s) ds = ∫_0^{T(x)} ∂ₓF(x, s) ds + T'(x) F(x, T(x))`. -/
theorem hasDerivAt_moving (hF : ContDiff ℝ 1 (fun q : ℝ × ℝ => F q.1 q.2)) {T : ℝ → ℝ}
    {T' x₀ : ℝ} (hT : HasDerivAt T T' x₀) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..T x, F x s)
      ((∫ s in (0:ℝ)..T x₀, pdx F x₀ s) + T' * F x₀ (T x₀)) x₀ := by
  have hGeq : (fun q : ℝ × ℝ => ∫ s in (0:ℝ)..q.2, F q.1 s) =
      fun q => q.2 * ∫ τ in (0:ℝ)..1, F q.1 (q.2 * τ) := by
    funext q
    rw [intervalIntegral.mul_integral_comp_mul_left]
    simp
  have hGc : ContDiff ℝ 1 (fun q : ℝ × ℝ => ∫ s in (0:ℝ)..q.2, F q.1 s) := by
    rw [hGeq]
    have hinner : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × ℝ => F p.1.1 (p.1.2 * p.2)) :=
      hF.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
    exact contDiff_snd.mul (hinner.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1))
  have hG : HasFDerivAt (fun q : ℝ × ℝ => ∫ s in (0:ℝ)..q.2, F q.1 s)
      (fderiv ℝ (fun q : ℝ × ℝ => ∫ s in (0:ℝ)..q.2, F q.1 s) (x₀, T x₀)) (x₀, T x₀) :=
    ((hGc.differentiable one_ne_zero) (x₀, T x₀)).hasFDerivAt
  set L := fderiv ℝ (fun q : ℝ × ℝ => ∫ s in (0:ℝ)..q.2, F q.1 s) (x₀, T x₀)
  -- the derivative in `x` at fixed `s`
  have hx1 : HasDerivAt (fun x => ∫ s in (0:ℝ)..T x₀, F x s) (L ((1 : ℝ), (0 : ℝ))) x₀ :=
    hG.comp_hasDerivAt (f := fun x : ℝ => (x, T x₀)) x₀
      ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ (T x₀)))
  have e1 := hx1.unique (hasDerivAt_param hF x₀ (T x₀))
  -- the derivative in the upper limit
  have hy1 : HasDerivAt (fun y => ∫ s in (0:ℝ)..y, F x₀ s) (L ((0 : ℝ), (1 : ℝ))) (T x₀) :=
    hG.comp_hasDerivAt (f := fun y : ℝ => (x₀, y)) (T x₀)
      ((hasDerivAt_const (T x₀) x₀).prodMk (hasDerivAt_id' (T x₀)))
  have hFx : Continuous fun s => F x₀ s :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have e2 := hy1.unique (intervalIntegral.integral_hasDerivAt_right (hFx.intervalIntegrable _ _)
      hFx.aestronglyMeasurable.stronglyMeasurableAtFilter hFx.continuousAt)
  have hcomp : HasDerivAt (fun x => ∫ s in (0:ℝ)..T x, F x s) (L ((1 : ℝ), T')) x₀ :=
    hG.comp_hasDerivAt (f := fun x : ℝ => (x, T x)) x₀ ((hasDerivAt_id' x₀).prodMk hT)
  have hsplit : ((1 : ℝ), T') = ((1 : ℝ), (0 : ℝ)) + T' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, e1, e2, smul_eq_mul] at hcomp
  exact hcomp

/-- **Moving-limit Stokes on the sky (`eq:movstokes`) in coordinates.** For `C¹` fluxes
`P(s, θ, φ)` vanishing at the poles and `W(s, θ, φ)` periodic in `φ`, and a `C¹` periodic break
`T(θ, φ)`, the divergence `∂_θ P + ∂_φ W` integrated up to the moving limit leaves only the
graph term: `∫∫ ∫_0^T (∂_θP + ∂_φW) = -∫∫ (T_θ P(T) + T_φ W(T))`, i.e.
`∫_{S²} ∫_0^{T} dβ_s ds = -∫_{S²} dT ∧ β_T`. -/
theorem moving_stokes {P W Pθ Wφ : ℝ → ℝ → ℝ → ℝ} {T Tθ Tφ : ℝ → ℝ → ℝ}
    (hP : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => P q.1 q.2.1 q.2.2))
    (hW : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => W q.1 q.2.1 q.2.2))
    (hPθ : ∀ s θ φ, HasDerivAt (fun θ => P s θ φ) (Pθ s θ φ) θ)
    (hWφ : ∀ s θ φ, HasDerivAt (fun φ => W s θ φ) (Wφ s θ φ) φ)
    (hPθc : Continuous fun q : ℝ × ℝ × ℝ => Pθ q.1 q.2.1 q.2.2)
    (hWφc : Continuous fun q : ℝ × ℝ × ℝ => Wφ q.1 q.2.1 q.2.2)
    (hTc : Continuous fun p : ℝ × ℝ => T p.1 p.2)
    (hTθ : ∀ θ φ, HasDerivAt (fun θ => T θ φ) (Tθ θ φ) θ)
    (hTφ : ∀ θ φ, HasDerivAt (fun φ => T θ φ) (Tφ θ φ) φ)
    (hTθc : Continuous fun p : ℝ × ℝ => Tθ p.1 p.2)
    (hTφc : Continuous fun p : ℝ × ℝ => Tφ p.1 p.2)
    (hP0 : ∀ s φ, P s 0 φ = 0) (hPπ : ∀ s φ, P s π φ = 0)
    (hWper : ∀ s θ, W s θ (2 * π) = W s θ 0) (hTper : ∀ θ, T θ (2 * π) = T θ 0) :
    ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, ∫ s in (0:ℝ)..T θ φ, (Pθ s θ φ + Wφ s θ φ) =
      -∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π,
        (Tθ θ φ * P (T θ φ) θ φ + Tφ θ φ * W (T θ φ) θ φ) := by
  -- `C¹` coordinate slices
  have hPslice : ∀ φ, ContDiff ℝ 1 (fun q : ℝ × ℝ => (fun θ s => P s θ φ) q.1 q.2) := fun φ =>
    hP.comp (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const))
  have hWslice : ∀ θ, ContDiff ℝ 1 (fun q : ℝ × ℝ => (fun φ s => W s θ φ) q.1 q.2) := fun θ =>
    hW.comp (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
  have hpdxP : ∀ φ θ s, pdx (fun θ s => P s θ φ) θ s = Pθ s θ φ := fun φ θ s =>
    (hasDerivAt_pdx (hPslice φ) θ s).unique (hPθ s θ φ)
  have hpdxW : ∀ θ φ s, pdx (fun φ s => W s θ φ) φ s = Wφ s θ φ := fun θ φ s =>
    (hasDerivAt_pdx (hWslice θ) φ s).unique (hWφ s θ φ)
  -- the moving fluxes and their derivatives
  set MP' : ℝ → ℝ → ℝ := fun θ φ =>
    (∫ s in (0:ℝ)..T θ φ, Pθ s θ φ) + Tθ θ φ * P (T θ φ) θ φ with hMP'
  set MW' : ℝ → ℝ → ℝ := fun θ φ =>
    (∫ s in (0:ℝ)..T θ φ, Wφ s θ φ) + Tφ θ φ * W (T θ φ) θ φ with hMW'
  have hdP : ∀ θ φ, HasDerivAt (fun θ => ∫ s in (0:ℝ)..T θ φ, P s θ φ) (MP' θ φ) θ := by
    intro θ φ
    have h := hasDerivAt_moving (F := fun θ s => P s θ φ) (hPslice φ) (hTθ θ φ)
    simp only [hpdxP] at h
    exact h
  have hdW : ∀ θ φ, HasDerivAt (fun φ => ∫ s in (0:ℝ)..T θ φ, W s θ φ) (MW' θ φ) φ := by
    intro θ φ
    have h := hasDerivAt_moving (F := fun φ s => W s θ φ) (hWslice θ) (hTφ θ φ)
    simp only [hpdxW] at h
    exact h
  have hPc := hP.continuous
  have hWc := hW.continuous
  have hcI1 : Continuous fun p : ℝ × ℝ => ∫ s in (0:ℝ)..T p.1 p.2, Pθ s p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) s => Pθ s p.1 p.2)
      (hPθc.comp (continuous_snd.prodMk ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_fst)))) hTc
  have hcI2 : Continuous fun p : ℝ × ℝ => ∫ s in (0:ℝ)..T p.1 p.2, Wφ s p.1 p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) s => Wφ s p.1 p.2)
      (hWφc.comp (continuous_snd.prodMk ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_fst)))) hTc
  have hcB1 : Continuous fun p : ℝ × ℝ => Tθ p.1 p.2 * P (T p.1 p.2) p.1 p.2 :=
    hTθc.mul (hPc.comp (hTc.prodMk (continuous_fst.prodMk continuous_snd)))
  have hcB2 : Continuous fun p : ℝ × ℝ => Tφ p.1 p.2 * W (T p.1 p.2) p.1 p.2 :=
    hTφc.mul (hWc.comp (hTc.prodMk (continuous_fst.prodMk continuous_snd)))
  have key := SphereCalculus.stokes_coord
    (P := fun θ φ => ∫ s in (0:ℝ)..T θ φ, P s θ φ)
    (W := fun θ φ => ∫ s in (0:ℝ)..T θ φ, W s θ φ) (P' := MP') (W' := MW')
    hdP hdW (hcI1.add hcB1) (hcI2.add hcB2)
    (fun φ => by simp [hP0]) (fun φ => by simp [hPπ])
    (fun θ => by simp only [hTper, hWper])
  -- split the integrand
  have hsliceP : ∀ θ φ, IntervalIntegrable (fun s => Pθ s θ φ) volume 0 (T θ φ) := fun θ φ =>
    (hPθc.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (θ, φ)))
      ).intervalIntegrable _ _
  have hsliceW : ∀ θ φ, IntervalIntegrable (fun s => Wφ s θ φ) volume 0 (T θ φ) := fun θ φ =>
    (hWφc.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (θ, φ)))
      ).intervalIntegrable _ _
  have hcI : Continuous fun p : ℝ × ℝ => ∫ s in (0:ℝ)..T p.1 p.2, (Pθ s p.1 p.2 + Wφ s p.1 p.2) :=
    (hcI1.add hcI2).congr fun p => (intervalIntegral.integral_add (hsliceP p.1 p.2)
      (hsliceW p.1 p.2)).symm
  have hcB : Continuous fun p : ℝ × ℝ =>
      Tθ p.1 p.2 * P (T p.1 p.2) p.1 p.2 + Tφ p.1 p.2 * W (T p.1 p.2) p.1 p.2 := hcB1.add hcB2
  have e : ∀ θ φ, MP' θ φ + MW' θ φ =
      (∫ s in (0:ℝ)..T θ φ, (Pθ s θ φ + Wφ s θ φ)) +
        (Tθ θ φ * P (T θ φ) θ φ + Tφ θ φ * W (T θ φ) θ φ) := by
    intro θ φ
    simp only [hMP', hMW', intervalIntegral.integral_add (hsliceP θ φ) (hsliceW θ φ)]
    ring
  simp_rw [e] at key
  have hφint : ∀ {G : ℝ × ℝ → ℝ}, Continuous G → ∀ θ : ℝ,
      IntervalIntegrable (fun φ => G (θ, φ)) volume 0 (2 * π) := fun {G} hG θ =>
    (hG.comp ((continuous_const : Continuous fun _ : ℝ => θ).prodMk continuous_id)
      ).intervalIntegrable _ _
  have hθint : ∀ {G : ℝ × ℝ → ℝ}, Continuous G →
      IntervalIntegrable (fun θ => ∫ φ in (0:ℝ)..2 * π, G (θ, φ)) volume 0 π := fun {G} hG =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => G (θ, φ)) (hG.comp (continuous_fst.prodMk continuous_snd)) _ _
      ).intervalIntegrable _ _
  have hsplit1 : ∀ θ, ∫ φ in (0:ℝ)..2 * π, ((∫ s in (0:ℝ)..T θ φ, (Pθ s θ φ + Wφ s θ φ)) +
      (Tθ θ φ * P (T θ φ) θ φ + Tφ θ φ * W (T θ φ) θ φ)) =
      (∫ φ in (0:ℝ)..2 * π, ∫ s in (0:ℝ)..T θ φ, (Pθ s θ φ + Wφ s θ φ)) +
        ∫ φ in (0:ℝ)..2 * π, (Tθ θ φ * P (T θ φ) θ φ + Tφ θ φ * W (T θ φ) θ φ) := fun θ =>
    intervalIntegral.integral_add (hφint hcI θ) (hφint hcB θ)
  have i1 : IntervalIntegrable
      (fun θ => ∫ φ in (0:ℝ)..2 * π, ∫ s in (0:ℝ)..T θ φ, (Pθ s θ φ + Wφ s θ φ)) volume 0 π :=
    hθint hcI
  have i2 : IntervalIntegrable
      (fun θ => ∫ φ in (0:ℝ)..2 * π, (Tθ θ φ * P (T θ φ) θ φ + Tφ θ φ * W (T θ φ) θ φ))
      volume 0 π := hθint hcB
  rw [intervalIntegral.integral_congr (fun θ _ => hsplit1 θ),
    intervalIntegral.integral_add i1 i2] at key
  linarith

/-! ### Coordinate calculus on the sky rectangle -/

/-- Joint continuity of a sky field `F(θ, φ)`. -/
def C2 (F : ℝ → ℝ → ℝ) : Prop := Continuous fun p : ℝ × ℝ => F p.1 p.2

/-- Joint continuity of a field `G(s, θ, φ)` on the cylinder. -/
def C3 (G : ℝ → ℝ → ℝ → ℝ) : Prop := Continuous fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2

/-- The coordinate integral `∫_0^π ∫_0^{2π} F dφ dθ`. -/
def I2 (F : ℝ → ℝ → ℝ) : ℝ := ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, F θ φ

lemma C2.slice {F : ℝ → ℝ → ℝ} (hF : C2 F) (θ : ℝ) : Continuous fun φ => F θ φ :=
  hF.comp ((continuous_const : Continuous fun _ : ℝ => θ).prodMk continuous_id)

lemma C2.outer {F : ℝ → ℝ → ℝ} (hF : C2 F) : Continuous fun θ => ∫ φ in (0:ℝ)..2 * π, F θ φ :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := F)
    (hF.comp (continuous_fst.prodMk continuous_snd)) _ _

lemma C3.slice {G : ℝ → ℝ → ℝ → ℝ} (hG : C3 G) (θ φ : ℝ) : Continuous fun s => G s θ φ :=
  hG.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (θ, φ)))

/-- The sky field `(θ, φ) ↦ ∫_0^{T(θ, φ)} G(s, θ, φ) ds` is continuous. -/
lemma C2_moving {G : ℝ → ℝ → ℝ → ℝ} {T : ℝ → ℝ → ℝ} (hG : C3 G) (hT : C2 T) :
    C2 fun θ φ => ∫ s in (0:ℝ)..T θ φ, G s θ φ :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) s => G s p.1 p.2)
    (hG.comp (continuous_snd.prodMk ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_fst)))) hT

lemma C2_add {F G : ℝ → ℝ → ℝ} (hF : C2 F) (hG : C2 G) : C2 fun θ φ => F θ φ + G θ φ :=
  Continuous.add hF hG

lemma C2_sub {F G : ℝ → ℝ → ℝ} (hF : C2 F) (hG : C2 G) : C2 fun θ φ => F θ φ - G θ φ :=
  Continuous.sub hF hG

lemma I2_add {F G : ℝ → ℝ → ℝ} (hF : C2 F) (hG : C2 G) :
    I2 (fun θ φ => F θ φ + G θ φ) = I2 F + I2 G := by
  unfold I2
  rw [intervalIntegral.integral_congr (g := fun θ => (∫ φ in (0:ℝ)..2 * π, F θ φ) +
    ∫ φ in (0:ℝ)..2 * π, G θ φ) fun θ _ =>
      intervalIntegral.integral_add ((hF.slice θ).intervalIntegrable _ _)
        ((hG.slice θ).intervalIntegrable _ _)]
  exact intervalIntegral.integral_add (hF.outer.intervalIntegrable _ _)
    (hG.outer.intervalIntegrable _ _)

lemma I2_const_mul {F : ℝ → ℝ → ℝ} (c : ℝ) : I2 (fun θ φ => c * F θ φ) = c * I2 F := by
  unfold I2
  simp only [intervalIntegral.integral_const_mul]

lemma I2_sub {F G : ℝ → ℝ → ℝ} (hF : C2 F) (hG : C2 G) :
    I2 (fun θ φ => F θ φ - G θ φ) = I2 F - I2 G := by
  have hG' : C2 fun θ φ => -1 * G θ φ := (continuous_const.mul hG)
  have := I2_add hF hG'
  rw [I2_const_mul] at this
  have e : (fun θ φ => F θ φ - G θ φ) = fun θ φ => F θ φ + -1 * G θ φ := by
    funext θ φ; ring
  rw [e, this]; ring

lemma I2_congr {F G : ℝ → ℝ → ℝ} (h : ∀ θ φ, F θ φ = G θ φ) : I2 F = I2 G := by
  have : F = G := funext fun θ => funext fun φ => h θ φ
  rw [this]

/-- A coordinate divergence `∂_θ P + ∂_φ W` (with the Stokes boundary conditions). -/
structure SkyFlux (P W Pθ Wφ : ℝ → ℝ → ℝ) : Prop where
  hP : ∀ θ φ, HasDerivAt (fun θ => P θ φ) (Pθ θ φ) θ
  hW : ∀ θ φ, HasDerivAt (fun φ => W θ φ) (Wφ θ φ) φ
  hPc : C2 P
  hWc : C2 W
  hPθc : C2 Pθ
  hWφc : C2 Wφ
  hP0 : ∀ φ, P 0 φ = 0
  hPπ : ∀ φ, P π φ = 0
  hWper : ∀ θ, W θ (2 * π) = W θ 0

lemma SkyFlux.I2_zero {P W Pθ Wφ : ℝ → ℝ → ℝ} (h : SkyFlux P W Pθ Wφ) :
    I2 (fun θ φ => Pθ θ φ + Wφ θ φ) = 0 :=
  SphereCalculus.stokes_coord h.hP h.hW h.hPθc h.hWφc h.hP0 h.hPπ h.hWper

/-- **Integration by parts on the sky in coordinates**:
`∫∫ f (∂_θ P + ∂_φ W) = -∫∫ (f_θ P + f_φ W)` for `f` periodic in `φ`. -/
lemma SkyFlux.I2_ibp {P W Pθ Wφ f fθ fφ : ℝ → ℝ → ℝ} (h : SkyFlux P W Pθ Wφ)
    (hf : ∀ θ φ, HasDerivAt (fun θ => f θ φ) (fθ θ φ) θ)
    (hf' : ∀ θ φ, HasDerivAt (fun φ => f θ φ) (fφ θ φ) φ) (hfc : C2 f) (hfθc : C2 fθ)
    (hfφc : C2 fφ) (hfper : ∀ θ, f θ (2 * π) = f θ 0) :
    I2 (fun θ φ => f θ φ * (Pθ θ φ + Wφ θ φ)) =
      -I2 (fun θ φ => fθ θ φ * P θ φ + fφ θ φ * W θ φ) := by
  have key := SphereCalculus.stokes_coord (P := fun θ φ => f θ φ * P θ φ)
    (W := fun θ φ => f θ φ * W θ φ)
    (P' := fun θ φ => fθ θ φ * P θ φ + f θ φ * Pθ θ φ)
    (W' := fun θ φ => fφ θ φ * W θ φ + f θ φ * Wφ θ φ)
    (fun θ φ => (hf θ φ).mul (h.hP θ φ)) (fun θ φ => (hf' θ φ).mul (h.hW θ φ))
    ((hfθc.mul h.hPc).add (hfc.mul h.hPθc)) ((hfφc.mul h.hWc).add (hfc.mul h.hWφc))
    (fun φ => by simp [h.hP0]) (fun φ => by simp [h.hPπ])
    (fun θ => by simp only [hfper, h.hWper])
  have hA : C2 fun θ φ => fθ θ φ * P θ φ + fφ θ φ * W θ φ :=
    (hfθc.mul h.hPc).add (hfφc.mul h.hWc)
  have hB : C2 fun θ φ => f θ φ * (Pθ θ φ + Wφ θ φ) := hfc.mul (h.hPθc.add h.hWφc)
  have e : I2 (fun θ φ => (fθ θ φ * P θ φ + f θ φ * Pθ θ φ) + (fφ θ φ * W θ φ + f θ φ * Wφ θ φ)) =
      I2 (fun θ φ => fθ θ φ * P θ φ + fφ θ φ * W θ φ) +
        I2 (fun θ φ => f θ φ * (Pθ θ φ + Wφ θ φ)) := by
    rw [← I2_add hA hB]; exact I2_congr fun θ φ => by ring
  have : I2 (fun θ φ => (fθ θ φ * P θ φ + f θ φ * Pθ θ φ) + (fφ θ φ * W θ φ + f θ φ * Wφ θ φ)) = 0 :=
    key
  linarith

/-! ### The cosmological balance (`lem:balance`) -/

/-- The round tangent plane at a sky point, for the graph one-forms `Z`, `du`, `dR₁`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- **A moving-break datum for `lem:balance`**, in sky coordinates `(θ, φ)` on the rectangle
`[0, π] × [0, 2π]` (`φ`-periodic, poles at `θ ∈ {0, π}`). Fields on the cylinder are functions of
`(s, θ, φ)`; the break `S₁ = {s = T(θ, φ)}` is a genuinely moving graph and `u = R₁ - T` with
`R₁ = r(T)`.

Every hypothesis is local (pointwise in the sky and in `s`): the cross constraint `eq:cross` along
each generator on `(0, T)`; the coordinate form of `r² div_q w dΩ = d(*_q w)` with
`dT ∧ *_q w = q(k_T, w) dA_q` at the graph; the coordinate form of `eq:gb`,
`K_q dA_q = dΩ - dη`, on each level and on the graph, with the wedge `eq:dGamma`
`k_T ∧ (η_g - η_T) = (θ|k_T|² - (qB)(k_T, k_T)) dA_{q₁}`; the graph transformation `eq:graph`;
the coordinate fluxes of `div Z` and of `∇ log R₁` together with `k_T = dR₁ - du` and
`w_g = Z - d log R₁`. The global steps (moving-limit Stokes, the Gauss–Bonnet integration against
`T` and `u`, the vanishing of the graph Laplacian, the tail cost `1/3` and the cosmological
identity) are proved in `balance`. -/
structure BalanceDatum where
  ν : ℝ
  T : ℝ → ℝ → ℝ
  Tθ : ℝ → ℝ → ℝ
  Tφ : ℝ → ℝ → ℝ
  u : ℝ → ℝ → ℝ
  uθ : ℝ → ℝ → ℝ
  uφ : ℝ → ℝ → ℝ
  hT : ∀ θ φ, HasDerivAt (fun θ => T θ φ) (Tθ θ φ) θ
  hT' : ∀ θ φ, HasDerivAt (fun φ => T θ φ) (Tφ θ φ) φ
  hu : ∀ θ φ, HasDerivAt (fun θ => u θ φ) (uθ θ φ) θ
  hu' : ∀ θ φ, HasDerivAt (fun φ => u θ φ) (uφ θ φ) φ
  hTc : C2 T
  hTθc : C2 Tθ
  hTφc : C2 Tφ
  huc : C2 u
  huθc : C2 uθ
  huφc : C2 uφ
  hTper : ∀ θ, T θ (2 * π) = T θ 0
  huper : ∀ θ, u θ (2 * π) = u θ 0
  hTpos : ∀ θ φ, 0 < T θ φ
  hR1 : ∀ θ φ, 0 < T θ φ + u θ φ
  /-- the radial fields `r, p, K_q, div_q w, |w|_q², e` on the cylinder -/
  r : ℝ → ℝ → ℝ → ℝ
  p : ℝ → ℝ → ℝ → ℝ
  Kq : ℝ → ℝ → ℝ → ℝ
  divw : ℝ → ℝ → ℝ → ℝ
  wq2 : ℝ → ℝ → ℝ → ℝ
  e : ℝ → ℝ → ℝ → ℝ
  hrc : C3 r
  hpc : C3 p
  hKqc : C3 Kq
  hdivwc : C3 divw
  hwq2c : C3 wq2
  hec : C3 e
  /-- `eq:cross`: `(r² p)' = r²(-K_q + div_q w + |w|_q² + e - 3ν)` on `(0, T)` -/
  hcross : ∀ θ φ, ∀ s ∈ Ioo 0 (T θ φ), HasDerivAt (fun s => r s θ φ ^ 2 * p s θ φ)
    (r s θ φ ^ 2 * (-Kq s θ φ + divw s θ φ + wq2 s θ φ + e s θ φ - 3 * ν)) s
  /-- `r(T) = R₁` -/
  hrT : ∀ θ φ, r (T θ φ) θ φ = T θ φ + u θ φ
  /-- the coordinate flux of `*_q w` on each level: `sin θ r² div_q w = ∂_θ P_w + ∂_φ W_w` -/
  Pw : ℝ → ℝ → ℝ → ℝ
  Ww : ℝ → ℝ → ℝ → ℝ
  Pwθ : ℝ → ℝ → ℝ → ℝ
  Wwφ : ℝ → ℝ → ℝ → ℝ
  hPw : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => Pw q.1 q.2.1 q.2.2)
  hWw : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => Ww q.1 q.2.1 q.2.2)
  hPwθ : ∀ s θ φ, HasDerivAt (fun θ => Pw s θ φ) (Pwθ s θ φ) θ
  hWwφ : ∀ s θ φ, HasDerivAt (fun φ => Ww s θ φ) (Wwφ s θ φ) φ
  hPwθc : C3 Pwθ
  hWwφc : C3 Wwφ
  hPw0 : ∀ s φ, Pw s 0 φ = 0
  hPwπ : ∀ s φ, Pw s π φ = 0
  hWwper : ∀ s θ, Ww s θ (2 * π) = Ww s θ 0
  hdivw : ∀ s θ φ, sin θ * (r s θ φ ^ 2 * divw s θ φ) = Pwθ s θ φ + Wwφ s θ φ
  /-- `q(k_T, w)` at the graph, with `dT ∧ *_q w = q(k_T, w) dA_q` -/
  wk : ℝ → ℝ → ℝ
  hwkc : C2 wk
  hwk : ∀ θ φ, Tθ θ φ * Pw (T θ φ) θ φ + Tφ θ φ * Ww (T θ φ) θ φ =
    sin θ * ((T θ φ + u θ φ) ^ 2 * wk θ φ)
  /-- the relative connection form `η` of the levels (`eq:gb`) -/
  Pη : ℝ → ℝ → ℝ → ℝ
  Wη : ℝ → ℝ → ℝ → ℝ
  Pηθ : ℝ → ℝ → ℝ → ℝ
  Wηφ : ℝ → ℝ → ℝ → ℝ
  hPη : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => Pη q.1 q.2.1 q.2.2)
  hWη : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => Wη q.1 q.2.1 q.2.2)
  hPηθ : ∀ s θ φ, HasDerivAt (fun θ => Pη s θ φ) (Pηθ s θ φ) θ
  hWηφ : ∀ s θ φ, HasDerivAt (fun φ => Wη s θ φ) (Wηφ s θ φ) φ
  hPηθc : C3 Pηθ
  hWηφc : C3 Wηφ
  hPη0 : ∀ s φ, Pη s 0 φ = 0
  hPηπ : ∀ s φ, Pη s π φ = 0
  hWηper : ∀ s θ, Wη s θ (2 * π) = Wη s θ 0
  hgb : ∀ s θ φ, sin θ * (r s θ φ ^ 2 * Kq s θ φ) = sin θ - (Pηθ s θ φ + Wηφ s θ φ)
  /-- the graph `S₁`: curvature `K_{q₁}`, `p_g`, `div_γ Z`, `|k_T|_γ²`, `(qB)(k_T, k_T)` -/
  Kg : ℝ → ℝ → ℝ
  pg : ℝ → ℝ → ℝ
  divZ : ℝ → ℝ → ℝ
  k2 : ℝ → ℝ → ℝ
  bkk : ℝ → ℝ → ℝ
  hKgc : C2 Kg
  hpgc : C2 pg
  hdivZc : C2 divZ
  hk2c : C2 k2
  hbkkc : C2 bkk
  /-- the relative connection form `η_g` of the graph metric `q₁ = R₁² γ` (`eq:gb` on `S₁`) -/
  Pg : ℝ → ℝ → ℝ
  Wg : ℝ → ℝ → ℝ
  Pgθ : ℝ → ℝ → ℝ
  Wgφ : ℝ → ℝ → ℝ
  hg : SkyFlux Pg Wg Pgθ Wgφ
  hgbg : ∀ θ φ, sin θ * ((T θ φ + u θ φ) ^ 2 * Kg θ φ) = sin θ - (Pgθ θ φ + Wgφ θ φ)
  /-- `eq:dGamma` wedged with `k_T`: `k_T ∧ (η_g - η_T) = (θ|k_T|² - (qB)(k_T, k_T)) dA_{q₁}` -/
  hdGamma : ∀ θ φ, Tθ θ φ * (Pg θ φ - Pη (T θ φ) θ φ) + Tφ θ φ * (Wg θ φ - Wη (T θ φ) θ φ) =
    sin θ * ((T θ φ + u θ φ) ^ 2 * (2 * k2 θ φ / (T θ φ + u θ φ) ^ 3 - bkk θ φ))
  /-- the graph Laplacian `R₁² Δ_{q₁} T = Δ_γ T`, a coordinate divergence -/
  lapT : ℝ → ℝ → ℝ
  PL : ℝ → ℝ → ℝ
  WL : ℝ → ℝ → ℝ
  PLθ : ℝ → ℝ → ℝ
  WLφ : ℝ → ℝ → ℝ
  hL : SkyFlux PL WL PLθ WLφ
  hlapc : C2 lapT
  hlap : ∀ θ φ, sin θ * lapT θ φ = PLθ θ φ + WLφ θ φ
  /-- `eq:graph`: `R₁² p_g = R₁² p(T) + R₁² Δ_{q₁}T + 2R₁² w·k_T - R₁² θ|k_T|²/2` -/
  hgraph : ∀ θ φ, (T θ φ + u θ φ) ^ 2 * pg θ φ =
    (T θ φ + u θ φ) ^ 2 * p (T θ φ) θ φ + lapT θ φ + 2 * (T θ φ + u θ φ) ^ 2 * wk θ φ -
      k2 θ φ / (T θ φ + u θ φ)
  /-- the round one-forms `Z`, `du`, `dR₁` at the graph (orthonormal frame components) -/
  Z : ℝ → ℝ → E2
  du : ℝ → ℝ → E2
  dR1 : ℝ → ℝ → E2
  hZc : Continuous fun q : ℝ × ℝ => Z q.1 q.2
  hduc : Continuous fun q : ℝ × ℝ => du q.1 q.2
  hdR1c : Continuous fun q : ℝ × ℝ => dR1 q.1 q.2
  /-- the coordinate flux of `Z`: `sin θ div_γ Z = ∂_θ P_Z + ∂_φ W_Z` -/
  PZ : ℝ → ℝ → ℝ
  WZ : ℝ → ℝ → ℝ
  PZθ : ℝ → ℝ → ℝ
  WZφ : ℝ → ℝ → ℝ
  hZ : SkyFlux PZ WZ PZθ WZφ
  hdivZ : ∀ θ φ, sin θ * divZ θ φ = PZθ θ φ + WZφ θ φ
  /-- `(P_Z, W_Z)` is the coordinate flux of `Z`: `∂_θ R₁ P_Z + ∂_φ R₁ W_Z = sin θ ⟨dR₁, Z⟩` -/
  hgZ : ∀ θ φ, (Tθ θ φ + uθ θ φ) * PZ θ φ + (Tφ θ φ + uφ θ φ) * WZ θ φ =
    sin θ * inner ℝ (dR1 θ φ) (Z θ φ)
  /-- `η_g` is the coordinate flux of `∇ log R₁`: `∂_θ u P_g + ∂_φ u W_g = sin θ ⟨du, dR₁⟩/R₁` -/
  hgu : ∀ θ φ, uθ θ φ * Pg θ φ + uφ θ φ * Wg θ φ =
    sin θ * (inner ℝ (du θ φ) (dR1 θ φ) / (T θ φ + u θ φ))
  /-- `k_T = dR₁ - du` -/
  hk2 : ∀ θ φ, k2 θ φ = ‖dR1 θ φ - du θ φ‖ ^ 2
  /-- `w_g = w - B* k_T = Z - d log R₁`, paired with `k_T` -/
  hwg : ∀ θ φ, (T θ φ + u θ φ) ^ 2 * (wk θ φ - bkk θ φ) =
    inner ℝ (Z θ φ - (1 / (T θ φ + u θ φ)) • dR1 θ φ) (dR1 θ φ - du θ φ)

namespace BalanceDatum

variable (D : BalanceDatum)

/-- `R₁ = T + u`. -/
def R1 (θ φ : ℝ) : ℝ := D.T θ φ + D.u θ φ

/-- Twice the observed energy, `2𝓔 = ⟨R₁³(F_{1/3} + ν)⟩` with
`R₁³ F_{1/3} = R₁³ K_{q₁} + R₁² p_g + R₁ div_γ Z + R₁|Z|_γ²/3` (`eq:mass`, `θ = 2/R₁`). -/
def En2 : ℝ := ∫ ω, (D.R1 ω.1 ω.2 ^ 3 * D.Kg ω.1 ω.2 + D.R1 ω.1 ω.2 ^ 2 * D.pg ω.1 ω.2 +
  D.R1 ω.1 ω.2 * D.divZ ω.1 ω.2 + D.R1 ω.1 ω.2 * ‖D.Z ω.1 ω.2‖ ^ 2 / 3 +
  D.ν * D.R1 ω.1 ω.2 ^ 3) ∂SphereCalculus.skyProb

/-- **`eq:flat`**: `2𝓔_* = ⟨u + r_i² p₀ + ∫_0^∞ (|w|_h² + r² e)⟩`, where on `[0, T]` the integrand is
`r²(|w|_q² + e)` and on the appended tail `|w|_h² = |R₁² Z/(s+u)² - du/(s+u)|²`, `e = 0`. -/
def Estar2 : ℝ := ∫ ω, (D.u ω.1 ω.2 + D.r 0 ω.1 ω.2 ^ 2 * D.p 0 ω.1 ω.2 +
  (∫ s in (0:ℝ)..D.T ω.1 ω.2, D.r s ω.1 ω.2 ^ 2 * (D.wq2 s ω.1 ω.2 + D.e s ω.1 ω.2)) +
  ∫ s in Ioi (D.T ω.1 ω.2), ‖((D.T ω.1 ω.2 + D.u ω.1 ω.2) ^ 2 / (s + D.u ω.1 ω.2) ^ 2) •
    D.Z ω.1 ω.2 - (1 / (s + D.u ω.1 ω.2)) • D.du ω.1 ω.2‖ ^ 2) ∂SphereCalculus.skyProb

/-- The cosmological moment `⟨u³ + 3 ∫_0^T ((s + u)² - r²)⟩`. -/
def cosmo : ℝ := ∫ ω, (D.u ω.1 ω.2 ^ 3 +
  3 * ∫ s in (0:ℝ)..D.T ω.1 ω.2, ((s + D.u ω.1 ω.2) ^ 2 - D.r s ω.1 ω.2 ^ 2))
  ∂SphereCalculus.skyProb

lemma C2_sin : C2 fun θ (_ : ℝ) => sin θ := continuous_sin.comp continuous_fst

lemma C2_R1 : C2 D.R1 := D.hTc.add D.huc

lemma R1_ne (θ φ : ℝ) : D.R1 θ φ ≠ 0 := (D.hR1 θ φ).ne'

lemma C2_inv_R1 : C2 fun θ φ => 1 / D.R1 θ φ :=
  continuous_const.div D.C2_R1 fun q => D.R1_ne q.1 q.2

/-- **`eq:movcurv`** in coordinates: `∫∫ sin θ ∫_0^T r² K_q = ∫∫ sin θ (T R₁² K_{q₁} - R₁²(θ|k_T|²
- (qB)(k_T,k_T)))`, from `eq:gb` on the levels, moving-limit Stokes, the wedge `eq:dGamma` and the
Gauss–Bonnet integration of the graph curvature against `T`. -/
theorem moving_curvature :
    I2 (fun θ φ => sin θ * ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * D.Kq s θ φ) =
      I2 (fun θ φ => sin θ * (D.T θ φ * (D.R1 θ φ ^ 2 * D.Kg θ φ))) -
        I2 (fun θ φ => sin θ * (D.R1 θ φ ^ 2 *
          (2 * D.k2 θ φ / D.R1 θ φ ^ 3 - D.bkk θ φ))) := by
  have hS : I2 (fun θ φ => ∫ s in (0:ℝ)..D.T θ φ, (D.Pηθ s θ φ + D.Wηφ s θ φ)) =
      -I2 (fun θ φ => D.Tθ θ φ * D.Pη (D.T θ φ) θ φ + D.Tφ θ φ * D.Wη (D.T θ φ) θ φ) :=
    moving_stokes D.hPη D.hWη D.hPηθ D.hWηφ D.hPηθc D.hWηφc D.hTc D.hT D.hT'
      D.hTθc D.hTφc D.hPη0 D.hPηπ D.hWηper D.hTper
  have hP3 : C3 fun s θ φ => D.Pηθ s θ φ + D.Wηφ s θ φ := D.hPηθc.add D.hWηφc
  have hTs : C2 fun θ φ => D.T θ φ * sin θ := D.hTc.mul C2_sin
  -- `sin θ ∫_0^T r² K = T sin θ - ∫_0^T (∂_θ P_η + ∂_φ W_η)`
  have h1 : ∀ θ φ, sin θ * ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * D.Kq s θ φ =
      D.T θ φ * sin θ - ∫ s in (0:ℝ)..D.T θ φ, (D.Pηθ s θ φ + D.Wηφ s θ φ) := by
    intro θ φ
    rw [← intervalIntegral.integral_const_mul]
    have : ∀ s, sin θ * (D.r s θ φ ^ 2 * D.Kq s θ φ) = sin θ - (D.Pηθ s θ φ + D.Wηφ s θ φ) :=
      fun s => D.hgb s θ φ
    simp_rw [this]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hP3.slice θ φ).intervalIntegrable _ _)]
    simp
  rw [I2_congr h1, I2_sub hTs (C2_moving hP3 D.hTc)]
  -- the graph term from `eq:dGamma` and the Gauss–Bonnet integration against `T`
  have hTP : I2 (fun θ φ => D.Tθ θ φ * D.Pg θ φ + D.Tφ θ φ * D.Wg θ φ) =
      -I2 (fun θ φ => D.T θ φ * (D.Pgθ θ φ + D.Wgφ θ φ)) :=
    (D.hg.I2_ibp D.hT D.hT' D.hTc D.hTθc D.hTφc D.hTper).symm ▸ by ring
  have h2 : ∀ θ φ, D.Tθ θ φ * D.Pη (D.T θ φ) θ φ + D.Tφ θ φ * D.Wη (D.T θ φ) θ φ =
      (D.Tθ θ φ * D.Pg θ φ + D.Tφ θ φ * D.Wg θ φ) -
        sin θ * (D.R1 θ φ ^ 2 * (2 * D.k2 θ φ / D.R1 θ φ ^ 3 - D.bkk θ φ)) := by
    intro θ φ; have := D.hdGamma θ φ; simp only [R1]; linarith
  have h3 : ∀ θ φ, D.T θ φ * (D.Pgθ θ φ + D.Wgφ θ φ) =
      D.T θ φ * sin θ - sin θ * (D.T θ φ * (D.R1 θ φ ^ 2 * D.Kg θ φ)) := by
    intro θ φ; have := D.hgbg θ φ; simp only [R1]; linear_combination (D.T θ φ) * this
  have hTg : C2 fun θ φ => D.Tθ θ φ * D.Pg θ φ + D.Tφ θ φ * D.Wg θ φ :=
    (D.hTθc.mul D.hg.hPc).add (D.hTφc.mul D.hg.hWc)
  have hK : C2 fun θ φ => sin θ * (D.R1 θ φ ^ 2 * (2 * D.k2 θ φ / D.R1 θ φ ^ 3 - D.bkk θ φ)) :=
    C2_sin.mul ((D.C2_R1.pow 2).mul (((continuous_const.mul D.hk2c).div (D.C2_R1.pow 3)
      fun q => pow_ne_zero 3 (D.R1_ne q.1 q.2)).sub D.hbkkc))
  have hTK : C2 fun θ φ => sin θ * (D.T θ φ * (D.R1 θ φ ^ 2 * D.Kg θ φ)) :=
    C2_sin.mul (D.hTc.mul ((D.C2_R1.pow 2).mul D.hKgc))
  rw [I2_congr h2, I2_sub hTg hK] at hS
  rw [I2_congr h3, I2_sub hTs hTK] at hTP
  rw [show I2 (fun θ φ => ∫ s in (0:ℝ)..D.T θ φ, (D.Pηθ s θ φ + D.Wηφ s θ φ)) =
    -(I2 (fun θ φ => D.Tθ θ φ * D.Pg θ φ + D.Tφ θ φ * D.Wg θ φ) -
      I2 (fun θ φ => sin θ * (D.R1 θ φ ^ 2 * (2 * D.k2 θ φ / D.R1 θ φ ^ 3 - D.bkk θ φ))))
    from hS, hTP]
  ring

/-! #### Pointwise ingredients -/

/-- `∫_0^T r² K_q`. -/
def Xk (θ φ : ℝ) : ℝ := ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * D.Kq s θ φ
/-- `∫_0^T r² div_q w`. -/
def Yw (θ φ : ℝ) : ℝ := ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * D.divw s θ φ
/-- `∫_0^T r² (|w|_q² + e) = ∫_0^T (|w|_h² + r² e)`. -/
def Wf (θ φ : ℝ) : ℝ := ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * (D.wq2 s θ φ + D.e s θ φ)
/-- `∫_0^T r²`. -/
def Qr (θ φ : ℝ) : ℝ := ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2
/-- `∫_0^T ((s + u)² - r²)`. -/
def Cc (θ φ : ℝ) : ℝ := ∫ s in (0:ℝ)..D.T θ φ, ((s + D.u θ φ) ^ 2 - D.r s θ φ ^ 2)

lemma C3_r2 : C3 fun s θ φ => D.r s θ φ ^ 2 := D.hrc.pow 2

lemma C3_mul {G H : ℝ → ℝ → ℝ → ℝ} (hG : C3 G) (hH : C3 H) :
    C3 fun s θ φ => G s θ φ * H s θ φ := Continuous.mul hG hH

lemma C3_add {G H : ℝ → ℝ → ℝ → ℝ} (hG : C3 G) (hH : C3 H) :
    C3 fun s θ φ => G s θ φ + H s θ φ := Continuous.add hG hH

lemma C2_Xk : C2 D.Xk := C2_moving (G := fun s θ φ => D.r s θ φ ^ 2 * D.Kq s θ φ)
  (D.C3_r2.mul D.hKqc) D.hTc
lemma C2_Yw : C2 D.Yw := C2_moving (G := fun s θ φ => D.r s θ φ ^ 2 * D.divw s θ φ)
  (D.C3_r2.mul D.hdivwc) D.hTc
lemma C2_Wf : C2 D.Wf := C2_moving (G := fun s θ φ => D.r s θ φ ^ 2 * (D.wq2 s θ φ + D.e s θ φ))
  (D.C3_r2.mul (D.hwq2c.add D.hec)) D.hTc
lemma C3_u : C3 fun (_ θ φ : ℝ) => D.u θ φ := D.huc.comp continuous_snd
lemma C2_Cc : C2 D.Cc := C2_moving (G := fun s θ φ => (s + D.u θ φ) ^ 2 - D.r s θ φ ^ 2)
  (((continuous_fst.add D.C3_u).pow 2).sub D.C3_r2) D.hTc
lemma C2_at0 {G : ℝ → ℝ → ℝ → ℝ} (hG : C3 G) : C2 fun θ φ => G 0 θ φ :=
  hG.comp ((continuous_const : Continuous fun _ : ℝ × ℝ => (0:ℝ)).prodMk
    (continuous_fst.prodMk continuous_snd))

/-- **`eq:cross` integrated along a generator** from `S₀` to the break. -/
lemma cross_int (θ φ : ℝ) :
    D.R1 θ φ ^ 2 * D.p (D.T θ φ) θ φ - D.r 0 θ φ ^ 2 * D.p 0 θ φ =
      -D.Xk θ φ + D.Yw θ φ + D.Wf θ φ - 3 * D.ν * D.Qr θ φ := by
  have hT0 := (D.hTpos θ φ).le
  have hc : ∀ (G : ℝ → ℝ → ℝ → ℝ), C3 G →
      IntervalIntegrable (fun s => G s θ φ) volume 0 (D.T θ φ) :=
    fun _ hG => (hG.slice θ φ).intervalIntegrable _ _
  have hK := hc _ (C3_mul D.C3_r2 D.hKqc)
  have hY := hc _ (C3_mul D.C3_r2 D.hdivwc)
  have hW := hc _ (C3_mul D.C3_r2 (C3_add D.hwq2c D.hec))
  have hQ := hc (fun s θ φ => D.r s θ φ ^ 2) D.C3_r2
  have hrp := C3_mul D.C3_r2 D.hpc
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hT0
    (hrp.slice θ φ).continuousOn (D.hcross θ φ)
    (hc (fun s θ φ => D.r s θ φ ^ 2 *
        (-D.Kq s θ φ + D.divw s θ φ + D.wq2 s θ φ + D.e s θ φ - 3 * D.ν))
      (D.C3_r2.mul ((((D.hKqc.neg.add D.hdivwc).add D.hwq2c).add D.hec).sub continuous_const)))
  have e : ∀ s, D.r s θ φ ^ 2 * (-D.Kq s θ φ + D.divw s θ φ + D.wq2 s θ φ + D.e s θ φ - 3 * D.ν) =
      (D.r s θ φ ^ 2 * D.divw s θ φ - D.r s θ φ ^ 2 * D.Kq s θ φ +
        D.r s θ φ ^ 2 * (D.wq2 s θ φ + D.e s θ φ)) - 3 * D.ν * D.r s θ φ ^ 2 := fun s => by ring
  simp_rw [e] at hFTC
  rw [intervalIntegral.integral_sub ((hY.sub hK).add hW) (hQ.const_mul _),
    intervalIntegral.integral_add (hY.sub hK) hW, intervalIntegral.integral_sub hY hK,
    intervalIntegral.integral_const_mul, D.hrT] at hFTC
  simp only [Xk, Yw, Wf, Qr, R1]
  linarith

/-- The vector algebra of Step 4: with `k_T = dR₁ - du` and `w_g = Z - d log R₁`,
`⟨du, d log R₁⟩ + |k_T|²/R₁ + ⟨w_g, k_T⟩ - ⟨dR₁, Z⟩ = |du|²/R₁ - ⟨Z, du⟩`. -/
lemma step4 (Z du dR : E2) {R : ℝ} (hR : R ≠ 0) :
    inner ℝ (Z - (1 / R) • dR) (dR - du) + ‖dR - du‖ ^ 2 / R - ‖du‖ ^ 2 / R +
      inner ℝ Z du + inner ℝ du dR / R - inner ℝ dR Z = 0 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    norm_sub_sq_real, real_inner_comm du dR, real_inner_comm dR Z, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  field_simp
  ring

/-- `R₁³ K_{q₁} + R₁² p_g + R₁ div_γ Z + R₁|Z|²/3 + ν R₁³ = R₁³(F_{1/3} + ν)`. -/
def LHS (θ φ : ℝ) : ℝ := D.R1 θ φ ^ 3 * D.Kg θ φ + D.R1 θ φ ^ 2 * D.pg θ φ +
  D.R1 θ φ * D.divZ θ φ + D.R1 θ φ * ‖D.Z θ φ‖ ^ 2 / 3 + D.ν * D.R1 θ φ ^ 3
/-- `u + r_i² p₀ + ∫_0^T r²(|w|_q² + e) + (|du|²/R₁ - ⟨Z, du⟩ + R₁|Z|²/3)`. -/
def RHS (θ φ : ℝ) : ℝ := D.u θ φ + D.r 0 θ φ ^ 2 * D.p 0 θ φ + D.Wf θ φ +
  (‖D.du θ φ‖ ^ 2 / D.R1 θ φ - inner ℝ (D.Z θ φ) (D.du θ φ) + D.R1 θ φ * ‖D.Z θ φ‖ ^ 2 / 3)
/-- `u³ + 3∫_0^T((s + u)² - r²)`. -/
def COS (θ φ : ℝ) : ℝ := D.u θ φ ^ 3 + 3 * D.Cc θ φ
/-- The divergence of `w`: moving-limit Stokes and `dT ∧ *_q w = q(k_T, w) dA_q`. -/
def bA (θ φ : ℝ) : ℝ := sin θ * D.Yw θ φ + sin θ * (D.R1 θ φ ^ 2 * D.wk θ φ)
/-- The curvature: `eq:movcurv`. -/
def bB (θ φ : ℝ) : ℝ := -(sin θ * D.Xk θ φ) + sin θ * (D.T θ φ * (D.R1 θ φ ^ 2 * D.Kg θ φ)) -
  sin θ * (D.R1 θ φ ^ 2 * (2 * D.k2 θ φ / D.R1 θ φ ^ 3 - D.bkk θ φ))
/-- The graph Laplacian. -/
def bC (θ φ : ℝ) : ℝ := sin θ * D.lapT θ φ
/-- `⟨u R₁² K_{q₁}⟩ = ⟨u(1 - Δ log R₁)⟩ = ⟨u + ⟨du, d log R₁⟩⟩`. -/
def bD (θ φ : ℝ) : ℝ := sin θ * (D.u θ φ * (D.R1 θ φ ^ 2 * D.Kg θ φ)) - sin θ * D.u θ φ -
  sin θ * (inner ℝ (D.du θ φ) (D.dR1 θ φ) / D.R1 θ φ)
/-- `⟨R₁ div Z⟩ = -⟨dR₁, Z⟩`. -/
def bE (θ φ : ℝ) : ℝ := sin θ * (D.R1 θ φ * D.divZ θ φ) + sin θ * inner ℝ (D.dR1 θ φ) (D.Z θ φ)

/-- **The pointwise balance**: `sin θ R₁³(F + ν)` equals `sin θ (u + r_i²p₀ + ∫(|w|_h² + r²e) +
tail cost) + ν sin θ (u³ + 3∫((s+u)² - r²))` up to the five brackets whose sky integrals vanish. -/
lemma pointwise (θ φ : ℝ) :
    sin θ * D.LHS θ φ = sin θ * D.RHS θ φ + D.ν * (sin θ * D.COS θ φ) +
      D.bA θ φ + D.bB θ φ + D.bC θ φ + D.bD θ φ + D.bE θ φ := by
  have hR := D.R1_ne θ φ
  have hcr := D.cross_int θ φ
  have hgr := D.hgraph θ φ
  have hwg := D.hwg θ φ
  have hk := D.hk2 θ φ
  have h4 := step4 (D.Z θ φ) (D.du θ φ) (D.dR1 θ φ) hR
  have hcos := FiniteInequality.cosmological_identity (T := D.T θ φ) (u := D.u θ φ)
    (r := fun s => D.r s θ φ) ((D.C3_r2.slice θ φ).intervalIntegrable _ _)
  have hdiv : D.R1 θ φ ^ 2 * (2 * D.k2 θ φ / D.R1 θ φ ^ 3) = 2 * D.k2 θ φ / D.R1 θ φ := by
    field_simp
  simp only [R1] at hR hdiv
  simp only [LHS, RHS, COS, bA, bB, bC, bD, bE, R1, Qr, Cc] at *
  rw [mul_sub, hdiv]
  linear_combination sin θ * hgr + sin θ * hcr + D.ν * sin θ * hcos + sin θ * hwg +
    sin θ / (D.T θ φ + D.u θ φ) * hk + sin θ * h4

/-! #### The five vanishing brackets -/

lemma C2_Yw' : C2 fun θ φ => ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * D.divw s θ φ := D.C2_Yw
lemma C2_Xk' : C2 fun θ φ => ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * D.Kq s θ φ := D.C2_Xk

lemma C2_R1sq_wk : C2 fun θ φ => sin θ * (D.R1 θ φ ^ 2 * D.wk θ φ) :=
  C2_sin.mul ((D.C2_R1.pow 2).mul D.hwkc)

/-- The divergence of `w` integrates to zero over the moving region. -/
lemma I2_bA : I2 D.bA = 0 := by
  have hS : I2 (fun θ φ => ∫ s in (0:ℝ)..D.T θ φ, (D.Pwθ s θ φ + D.Wwφ s θ φ)) =
      -I2 (fun θ φ => D.Tθ θ φ * D.Pw (D.T θ φ) θ φ + D.Tφ θ φ * D.Ww (D.T θ φ) θ φ) :=
    moving_stokes D.hPw D.hWw D.hPwθ D.hWwφ D.hPwθc D.hWwφc D.hTc D.hT D.hT'
      D.hTθc D.hTφc D.hPw0 D.hPwπ D.hWwper D.hTper
  have h1 : ∀ θ φ, ∫ s in (0:ℝ)..D.T θ φ, (D.Pwθ s θ φ + D.Wwφ s θ φ) = sin θ * D.Yw θ φ := by
    intro θ φ
    rw [Yw, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => (D.hdivw s θ φ).symm
  have h2 : ∀ θ φ, D.Tθ θ φ * D.Pw (D.T θ φ) θ φ + D.Tφ θ φ * D.Ww (D.T θ φ) θ φ =
      sin θ * (D.R1 θ φ ^ 2 * D.wk θ φ) := fun θ φ => D.hwk θ φ
  rw [I2_congr h1, I2_congr h2] at hS
  have hY : C2 fun θ φ => sin θ * D.Yw θ φ := C2_sin.mul D.C2_Yw
  rw [show D.bA = fun θ φ => sin θ * D.Yw θ φ + sin θ * (D.R1 θ φ ^ 2 * D.wk θ φ) from rfl,
    I2_add hY D.C2_R1sq_wk, hS]
  ring

lemma C2_K3 : C2 fun θ φ => sin θ * (D.R1 θ φ ^ 2 * (2 * D.k2 θ φ / D.R1 θ φ ^ 3 - D.bkk θ φ)) :=
  C2_sin.mul ((D.C2_R1.pow 2).mul (((continuous_const.mul D.hk2c).div (D.C2_R1.pow 3)
    fun q => pow_ne_zero 3 (D.R1_ne q.1 q.2)).sub D.hbkkc))

lemma C2_TK : C2 fun θ φ => sin θ * (D.T θ φ * (D.R1 θ φ ^ 2 * D.Kg θ φ)) :=
  C2_sin.mul (D.hTc.mul ((D.C2_R1.pow 2).mul D.hKgc))

/-- The level curvature integrates against the moving break to the graph data (`eq:movcurv`). -/
lemma I2_bB : I2 D.bB = 0 := by
  have hX : C2 fun θ φ => sin θ * ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * D.Kq s θ φ :=
    C2_sin.mul D.C2_Xk'
  have e : ∀ θ φ, D.bB θ φ = (sin θ * (D.T θ φ * (D.R1 θ φ ^ 2 * D.Kg θ φ)) -
      sin θ * (D.R1 θ φ ^ 2 * (2 * D.k2 θ φ / D.R1 θ φ ^ 3 - D.bkk θ φ))) -
      sin θ * ∫ s in (0:ℝ)..D.T θ φ, D.r s θ φ ^ 2 * D.Kq s θ φ := by
    intro θ φ; simp only [bB, Xk]; ring
  rw [I2_congr e, I2_sub (C2_sub D.C2_TK D.C2_K3) hX, I2_sub D.C2_TK D.C2_K3, D.moving_curvature]
  ring

/-- The graph Laplacian has zero sky mean. -/
lemma I2_bC : I2 D.bC = 0 :=
  (I2_congr (F := D.bC) fun θ φ => D.hlap θ φ).trans D.hL.I2_zero

lemma C2_uPg : C2 fun θ φ => D.u θ φ * (D.Pgθ θ φ + D.Wgφ θ φ) :=
  D.huc.mul (D.hg.hPθc.add D.hg.hWφc)

lemma C2_gradu : C2 fun θ φ => D.uθ θ φ * D.Pg θ φ + D.uφ θ φ * D.Wg θ φ :=
  (D.huθc.mul D.hg.hPc).add (D.huφc.mul D.hg.hWc)

/-- Gauss–Bonnet integrated against `u`: `⟨u R₁² K_{q₁}⟩ = ⟨u + ⟨du, d log R₁⟩⟩`. -/
lemma I2_bD : I2 D.bD = 0 := by
  have hibp := D.hg.I2_ibp D.hu D.hu' D.huc D.huθc D.huφc D.huper
  have e : ∀ θ φ, D.bD θ φ = -1 * (D.u θ φ * (D.Pgθ θ φ + D.Wgφ θ φ)) -
      (D.uθ θ φ * D.Pg θ φ + D.uφ θ φ * D.Wg θ φ) := by
    intro θ φ
    have h1 := D.hgbg θ φ
    have h2 := D.hgu θ φ
    simp only [bD, R1]
    linear_combination D.u θ φ * h1 + h2
  have hc : C2 fun θ φ => -1 * (D.u θ φ * (D.Pgθ θ φ + D.Wgφ θ φ)) :=
    continuous_const.mul D.C2_uPg
  rw [I2_congr e, I2_sub hc D.C2_gradu, I2_const_mul, hibp]
  ring

lemma C2_R1div : C2 fun θ φ => D.R1 θ φ * (D.PZθ θ φ + D.WZφ θ φ) :=
  D.C2_R1.mul (D.hZ.hPθc.add D.hZ.hWφc)

lemma C2_gradR : C2 fun θ φ => (D.Tθ θ φ + D.uθ θ φ) * D.PZ θ φ +
    (D.Tφ θ φ + D.uφ θ φ) * D.WZ θ φ :=
  ((D.hTθc.add D.huθc).mul D.hZ.hPc).add ((D.hTφc.add D.huφc).mul D.hZ.hWc)

/-- Integration by parts of `div Z` against `R₁`: `⟨R₁ div_γ Z⟩ = -⟨dR₁, Z⟩`. -/
lemma I2_bE : I2 D.bE = 0 := by
  have hibp := D.hZ.I2_ibp (f := D.R1) (fθ := fun θ φ => D.Tθ θ φ + D.uθ θ φ)
    (fφ := fun θ φ => D.Tφ θ φ + D.uφ θ φ) (fun θ φ => (D.hT θ φ).fun_add (D.hu θ φ))
    (fun θ φ => (D.hT' θ φ).fun_add (D.hu' θ φ)) D.C2_R1 (D.hTθc.add D.huθc)
    (D.hTφc.add D.huφc) (fun θ => by simp only [R1, D.hTper, D.huper])
  have e : ∀ θ φ, D.bE θ φ = D.R1 θ φ * (D.PZθ θ φ + D.WZφ θ φ) +
      ((D.Tθ θ φ + D.uθ θ φ) * D.PZ θ φ + (D.Tφ θ φ + D.uφ θ φ) * D.WZ θ φ) := by
    intro θ φ
    rw [D.hgZ θ φ, ← D.hdivZ θ φ]
    simp only [bE]; ring
  rw [I2_congr e, I2_add D.C2_R1div D.C2_gradR, hibp]
  ring

/-! #### Continuity of the sky integrands -/

lemma C2_LHS : C2 D.LHS :=
  (((((D.C2_R1.pow 3).mul D.hKgc).add ((D.C2_R1.pow 2).mul D.hpgc)).add
    (D.C2_R1.mul D.hdivZc)).add ((D.C2_R1.mul (D.hZc.norm.pow 2)).div_const 3)).add
    (continuous_const.mul (D.C2_R1.pow 3))

lemma C2_tail : C2 fun θ φ => ‖D.du θ φ‖ ^ 2 / D.R1 θ φ - inner ℝ (D.Z θ φ) (D.du θ φ) +
    D.R1 θ φ * ‖D.Z θ φ‖ ^ 2 / 3 :=
  ((((D.hduc.norm.pow 2).div D.C2_R1 fun q => D.R1_ne q.1 q.2)).sub (D.hZc.inner D.hduc)).add
    ((D.C2_R1.mul (D.hZc.norm.pow 2)).div_const 3)

lemma C2_RHS : C2 D.RHS :=
  ((D.huc.add (((C2_at0 D.hrc).pow 2).mul (C2_at0 D.hpc))).add D.C2_Wf).add D.C2_tail

lemma C2_COS : C2 D.COS := (D.huc.pow 3).add (continuous_const.mul D.C2_Cc)

lemma C2_bA : C2 D.bA := (C2_sin.mul D.C2_Yw).add D.C2_R1sq_wk
lemma C2_bB : C2 D.bB := (((C2_sin.mul D.C2_Xk).neg).add D.C2_TK).sub D.C2_K3
lemma C2_bC : C2 D.bC := C2_sin.mul D.hlapc
lemma C2_bD : C2 D.bD :=
  ((C2_sin.mul (D.huc.mul ((D.C2_R1.pow 2).mul D.hKgc))).sub (C2_sin.mul D.huc)).sub
    (C2_sin.mul ((D.hduc.inner D.hdR1c).div D.C2_R1 fun q => D.R1_ne q.1 q.2))
lemma C2_bE : C2 D.bE := (C2_sin.mul (D.C2_R1.mul D.hdivZc)).add (C2_sin.mul (D.hdR1c.inner D.hZc))

/-- A sky average of a continuous coordinate field is `(4π)⁻¹ ∫∫ sin θ F`. -/
lemma skyProb_I2 {F : ℝ → ℝ → ℝ} (hF : C2 F) :
    ∫ ω, F ω.1 ω.2 ∂SphereCalculus.skyProb = (4 * π)⁻¹ * I2 fun θ φ => sin θ * F θ φ :=
  SphereCalculus.integral_skyProb (F := fun ω : ℝ × ℝ => F ω.1 ω.2) hF.continuousOn

lemma En2_eq : D.En2 = (4 * π)⁻¹ * I2 fun θ φ => sin θ * D.LHS θ φ := skyProb_I2 D.C2_LHS

lemma Estar2_eq : D.Estar2 = (4 * π)⁻¹ * I2 fun θ φ => sin θ * D.RHS θ φ := by
  rw [← skyProb_I2 D.C2_RHS, Estar2]
  congr 1
  funext ω
  rw [FiniteInequality.terminal_cost _ _ (D.hR1 ω.1 ω.2)]
  rfl

lemma cosmo_eq : D.cosmo = (4 * π)⁻¹ * I2 fun θ φ => sin θ * D.COS θ φ := skyProb_I2 D.C2_COS

/-- **`lem:balance`** (`eq:balance`, `eq:flat`) for a genuinely moving break `S₁ = {s = T}`:
`2𝓔 = 2𝓔_* + ν⟨u³ + 3∫_0^T((s + u)² - r²)⟩`. -/
theorem balance : D.En2 = D.Estar2 + D.ν * D.cosmo := by
  have hsR : C2 fun θ φ => sin θ * D.RHS θ φ := C2_sin.mul D.C2_RHS
  have hsC : C2 fun θ φ => D.ν * (sin θ * D.COS θ φ) :=
    continuous_const.mul (C2_sin.mul D.C2_COS)
  have h := I2_congr D.pointwise
  have h1 := C2_add hsR hsC
  have h2 := C2_add h1 D.C2_bA
  have h3 := C2_add h2 D.C2_bB
  have h4 := C2_add h3 D.C2_bC
  have h5 := C2_add h4 D.C2_bD
  rw [I2_add h5 D.C2_bE, I2_add h4 D.C2_bD, I2_add h3 D.C2_bC, I2_add h2 D.C2_bB,
    I2_add h1 D.C2_bA,
    I2_add hsR hsC, I2_const_mul, D.I2_bA, D.I2_bB, D.I2_bC, D.I2_bD, D.I2_bE] at h
  rw [D.En2_eq, D.Estar2_eq, D.cosmo_eq, h]
  ring

/-- **`lem:balance`, "in particular"**: under the cone comparison `r ≤ s + u` on `[0, T]` and the
area bound `a∘² ≤ ⟨u²⟩`, `2𝓔 ≥ 2𝓔_* + ν a∘³` for `ν ≥ 0`, `u ≥ 0`. -/
theorem balance_ge (hν : 0 ≤ D.ν) (hu : ∀ θ φ, 0 ≤ D.u θ φ)
    (hr : ∀ θ φ, ∀ s ∈ Icc 0 (D.T θ φ), D.r s θ φ ^ 2 ≤ (s + D.u θ φ) ^ 2) {aC : ℝ}
    (haC : 0 ≤ aC) (hmean : aC ^ 2 ≤ ∫ ω, D.u ω.1 ω.2 ^ 2 ∂SphereCalculus.skyProb) :
    D.Estar2 + D.ν * aC ^ 3 ≤ D.En2 := by
  have hu2 : C2 fun θ φ => D.u θ φ ^ 2 := D.huc.pow 2
  have hu3 : C2 fun θ φ => D.u θ φ ^ 3 := D.huc.pow 3
  have hcc : C2 fun θ φ => 3 * D.Cc θ φ := continuous_const.mul D.C2_Cc
  have i3 : Integrable (fun ω : ℝ × ℝ => D.u ω.1 ω.2 ^ 3) SphereCalculus.skyProb :=
    SphereCalculus.integrable_skyProb hu3.continuousOn
  have icc : Integrable (fun ω : ℝ × ℝ => 3 * D.Cc ω.1 ω.2) SphereCalculus.skyProb :=
    SphereCalculus.integrable_skyProb hcc.continuousOn
  have hcube := FiniteInequality.cube_mean_ge (P := SphereCalculus.skyProb)
    (u := fun ω : ℝ × ℝ => D.u ω.1 ω.2) haC (fun ω => hu ω.1 ω.2)
    (SphereCalculus.integrable_skyProb hu2.continuousOn) i3 hmean
  have hpos : 0 ≤ ∫ ω, 3 * D.Cc ω.1 ω.2 ∂SphereCalculus.skyProb := by
    refine integral_nonneg fun ω => mul_nonneg (by norm_num) ?_
    exact intervalIntegral.integral_nonneg (D.hTpos ω.1 ω.2).le fun s hs =>
      sub_nonneg.2 (hr ω.1 ω.2 s hs)
  have hcos : D.cosmo = (∫ ω, D.u ω.1 ω.2 ^ 3 ∂SphereCalculus.skyProb) +
      ∫ ω, 3 * D.Cc ω.1 ω.2 ∂SphereCalculus.skyProb := by
    rw [← integral_add i3 icc]; rfl
  rw [D.balance, hcos]
  nlinarith [mul_le_mul_of_nonneg_left hcube hν, mul_nonneg hν hpos]

end BalanceDatum

end Moving

/-! ## Non-vacuity witnesses -/

section Witnesses

/-! ### A moving break on the Schwarzschild–AdS cone

The cone `r = s + 1` of SAdS with `m = 1/2`, `ν = 1`, `w = 0`, `e = 0`, `u = 1`, cut at the genuinely
non-constant break `T(θ, φ) = 2 + cos θ / 2`. The graph `S₁` is the round-conformal sphere
`q₁ = R₁² γ` with `R₁ = 3 + cos θ / 2`; all graph data are computed explicitly. -/

/-- The moving break `T = 2 + cos θ / 2`. -/
def sT (θ _ : ℝ) : ℝ := 2 + cos θ / 2
/-- The graph radius `R₁ = T + 1`. -/
def sR (θ : ℝ) : ℝ := 2 + cos θ / 2 + 1
/-- The cone `r = s + 1` (extended continuously to `s < 0`). -/
def sr (s _ _ : ℝ) : ℝ := max s 0 + 1
/-- SAdS: `r² p = 2m - r - ν r³` with `m = 1/2`, `ν = 1`. -/
def sp (s θ φ : ℝ) : ℝ := (1 - sr s θ φ - sr s θ φ ^ 3) / sr s θ φ ^ 2
/-- Round levels `K_q = 1/r²`. -/
def sKq (s θ φ : ℝ) : ℝ := 1 / sr s θ φ ^ 2
/-- The connection flux of `q₁`: `P_g = sin θ ∂_θ log R₁`. -/
def sPg (θ _ : ℝ) : ℝ := -(sin θ ^ 2) / (2 * sR θ)
/-- `∂_θ P_g`. -/
def sPgθ (θ _ : ℝ) : ℝ := -(sin θ * cos θ) / sR θ - sin θ ^ 3 / (4 * sR θ ^ 2)
/-- `K_{q₁} = (1 - Δ_γ log R₁)/R₁²`. -/
def sKg (θ _ : ℝ) : ℝ := (1 + cos θ / sR θ + sin θ ^ 2 / (4 * sR θ ^ 2)) / sR θ ^ 2
/-- The unit frame vector `e_θ`. -/
def sv : E2 := EuclideanSpace.single 0 1
/-- `dR₁ = ∂_θ R₁ e_θ = -(sin θ/2) e_θ`. -/
def sdR (θ _ : ℝ) : E2 := (-sin θ / 2) • sv
/-- `|k_T|² = |dR₁ - du|²`. -/
def sk2 (θ φ : ℝ) : ℝ := ‖sdR θ φ - 0‖ ^ 2
/-- `(qB)(k_T, k_T)`, fixed by `w_g = Z - d log R₁` with `w = 0`, `Z = 0`. -/
def sbkk (θ φ : ℝ) : ℝ := sk2 θ φ / sR θ ^ 3
/-- `p_g` from `eq:graph`. -/
def spg (θ φ : ℝ) : ℝ := sp (sT θ φ) θ φ + (-cos θ - sk2 θ φ / sR θ) / sR θ ^ 2

lemma sT_pos (θ φ : ℝ) : 0 < sT θ φ := by
  have := neg_one_le_cos θ; unfold sT; linarith
lemma sT_add (θ φ : ℝ) : sT θ φ + 1 = sR θ := rfl
lemma sR_pos (θ : ℝ) : 0 < sR θ := by
  have := neg_one_le_cos θ; unfold sR; linarith
lemma sr_pos (s θ φ : ℝ) : 0 < sr s θ φ := by
  have := le_max_right s 0; unfold sr; linarith
lemma sr_of_nonneg {s : ℝ} (hs : 0 ≤ s) (θ φ : ℝ) : sr s θ φ = s + 1 := by
  simp [sr, max_eq_left hs]

lemma sk2_eq (θ φ : ℝ) : sk2 θ φ = sin θ ^ 2 / 4 := by
  have h1 : ‖sv‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  rw [sk2, sdR, sub_zero, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs]
  ring

lemma C2_sR : C2 fun θ (_ : ℝ) => sR θ :=
  (continuous_const.add ((continuous_cos.comp continuous_fst).div_const 2)).add continuous_const

lemma C3_sr : C3 sr :=
  (continuous_fst.max continuous_const).add continuous_const

lemma hasDerivAt_sR (θ : ℝ) : HasDerivAt sR (-sin θ / 2) θ :=
  (((hasDerivAt_cos θ).div_const 2).const_add 2).add_const 1

lemma hasDerivAt_sPg (θ φ : ℝ) : HasDerivAt (fun θ => sPg θ φ) (sPgθ θ φ) θ := by
  have hR := sR_pos θ
  have h1 : HasDerivAt (fun θ => -(sin θ ^ 2)) (-(2 * sin θ * cos θ)) θ := by
    have := ((hasDerivAt_sin θ).fun_pow 2).fun_neg
    convert this using 1; push_cast; ring
  have h2 : HasDerivAt (fun θ => 2 * sR θ) (2 * (-sin θ / 2)) θ :=
    (hasDerivAt_sR θ).const_mul 2
  have h := h1.fun_div h2 (by positivity)
  refine h.congr_deriv ?_
  show _ = -(sin θ * cos θ) / sR θ - sin θ ^ 3 / (4 * sR θ ^ 2)
  field_simp
  ring

lemma skyFlux_zero : SkyFlux (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) where
  hP _ _ := hasDerivAt_const _ _
  hW _ _ := hasDerivAt_const _ _
  hPc := continuous_const
  hWc := continuous_const
  hPθc := continuous_const
  hWφc := continuous_const
  hP0 _ := rfl
  hPπ _ := rfl
  hWper _ := rfl

lemma skyFlux_sPg : SkyFlux sPg (fun _ _ => 0) sPgθ (fun _ _ => 0) where
  hP := hasDerivAt_sPg
  hW _ _ := hasDerivAt_const _ _
  hPc := by
    have h : C2 fun θ (_ : ℝ) => 2 * sR θ := continuous_const.mul C2_sR
    exact ((continuous_sin.comp continuous_fst).pow 2).neg.div h
      fun q => mul_ne_zero two_ne_zero (sR_pos q.1).ne'
  hWc := continuous_const
  hPθc := by
    have h1 : C2 fun θ (_ : ℝ) => -(sin θ * cos θ) / sR θ :=
      ((continuous_sin.comp continuous_fst).mul (continuous_cos.comp continuous_fst)).neg.div
        C2_sR fun q => (sR_pos q.1).ne'
    have h2 : C2 fun θ (_ : ℝ) => sin θ ^ 3 / (4 * sR θ ^ 2) :=
      ((continuous_sin.comp continuous_fst).pow 3).div (continuous_const.mul (C2_sR.pow 2))
        fun q => mul_ne_zero four_ne_zero (pow_ne_zero 2 (sR_pos q.1).ne')
    exact C2_sub h1 h2
  hWφc := continuous_const
  hP0 _ := by simp [sPg]
  hPπ _ := by simp [sPg]
  hWper _ := rfl

lemma skyFlux_sL : SkyFlux (fun θ (_ : ℝ) => -(sin θ ^ 2) / 2) (fun _ _ => 0)
    (fun θ (_ : ℝ) => -(sin θ * cos θ)) (fun _ _ => 0) where
  hP θ _ := by
    have := (((hasDerivAt_sin θ).fun_pow 2).fun_neg).div_const 2
    convert this using 1; push_cast; ring
  hW _ _ := hasDerivAt_const _ _
  hPc := by
    have : C2 fun θ (_ : ℝ) => -(sin θ ^ 2) :=
      ((continuous_sin.comp continuous_fst).pow 2).neg
    exact this.div_const 2
  hWc := continuous_const
  hPθc := ((continuous_sin.comp continuous_fst).mul (continuous_cos.comp continuous_fst)).neg
  hWφc := continuous_const
  hP0 _ := by simp
  hPπ _ := by simp
  hWper _ := rfl

/-- **The SAdS datum with a moving break** `T = 2 + cos θ / 2`. -/
def sadsDatum : BalanceDatum where
  ν := 1
  T := sT
  Tθ θ _ := -sin θ / 2
  Tφ _ _ := 0
  u _ _ := 1
  uθ _ _ := 0
  uφ _ _ := 0
  hT θ _ := ((hasDerivAt_cos θ).div_const 2).const_add 2
  hT' _ _ := hasDerivAt_const _ _
  hu _ _ := hasDerivAt_const _ _
  hu' _ _ := hasDerivAt_const _ _
  hTc := continuous_const.add ((continuous_cos.comp continuous_fst).div_const 2)
  hTθc := (continuous_sin.comp continuous_fst).neg.div_const 2
  hTφc := continuous_const
  huc := continuous_const
  huθc := continuous_const
  huφc := continuous_const
  hTper _ := rfl
  huper _ := rfl
  hTpos := sT_pos
  hR1 θ φ := by have := sT_pos θ φ; linarith
  r := sr
  p := sp
  Kq := sKq
  divw _ _ _ := 0
  wq2 _ _ _ := 0
  e _ _ _ := 0
  hrc := C3_sr
  hpc := ((continuous_const.sub C3_sr).sub (C3_sr.pow 3)).div (C3_sr.pow 2)
    fun q => pow_ne_zero 2 (sr_pos q.1 q.2.1 q.2.2).ne'
  hKqc := continuous_const.div (C3_sr.pow 2) fun q => pow_ne_zero 2 (sr_pos q.1 q.2.1 q.2.2).ne'
  hdivwc := continuous_const
  hwq2c := continuous_const
  hec := continuous_const
  hcross θ φ s hs := by
    show HasDerivAt (fun t => sr t θ φ ^ 2 * sp t θ φ)
      (sr s θ φ ^ 2 * (-sKq s θ φ + 0 + 0 + 0 - 3 * 1)) s
    have hev : (fun t => sr t θ φ ^ 2 * sp t θ φ) =ᶠ[𝓝 s]
        fun t => 1 - (t + 1) - (t + 1) ^ 3 := by
      filter_upwards [eventually_gt_nhds hs.1] with t ht
      have h := sr_pos t θ φ
      rw [sr_of_nonneg ht.le] at h ⊢
      simp only [sp, sr_of_nonneg ht.le]
      field_simp
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 s := (hasDerivAt_id' s).add_const 1
    have hd : HasDerivAt (fun t : ℝ => 1 - (t + 1) - (t + 1) ^ 3) (-1 - 3 * (s + 1) ^ 2) s := by
      have := (h1.const_sub 1).sub (h1.pow 3)
      convert this using 1; ring
    convert hd.congr_of_eventuallyEq hev using 1
    have hne : s + 1 ≠ 0 := by linarith [hs.1]
    simp only [sKq, sr_of_nonneg hs.1.le]
    field_simp
    ring
  hrT θ φ := sr_of_nonneg (sT_pos θ φ).le θ φ
  Pw _ _ _ := 0
  Ww _ _ _ := 0
  Pwθ _ _ _ := 0
  Wwφ _ _ _ := 0
  hPw := contDiff_const
  hWw := contDiff_const
  hPwθ _ _ _ := hasDerivAt_const _ _
  hWwφ _ _ _ := hasDerivAt_const _ _
  hPwθc := continuous_const
  hWwφc := continuous_const
  hPw0 _ _ := rfl
  hPwπ _ _ := rfl
  hWwper _ _ := rfl
  hdivw _ _ _ := by simp
  wk _ _ := 0
  hwkc := continuous_const
  hwk _ _ := by simp
  Pη _ _ _ := 0
  Wη _ _ _ := 0
  Pηθ _ _ _ := 0
  Wηφ _ _ _ := 0
  hPη := contDiff_const
  hWη := contDiff_const
  hPηθ _ _ _ := hasDerivAt_const _ _
  hWηφ _ _ _ := hasDerivAt_const _ _
  hPηθc := continuous_const
  hWηφc := continuous_const
  hPη0 _ _ := rfl
  hPηπ _ _ := rfl
  hWηper _ _ := rfl
  hgb s θ φ := by
    have := sr_pos s θ φ
    show sin θ * (sr s θ φ ^ 2 * sKq s θ φ) = sin θ - (0 + 0)
    simp only [sKq]; field_simp; ring
  Kg := sKg
  pg := spg
  divZ _ _ := 0
  k2 := sk2
  bkk := sbkk
  hKgc := by
    have h := C2_sR
    have hne : ∀ q : ℝ × ℝ, sR q.1 ≠ 0 := fun q => (sR_pos q.1).ne'
    exact ((continuous_const.add ((continuous_cos.comp continuous_fst).div h hne)).add
      (((continuous_sin.comp continuous_fst).pow 2).div (continuous_const.mul (h.pow 2))
        fun q => mul_ne_zero four_ne_zero (pow_ne_zero 2 (hne q)))).div (h.pow 2)
      fun q => pow_ne_zero 2 (hne q)
  hpgc := by
    have h := C2_sR
    have hne : ∀ q : ℝ × ℝ, sR q.1 ≠ 0 := fun q => (sR_pos q.1).ne'
    have hk : C2 sk2 := by
      have : sk2 = fun θ (_ : ℝ) => sin θ ^ 2 / 4 := funext fun θ => funext fun φ => sk2_eq θ φ
      rw [this]; exact ((continuous_sin.comp continuous_fst).pow 2).div_const 4
    have hpT : C2 fun θ φ => sp (sT θ φ) θ φ := by
      have hs : C2 fun θ φ => sr (sT θ φ) θ φ := by
        have : (fun θ φ => sr (sT θ φ) θ φ) = fun θ (_ : ℝ) => sR θ :=
          funext fun θ => funext fun φ => (sr_of_nonneg (sT_pos θ φ).le θ φ)
        rw [this]; exact h
      exact ((continuous_const.sub hs).sub (hs.pow 3)).div (hs.pow 2)
        fun q => pow_ne_zero 2 (sr_pos _ q.1 q.2).ne'
    exact hpT.add ((((continuous_cos.comp continuous_fst).neg.sub (hk.div h hne))).div (h.pow 2)
      fun q => pow_ne_zero 2 (hne q))
  hdivZc := continuous_const
  hk2c := by
    have : sk2 = fun θ (_ : ℝ) => sin θ ^ 2 / 4 := funext fun θ => funext fun φ => sk2_eq θ φ
    rw [this]; exact ((continuous_sin.comp continuous_fst).pow 2).div_const 4
  hbkkc := by
    have : sbkk = fun θ (_ : ℝ) => sin θ ^ 2 / 4 / sR θ ^ 3 :=
      funext fun θ => funext fun φ => by rw [sbkk, sk2_eq]
    rw [this]
    exact (((continuous_sin.comp continuous_fst).pow 2).div_const 4).div (C2_sR.pow 3)
      fun q => pow_ne_zero 3 (sR_pos q.1).ne'
  Pg := sPg
  Wg _ _ := 0
  Pgθ := sPgθ
  Wgφ _ _ := 0
  hg := skyFlux_sPg
  hgbg θ φ := by
    show sin θ * ((sT θ φ + 1) ^ 2 * sKg θ φ) = sin θ - (sPgθ θ φ + 0)
    have := (sR_pos θ).ne'
    rw [sT_add]; simp only [sKg, sPgθ]; field_simp; ring
  hdGamma θ φ := by
    show -sin θ / 2 * (sPg θ φ - 0) + 0 * (0 - 0) =
      sin θ * ((sT θ φ + 1) ^ 2 * (2 * sk2 θ φ / (sT θ φ + 1) ^ 3 - sbkk θ φ))
    have := (sR_pos θ).ne'
    rw [sT_add]; simp only [sPg, sbkk, sk2_eq]; field_simp; ring
  lapT θ _ := -cos θ
  PL θ _ := -(sin θ ^ 2) / 2
  WL _ _ := 0
  PLθ θ _ := -(sin θ * cos θ)
  WLφ _ _ := 0
  hL := skyFlux_sL
  hlapc := (continuous_cos.comp continuous_fst).neg
  hlap θ _ := by ring
  hgraph θ φ := by
    show (sT θ φ + 1) ^ 2 * spg θ φ = (sT θ φ + 1) ^ 2 * sp (sT θ φ) θ φ + -cos θ +
      2 * (sT θ φ + 1) ^ 2 * 0 - sk2 θ φ / (sT θ φ + 1)
    have := (sR_pos θ).ne'
    rw [sT_add]; simp only [spg]; field_simp; ring
  Z _ _ := 0
  du _ _ := 0
  dR1 := sdR
  hZc := continuous_const
  hduc := continuous_const
  hdR1c := ((continuous_sin.comp continuous_fst).neg.div_const 2).smul continuous_const
  PZ _ _ := 0
  WZ _ _ := 0
  PZθ _ _ := 0
  WZφ _ _ := 0
  hZ := skyFlux_zero
  hdivZ _ _ := by simp
  hgZ _ _ := by simp
  hgu _ _ := by simp
  hk2 _ _ := rfl
  hwg θ φ := by
    show (sT θ φ + 1) ^ 2 * (0 - sbkk θ φ) =
      inner ℝ ((0 : E2) - (1 / (sT θ φ + 1)) • sdR θ φ) (sdR θ φ - 0)
    have := (sR_pos θ).ne'
    rw [sT_add]
    simp only [zero_sub, sub_zero]
    rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [sbkk, sk2, sub_zero]
    field_simp

/-- **Non-vacuity of `lem:balance`** with a genuinely moving break: the SAdS datum has
`T(0, 0) = 5/2 ≠ 3/2 = T(π, 0)`, `2𝓔_* = 0`, `⟨u³ + 3∫_0^T((s+u)² - r²)⟩ = 1`, `ν = 1`, and
hence `2𝓔 = 1 = 2m` by `balance`. -/
theorem balance_witness :
    sadsDatum.T 0 0 = 5 / 2 ∧ sadsDatum.T π 0 = 3 / 2 ∧ sadsDatum.ν = 1 ∧
      sadsDatum.Estar2 = 0 ∧ sadsDatum.cosmo = 1 ∧ sadsDatum.En2 = 1 := by
  have hE : sadsDatum.Estar2 = 0 := by
    have h : ∀ ω : ℝ × ℝ, (1 : ℝ) + sr 0 ω.1 ω.2 ^ 2 * sp 0 ω.1 ω.2 +
        (∫ s in (0:ℝ)..sT ω.1 ω.2, sr s ω.1 ω.2 ^ 2 * ((0:ℝ) + 0)) +
        ∫ s in Ioi (sT ω.1 ω.2), ‖((sT ω.1 ω.2 + 1) ^ 2 / (s + 1) ^ 2) • (0 : E2) -
          (1 / (s + 1)) • (0 : E2)‖ ^ 2 = 0 := fun ω => by
      simp [sp, sr]
    exact (integral_congr_ae (Filter.Eventually.of_forall h)).trans (integral_zero _ _)
  have hC : sadsDatum.cosmo = 1 := by
    have h : ∀ ω : ℝ × ℝ, (1 : ℝ) ^ 3 + 3 * ∫ s in (0:ℝ)..sT ω.1 ω.2,
        ((s + 1) ^ 2 - sr s ω.1 ω.2 ^ 2) = 1 := fun ω => by
      have : ∫ s in (0:ℝ)..sT ω.1 ω.2, ((s + 1) ^ 2 - sr s ω.1 ω.2 ^ 2) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => by
          rw [uIcc_of_le (sT_pos ω.1 ω.2).le] at hs
          simp only [sr_of_nonneg hs.1, sub_self]]
        simp
      rw [this]; norm_num
    show ∫ ω, ((1 : ℝ) ^ 3 + 3 * ∫ s in (0:ℝ)..sT ω.1 ω.2,
      ((s + 1) ^ 2 - sr s ω.1 ω.2 ^ 2)) ∂SphereCalculus.skyProb = 1
    rw [integral_congr_ae (Filter.Eventually.of_forall h), MeasureTheory.integral_const,
      probReal_univ, one_smul]
  refine ⟨by norm_num [sadsDatum, sT], by norm_num [sadsDatum, sT], rfl, hE, hC, ?_⟩
  rw [sadsDatum.balance, hE, hC]
  norm_num [sadsDatum]

/-! ### A nonzero-impact ray with a one-break path (`a = 1`, `d = 1`) -/

lemma one_lt_dc : (1 : ℝ) < dc 1 := by
  have h : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  unfold dc; nlinarith

/-- A comparison ray at `a = 1`, `d = 1 < d_c = 3√3/2`. -/
theorem exists_ray_one_one : ∃ R : ℝ → ℝ, IsRay 1 1 R ∧ R 0 = 1 := by
  obtain ⟨R, hR0, hge, -, hder, -⟩ := comparison_ray_exists one_pos zero_le_one one_lt_dc
  exact ⟨R, ⟨one_pos, zero_le_one, one_lt_dc, hge, hder⟩, hR0⟩

open NullPenrose.Matrix2x2 NullPenrose.GeneralCoframeReduction

/-- The path `E(s) = (s + 1) Id + ((min s 1 - 1)/2) σ₁`, broken at `T = 1` with `A_∞ = Id`. -/
def wE (s : ℝ) : M2 := !![s + 1, (min s 1 - 1) / 2; (min s 1 - 1) / 2, s + 1]
/-- `E' = Id + σ₁/2` inside the break. -/
def wE₁ (_ : ℝ) : M2 := !![1, 1 / 2; 1 / 2, 1]

lemma continuous_wE (i j : Fin 2) : Continuous fun t => wE t i j := by
  have h : Continuous fun t : ℝ => (min t 1 - 1) / 2 :=
    ((continuous_id.min continuous_const).sub continuous_const).div_const 2
  fin_cases i <;> fin_cases j
  · simpa [wE] using (by fun_prop : Continuous fun t : ℝ => t + 1)
  · simpa [wE] using h
  · simpa [wE] using h
  · simpa [wE] using (by fun_prop : Continuous fun t : ℝ => t + 1)

/-- **A one-break path** with a genuine break: `E` is not affine across `T = 1`. -/
def wPath : BreakPath where
  T := 1
  hT := one_pos
  A := 1
  E := wE
  E₁ := wE₁
  E₂ _ := 0
  hE s hs i j := by
    have hev : (fun t => wE t i j) =ᶠ[𝓝 s]
        fun t => (!![t + 1, (t - 1) / 2; (t - 1) / 2, t + 1] : M2) i j := by
      filter_upwards [eventually_lt_nhds hs.2] with t ht
      simp only [wE, min_eq_left ht.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 s := (hasDerivAt_id' s).add_const 1
    have h2 : HasDerivAt (fun t : ℝ => (t - 1) / 2) (1 / 2) s :=
      ((hasDerivAt_id' s).sub_const 1).div_const 2
    fin_cases i <;> fin_cases j
    · simpa [wE₁] using h1
    · simpa [wE₁] using h2
    · simpa [wE₁] using h2
    · simpa [wE₁] using h1
  hEc i j := (continuous_wE i j).continuousOn
  hE₁ _ _ _ _ := hasDerivAt_const _ _
  hE₁c _ _ := continuousOn_const
  hE₂c _ _ := continuousOn_const
  htail s hs := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wE, min_eq_right hs]

/-- The non-adapted gradient `b = (3/5, 4/5)`, `|b| = d = 1`. -/
def wb : Fin 2 → ℝ := ![3 / 5, 4 / 5]

lemma wb_sq : (1 : ℝ) ^ 2 = wb 0 ^ 2 + wb 1 ^ 2 := by norm_num [wb]

/-- **Non-vacuity at nonzero impact** (`a = 1`, `d = 1`, non-adapted `b`, one genuine break):
`eq:moment` with its break atom, `V_x(0) = 0` and `V_x/g → 0` (`eq:Vx`) for both rows, and the
row-primitive identities (523)–(525) inside the break. -/
theorem nonzero_impact_witness : ∃ R : ℝ → ℝ, IsRay 1 1 R ∧ R 0 = 1 ∧
    (mInt (fun s => H0 1 1 R s • (wPath.E₂ s + Lamb 1 (R s) wb * wPath.E s)) 0 wPath.T +
        mIoi (fun s => H0 1 1 R s • (Lamb 1 (R s) wb * wPath.E s)) wPath.T +
        H0 1 1 R wPath.T • ((1 : M2) - wPath.E₁ wPath.T) =
      (1 / Lker 1 1) • (Tmom 1 1 R wb wPath - 1) + intercept 1 1 • (1 : M2) - wPath.A) ∧
    (∀ i, Vx 1 1 R (wPath.row i) (wPath.Cx 1 1 R i) 0 = 0) ∧
    (∀ i, Tendsto (fun s => (g 1 1 (R s))⁻¹ • Vx 1 1 R (wPath.row i) (wPath.Cx 1 1 R i) s)
      atTop (𝓝 0)) ∧
    (∀ i, ∀ s ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun t => (g 1 1 (R t))⁻¹ • Vx 1 1 R (wPath.row i) (wPath.Cx 1 1 R i) t)
        ((f 1 (R s) / g 1 1 (R s) ^ 2) •
          fluxV 1 1 R (wPath.row i) (wPath.row₁ i) (wPath.Cx 1 1 R i) s) s ∧
      HasDerivAt (fluxV 1 1 R (wPath.row i) (wPath.row₁ i) (wPath.Cx 1 1 R i))
        (g 1 1 (R s) • (wPath.row₂ i s - lam 1 1 (R s) • wPath.row i s)) s ∧
      Vx₂ 1 1 R (wPath.row i) (wPath.row₁ i) (wPath.row₂ i) (wPath.Cx 1 1 R i) s +
          lam 1 1 (R s) • Vx 1 1 R (wPath.row i) (wPath.Cx 1 1 R i) s =
        ((k 1 (R s) * g 1 1 (R s)) • wPath.row₁ i s + f 1 (R s) • wPath.row₂ i s) +
          U 1 1 (R s) • wPath.row i s + ((1:ℝ) ^ 2 * Green.kp 1 1 R s) • Ix 1 R (wPath.row i) s +
          Green.Kray 1 1 R (lr 1 1 R) s • wPath.Cx 1 1 R i) := by
  obtain ⟨R, hr, hR0⟩ := exists_ray_one_one
  refine ⟨R, hr, hR0, wPath.moment hr hR0 wb_sq, fun i => Vx_zero hr hR0 _ _,
    fun i => wPath.tendsto_Vx_div_g hr hR0 i, fun i s hs => ⟨?_, ?_, ?_⟩⟩
  · exact hasDerivAt_Vx_div_g hr _ hs.1 (wPath.continuousOn_row i) (wPath.hasDerivAt_row_in hs i)
  · exact hasDerivAt_fluxV hr _ hs.1.le (wPath.hasDerivAt_row_in hs i)
      (wPath.hasDerivAt_row₁_in hs i)
  · exact D2_Vx _ hs.1.le hr

end Witnesses

end

end NullPenrose.NonzeroImpactAndBalance
