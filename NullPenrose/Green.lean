module

public import NullPenrose.Schwarzschild

/-!
# Layer 2a: the Green primitive `V_x` and the scalar Dirichlet form

* `eq:primitive`, `eq:P`: `V_x = f x - g I_x + C g l` satisfies `(V_x/g)' = f (x/g)' + C f/g²`,
  `𝒜 V_x = D₁ x`, and `D₂ V_x = (f x')' + U x + d² k' I_x + C K`, along any comparison ray.
* The form `𝒬(F,G) = ∫ (g²/f) (F/g)' (G/g)'`: orthogonality `𝒬(H₀, v) = 0` and capacity
  `𝒬(H₀) = 1/L` for `H₀ = g l / L`.
* The explicit Dirichlet Green kernel `G(l₁,l₂) = min(l₁,l₂)(L - max(l₁,l₂))/L` on `[0,L]`.
-/

@[expose] public section

namespace NullPenrose.Green

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild

/-! ## The primitive `V_x` along a comparison ray -/

section Primitive

variable {a d : ℝ} {R : ℝ → ℝ} (hr : IsRay a d R)
  {x x₁ x₂ I l : ℝ → ℝ} (C : ℝ)

/-- `g'` along the ray. -/
def gp (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := 1 - k a (R s) * d ^ 2 / 2

/-- The Green primitive `V_x = f x - g I_x + C g l`. -/
def V (a d : ℝ) (R x I l : ℝ → ℝ) (C s : ℝ) : ℝ :=
  f a (R s) * x s - g a d (R s) * I s + C * g a d (R s) * l s

/-- `V_x' = f x' - g' I_x + C (g' l + f/g)`. -/
def V₁ (a d : ℝ) (R x₁ I l : ℝ → ℝ) (C s : ℝ) : ℝ :=
  f a (R s) * x₁ s - gp a d R s * I s + C * (gp a d R s * l s + f a (R s) / g a d (R s))

include hr

lemma g_pos {s : ℝ} (hs : 0 ≤ s) : 0 < g a d (R s) := by
  unfold g; exact mul_pos (hr.R_pos hs) (hr.D_pos' hs)

variable (hx : ∀ s, 0 ≤ s → HasDerivAt x (x₁ s) s) (hx₁ : ∀ s, 0 ≤ s → HasDerivAt x₁ (x₂ s) s)
  (hI : ∀ s, 0 ≤ s → HasDerivAt I (k a (R s) * x s) s)
  (hl : ∀ s, 0 ≤ s → HasDerivAt l (f a (R s) / g a d (R s) ^ 2) s)

include hx hI hl in
/-- `V_x' = V₁`: the terms containing `x` from `f'` and `I_x'` cancel. -/
theorem hasDerivAt_V {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (V a d R x I l C) (V₁ a d R x₁ I l C s) s := by
  have hf := hr.hasDerivAt_f hs
  have hg := hr.hasDerivAt_g hs
  have h := ((hf.mul (hx s hs)).sub (hg.mul (hI s hs))).add ((hg.const_mul C).mul (hl s hs))
  unfold V V₁ gp
  convert h using 1
  have := g_pos hr hs
  field_simp; ring

include hx hI hl in
/-- `eq:primitive`: `(V_x/g)' = f (x/g)' + C f/g²`. -/
theorem hasDerivAt_V_div_g {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun s => V a d R x I l C s / g a d (R s))
      (f a (R s) * ((x₁ s * g a d (R s) - x s * gp a d R s) / g a d (R s) ^ 2) +
        C * f a (R s) / g a d (R s) ^ 2) s := by
  have hg := hr.hasDerivAt_g hs
  have hpos := g_pos hr hs
  have h := (hasDerivAt_V hr C hx hI hl hs).div hg hpos.ne'
  convert h using 1
  unfold V V₁ gp
  field_simp
  ring

/-- `V_x'' = V₂`. -/
def V₂ (a d : ℝ) (R x x₁ x₂ I l : ℝ → ℝ) (C s : ℝ) : ℝ :=
  k a (R s) * g a d (R s) * x₁ s + f a (R s) * x₂ s - lam a d (R s) * g a d (R s) * I s -
    gp a d R s * (k a (R s) * x s) +
    C * (lam a d (R s) * g a d (R s) * l s + gp a d R s * (f a (R s) / g a d (R s) ^ 2) +
      (k a (R s) * g a d (R s) * g a d (R s) - f a (R s) * gp a d R s) / g a d (R s) ^ 2)

include hx₁ hI hl in
theorem hasDerivAt_V₁ {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (V₁ a d R x₁ I l C) (V₂ a d R x x₁ x₂ I l C s) s := by
  have hf := hr.hasDerivAt_f hs
  have hg := hr.hasDerivAt_g hs
  have hg' := hr.hasDerivAt_g' hs
  have hpos := g_pos hr hs
  have h := ((hf.mul (hx₁ s hs)).sub (hg'.mul (hI s hs))).add
    (((hg'.mul (hl s hs)).add (hf.div hg hpos.ne')).const_mul C)
  unfold V₁ V₂
  convert h using 1
  · funext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, gp]
  · unfold gp; ring

/-- The `s`-derivative of `k` along the ray (`IsRay.hasDerivAt_k`). -/
def kp (a d : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := -3 * a * D a d (R s) / R s ^ 4

/-- The trace kernel `K = k - d² k' l` along the ray. -/
def Kray (a d : ℝ) (R l : ℝ → ℝ) (s : ℝ) : ℝ := k a (R s) - d ^ 2 * kp a d R s * l s

/-- `eq:P`: `D₂ V_x = (f x')' + U x + d² k' I_x + C K` (with `D₂ = ∂² + λ`). -/
theorem D2_V {s : ℝ} (hs : 0 ≤ s) :
    V₂ a d R x x₁ x₂ I l C s + lam a d (R s) * V a d R x I l C s =
      (k a (R s) * g a d (R s) * x₁ s + f a (R s) * x₂ s) + U a d (R s) * x s +
        d ^ 2 * kp a d R s * I s + C * Kray a d R l s := by
  have hR := hr.R_pos hs
  have hD := hr.D_pos' hs
  unfold V₂ V U Kray kp gp lam g k
  field_simp; ring

/-- The regular polynomial extension `g x' - g' x + C` across `f = 0`, agreeing with the weighted
flux `(g²/f)(V_x/g)'` wherever `f ≠ 0` (`flux_eq`). -/
def flux (a d : ℝ) (R x x₁ : ℝ → ℝ) (C s : ℝ) : ℝ :=
  g a d (R s) * x₁ s - gp a d R s * x s + C

theorem flux_eq {s : ℝ} (hs : 0 ≤ s) (hf0 : f a (R s) ≠ 0) :
    g a d (R s) ^ 2 / f a (R s) *
      (f a (R s) * ((x₁ s * g a d (R s) - x s * gp a d R s) / g a d (R s) ^ 2) +
        C * f a (R s) / g a d (R s) ^ 2) = flux a d R x x₁ C s := by
  have := g_pos hr hs
  unfold flux; field_simp

include hx hx₁ in
/-- `𝒜 V_x = D₁ x` on `[0, ∞)`: the regular polynomial flux `g x' - g' x + C` (which agrees with
`(g²/f)(V_x/g)'` wherever `f ≠ 0` by `flux_eq`) has derivative `g (x'' - λ x)` for `s ≥ 0`
(derivatives at `s = 0` understood on `[0, ∞)`), so `g⁻¹ ((g²/f)(V_x/g)')' = x'' - λ x` wherever
`f ≠ 0`. -/
theorem hasDerivAt_flux {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (flux a d R x x₁ C) (g a d (R s) * (x₂ s - lam a d (R s) * x s)) s := by
  have hg := hr.hasDerivAt_g hs
  have hg' := hr.hasDerivAt_g' hs
  have h := ((hg.mul (hx₁ s hs)).sub (hg'.mul (hx s hs))).add_const C
  unfold flux
  convert h using 1
  · funext t; simp only [Pi.sub_apply, Pi.mul_apply, gp]
  · ring

end Primitive

/-! ## The Dirichlet form `𝒬`: orthogonality and capacity of `H₀ = g l / L` -/

section Capacity

variable {F G l : ℝ → ℝ} {Lc : ℝ}

/-- `𝒬(H₀, v) = 0`: for `F, G > 0` on `(0, ∞)` and `Lc ≠ 0`, with `v` representing the normalized
smooth test ratio `v/g` (`ContinuousWithinAt v (Ici 0) 0`, `v 0 = 0`, `v → 0` at infinity,
differentiable on `(0, ∞)` without a derivative jump) and `w = v'`, the weight
`(G²/F)(F/(G² Lc)) = 1/Lc` is constant, so the pairing equals `(1/Lc)` times the endpoint
difference `0 - v 0 = 0`. -/
theorem Q_orthogonal {v w : ℝ → ℂ} (hL : Lc ≠ 0)
    (hF : ∀ s, 0 < s → 0 < F s) (hG : ∀ s, 0 < s → 0 < G s)
    (_hlv : ∀ s, 0 < s → HasDerivAt l (F s / G s ^ 2) s)
    (hv : ∀ s ∈ Ioi (0:ℝ), HasDerivAt v (w s) s) (hv0 : ContinuousWithinAt v (Ici 0) 0)
    (hvz : v 0 = 0) (hvinf : Tendsto v atTop (𝓝 0)) (hw : IntegrableOn w (Ioi 0)) :
    ∫ s in Ioi (0:ℝ), ((G s ^ 2 / F s * (F s / (G s ^ 2 * Lc)) : ℝ) : ℂ) * w s = 0 := by
  have hcongr : ∫ s in Ioi (0:ℝ), ((G s ^ 2 / F s * (F s / (G s ^ 2 * Lc)) : ℝ) : ℂ) * w s =
      ∫ s in Ioi (0:ℝ), ((1 / Lc : ℝ) : ℂ) * w s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have h1 := hF s hs; have h2 := hG s hs
    simp only
    congr 2
    field_simp
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_Ioi_of_hasDerivAt_of_tendsto hv0 hv hw hvinf, hvz]
  simp

/-- `(H₀/g)' = f/(g² L)` for `H₀ = g l / L`. -/
theorem hasDerivAt_H0_div_g (hL : Lc ≠ 0) {s : ℝ} (hGs : G s ≠ 0)
    (hl : HasDerivAt l (F s / G s ^ 2) s) (hG : ContinuousAt G s) :
    HasDerivAt (fun s => G s * l s / Lc / G s) (F s / (G s ^ 2 * Lc)) s := by
  have hev : (fun s => G s * l s / Lc / G s) =ᶠ[𝓝 s] fun s => l s / Lc := by
    filter_upwards [hG.eventually_ne hGs] with t ht
    field_simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert hl.div_const Lc using 1
  field_simp

/-- `𝒬(H₀) = 1/L`: expanded weighted energy identity `∫_0^∞ (G²/F)(F/(G² Lc))² = 1/Lc` for
`F, G > 0` on `(0, ∞)` and `Lc = ∫_0^∞ F/G² ≠ 0` (the Dirichlet energy of the ramp `H₀ = G l / Lc`
whenever `F/G²` admits a primitive `l`). -/
theorem Q_capacity (hF : ∀ s, 0 < s → 0 < F s) (hG : ∀ s, 0 < s → 0 < G s)
    (hLdef : Lc = ∫ s in Ioi (0:ℝ), F s / G s ^ 2) (hL : Lc ≠ 0) :
    ∫ s in Ioi (0:ℝ), G s ^ 2 / F s * (F s / (G s ^ 2 * Lc)) ^ 2 = 1 / Lc := by
  have hcongr : ∫ s in Ioi (0:ℝ), G s ^ 2 / F s * (F s / (G s ^ 2 * Lc)) ^ 2 =
      ∫ s in Ioi (0:ℝ), (1 / Lc ^ 2) * (F s / G s ^ 2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have h1 := hF s hs; have h2 := hG s hs
    field_simp
  rw [hcongr, MeasureTheory.integral_const_mul, ← hLdef]
  field_simp

end Capacity

/-! ## The piecewise-linear Dirichlet kernel on `[0, L]` -/

section Kernel

/-- `G(l₁,l₂) = min(l₁,l₂) (L - max(l₁,l₂)) / L`. -/
def kernel (L l₁ l₂ : ℝ) : ℝ := min l₁ l₂ * (L - max l₁ l₂) / L

theorem kernel_symm (L l₁ l₂ : ℝ) : kernel L l₁ l₂ = kernel L l₂ l₁ := by
  unfold kernel; rw [min_comm, max_comm]

theorem kernel_zero_left (L l₂ : ℝ) (h : 0 ≤ l₂) : kernel L 0 l₂ = 0 := by
  unfold kernel; simp [min_eq_left h]

theorem kernel_L_left (L l₂ : ℝ) (h : l₂ ≤ L) : kernel L L l₂ = 0 := by
  unfold kernel; simp [max_eq_left h]

theorem kernel_nonneg {L l₁ l₂ : ℝ} (hL : 0 < L) (h1 : l₁ ∈ Icc 0 L) (h2 : l₂ ∈ Icc 0 L) :
    0 ≤ kernel L l₁ l₂ := by
  unfold kernel
  apply div_nonneg _ hL.le
  apply mul_nonneg (le_min h1.1 h2.1)
  have : max l₁ l₂ ≤ L := max_le h1.2 h2.2
  linarith

variable {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hh : Continuous h)

/-- The Green solution `u(l) = ∫_0^L G(l,t) h(t) dt`. -/
def greenSol (L : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ := ∫ t in (0:ℝ)..L, kernel L y t * h t

/-- Split form `u(y) = ((L-y)/L) ∫_0^y t h + (y/L) ∫_y^L (L-t) h`. -/
def greenSplit (L : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  (L - y) / L * (∫ t in (0:ℝ)..y, t * h t) + y / L * ∫ t in y..L, (L - t) * h t

include hL hh in
theorem greenSol_eq_split {y : ℝ} (hy : y ∈ Icc 0 L) : greenSol L h y = greenSplit L h y := by
  have hc : Continuous fun t => kernel L y t * h t := by
    unfold kernel; fun_prop
  unfold greenSol greenSplit
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := y)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy.1] at ht
    simp only [kernel, min_eq_right ht.2, max_eq_left ht.2]
    field_simp
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy.2] at ht
    simp only [kernel, min_eq_left ht.1, max_eq_right ht.1]
    field_simp

/-- The first derivative of the Green solution. -/
def greenDeriv (L : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(1 / L) * (∫ t in (0:ℝ)..y, t * h t) + 1 / L * ∫ t in y..L, (L - t) * h t

include hL hh in
theorem hasDerivAt_greenSplit (y : ℝ) : HasDerivAt (greenSplit L h) (greenDeriv L h y) y := by
  have c1 : Continuous fun t => t * h t := by fun_prop
  have c2 : Continuous fun t => (L - t) * h t := by fun_prop
  have d1 : HasDerivAt (fun y => ∫ t in (0:ℝ)..y, t * h t) (y * h y) y :=
    intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _)
      c1.aestronglyMeasurable.stronglyMeasurableAtFilter c1.continuousAt
  have d2 : HasDerivAt (fun y => ∫ t in y..L, (L - t) * h t) (-((L - y) * h y)) y :=
    intervalIntegral.integral_hasDerivAt_left (c2.intervalIntegrable _ _)
      c2.aestronglyMeasurable.stronglyMeasurableAtFilter c2.continuousAt
  have hl1 : HasDerivAt (fun y => (L - y) / L) (-(1 / L)) y := by
    have := ((hasDerivAt_id y).const_sub L).div_const L
    convert this using 1 <;> first | rfl | ring
  have hl2 : HasDerivAt (fun y => y / L) (1 / L) y := by
    have := (hasDerivAt_id y).div_const L
    convert this using 1; simp
  have := (hl1.mul d1).add (hl2.mul d2)
  unfold greenSplit greenDeriv
  convert this using 1
  field_simp; ring

include hL hh in
/-- The Green solution solves `-u'' = h`. -/
theorem hasDerivAt_greenDeriv (y : ℝ) : HasDerivAt (greenDeriv L h) (-h y) y := by
  have c1 : Continuous fun t => t * h t := by fun_prop
  have c2 : Continuous fun t => (L - t) * h t := by fun_prop
  have d1 : HasDerivAt (fun y => ∫ t in (0:ℝ)..y, t * h t) (y * h y) y :=
    intervalIntegral.integral_hasDerivAt_right (c1.intervalIntegrable _ _)
      c1.aestronglyMeasurable.stronglyMeasurableAtFilter c1.continuousAt
  have d2 : HasDerivAt (fun y => ∫ t in y..L, (L - t) * h t) (-((L - y) * h y)) y :=
    intervalIntegral.integral_hasDerivAt_left (c2.intervalIntegrable _ _)
      c2.aestronglyMeasurable.stronglyMeasurableAtFilter c2.continuousAt
  have := (d1.const_mul (-(1 / L))).add (d2.const_mul (1 / L))
  unfold greenDeriv
  convert this using 1
  field_simp; ring


/-- Dirichlet boundary values `u(0) = u(L) = 0`. -/
theorem greenSplit_boundary : greenSplit L h 0 = 0 ∧ greenSplit L h L = 0 := by
  unfold greenSplit; constructor <;> simp

end Kernel

end

end NullPenrose.Green
