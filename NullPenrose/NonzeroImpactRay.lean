module

public import NullPenrose.NonzeroImpactAndBalance

/-!
# Per-ray derivations at nonzero impact

A generator of a one-break datum (`ShearRay`: a sheared and rotating coframe on `[0, T]` with
`eq:parallel`, `eq:twist` and a shear jump at the break, continued by the round tail
`E = (s + u) Id`) is tested against the Schwarzschild comparison ray of impact `d`, in the adapted
frame `b = d e¹` of the sky point (`NonzeroImpactRay`). Along it we derive, at every subcritical
impact `d < d_c(a)`:

* **`prop:green`** (`green_identity`): the bracket `𝔅 = -d²k I_x∧y - (f g'/g) x∧y + (f/g) C_x∧y
  + (V_x/g)∧Λ_y`, with `Λ_y = ∫_0^s 2λ g y`, is continuous across the break and has derivative
  `Q(x, y) + K_a C_x∧y + (f/g²) Φ_x∧(Ψ_y + Λ_y)` on both pieces (`hasDerivAt_Bb`), where
  `Φ_x = g x' - g' x + C_x` and `Ψ_y = g y' - g' y`. The second-row Green flux
  `Φ_y = Ψ_y + Λ_y + K_y` (`𝒜⁻¹ D₂ y` with its break atom) has zero weighted mean, and the
  symmetrization `∫ (f/g²) Φ_x∧Φ_y = ∫ (f/g²)(|Φ⁺|² - |Φ⁻|²) = 𝒬(v) - 𝒬(z)` gives
  `𝒫(E) = 𝒬(z) - 𝒬(v) - det M/L + c - a - div b + L det H`.
-/

@[expose] public section

namespace NullPenrose.NonzeroImpactRay

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM plus_ofPM minus_ofPM Kmat Lamb
  Kmat_adapted Lamb_adapted hasDerivAt_re)

/-! ## 1. General tools along a comparison ray -/

section Tools

variable {a d : ℝ} {R : ℝ → ℝ}

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun t => (f t).im) f'.im s :=
  (Complex.imCLM.hasFDerivAt (x := f s)).comp_hasDerivAt s h

lemma hasDerivAt_wedge {u v : ℝ → Fin 2 → ℝ} {u' v' : Fin 2 → ℝ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t => wedge (u t) (v t)) (wedge u' (v s) + wedge (u s) v') s := by
  rw [hasDerivAt_pi] at hu hv
  have := ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))
  unfold wedge
  convert this using 1
  ring

/-- `∫_0^S φ → ∫_0^∞ φ` for `φ` integrable on `(0, ∞)`. -/
lemma tendsto_ii {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) :
    Tendsto (fun S => ∫ s in (0:ℝ)..S, φ s) atTop (𝓝 (∫ s in Ioi (0:ℝ), φ s)) :=
  intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id

/-- A function continuous on `[t, ∞)` with a finite limit at infinity is bounded there. -/
lemma exists_bound_of_tendsto {φ : ℝ → ℝ} {t l : ℝ} (hc : ContinuousOn φ (Ici t))
    (hl : Tendsto φ atTop (𝓝 l)) : ∃ M, 0 ≤ M ∧ ∀ s, t ≤ s → |φ s| ≤ M := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hl.eventually (Metric.ball_mem_nhds l one_pos))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := t) (b := max t S)).exists_bound_of_continuousOn
    (hc.mono Icc_subset_Ici_self)
  refine ⟨max (max M₁ 0) (|l| + 1), le_trans (le_max_right _ _) (le_max_left _ _), fun s hs => ?_⟩
  rcases le_total s (max t S) with h | h
  · have := hM₁ s ⟨hs, h⟩
    rw [Real.norm_eq_abs] at this
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  · have h1 := hS s (le_trans (le_max_right _ _) h)
    rw [Real.dist_eq] at h1
    have : |φ s| ≤ |l| + 1 := by
      have := abs_sub_abs_le_abs_sub (φ s) l
      linarith
    exact le_trans this (le_max_right _ _)

/-- `f/g²` along the ray is integrable on `(0, ∞)` with integral `L` (`eq:kernels`). -/
lemma integral_fg2 (hr : IsRay a d R) (hR0 : R 0 = a) :
    IntegrableOn (fun s => f a (R s) / g a d (R s) ^ 2) (Ioi 0) ∧
      ∫ s in Ioi (0:ℝ), f a (R s) / g a d (R s) ^ 2 = Lker a d := by
  have hd : ∀ s ∈ Ici (0:ℝ), HasDerivAt (lr a d R) (f a (R s) / g a d (R s) ^ 2) s :=
    fun s hs => hasDerivAt_lr hr hs
  have hpos : ∀ s ∈ Ioi (0:ℝ), 0 ≤ f a (R s) / g a d (R s) ^ 2 := fun s hs => by
    have hf : 0 ≤ f a (R s) := by
      have h1 := hr.hge s (le_of_lt hs); have h2 := hr.ha
      unfold f; rw [sub_nonneg, div_le_one (by linarith)]; exact h1
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos (tendsto_lr hr hR0), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos (tendsto_lr hr hR0), lr_zero hR0, sub_zero]

lemma fg2_nonneg (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f a (R s) / g a d (R s) ^ 2 := by
  have hf : 0 ≤ f a (R s) := by
    have h1 := hr.hge s hs; have h2 := hr.ha
    unfold f; rw [sub_nonneg, div_le_one (by linarith)]; exact h1
  positivity

/-- Domination by `f/g²`: a function continuous on `(t, ∞)` bounded by `M` there, multiplied by
`f/g²`, is integrable on `(t, ∞)`. -/
lemma integrableOn_fg2_mul (hr : IsRay a d R) (hR0 : R 0 = a) {φ : ℝ → ℝ} {t M : ℝ}
    (ht : 0 ≤ t) (hc : ContinuousOn φ (Ioi t)) (hM : ∀ s, t < s → |φ s| ≤ M) :
    IntegrableOn (fun s => f a (R s) / g a d (R s) ^ 2 * φ s) (Ioi t) := by
  have hint := ((integral_fg2 hr hR0).1.mono_set (Ioi_subset_Ioi ht)).const_mul M
  refine hint.mono' ?_ ?_
  · exact ((((cont_f hr).div ((cont_g hr).pow 2) fun s hs =>
      pow_ne_zero 2 (Green.g_pos hr hs).ne').mono fun s hs => le_trans ht (le_of_lt hs)).mul
      hc).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fg2_nonneg hr (le_trans ht (le_of_lt hs)))]
    have := fg2_nonneg hr (le_trans ht (le_of_lt hs))
    calc f a (R s) / g a d (R s) ^ 2 * |φ s| ≤ f a (R s) / g a d (R s) ^ 2 * M :=
          mul_le_mul_of_nonneg_left (hM s hs) this
      _ = M * (f a (R s) / g a d (R s) ^ 2) := by ring

/-- `R(s) ≤ s + a`: the radial speed is at most `1`. -/
lemma R_le (hr : IsRay a d R) (hR0 : R 0 = a) {s : ℝ} (hs : 0 ≤ s) : R s ≤ s + a := by
  have hmono : MonotoneOn (fun t => t + a - R t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_id.add continuous_const).continuousOn).sub (continuousOn_R hr)
    · intro t ht
      rw [interior_Ici] at ht
      exact (((hasDerivAt_id' t).add_const a).sub (hr.hderiv t (le_of_lt ht))).differentiableAt
        |>.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun t => t + a - R t) (1 - D a d (R t)) t :=
        ((hasDerivAt_id' t).add_const a).sub (hr.hderiv t (le_of_lt ht))
      rw [hd.deriv]
      have := D_le_one (d := d) hr.ha (hr.hge t (le_of_lt ht))
      linarith
  have := hmono (show (0:ℝ) ∈ Ici 0 from le_rfl) (show s ∈ Ici (0:ℝ) from hs) hs
  simp only [hR0] at this
  linarith

/-- `R - s` is bounded along the ray: `c ≤ R - s ≤ a`. -/
lemma abs_R_sub_le (hr : IsRay a d R) (hR0 : R 0 = a) {s : ℝ} (hs : 0 ≤ s) :
    |R s - s| ≤ a + |intercept a d| := by
  have h1 := R_le hr hR0 hs
  have h2 := hr.hge s hs
  rw [abs_le]
  constructor
  · -- `R ≥ a ≥ 0` gives `R - s ≥ -s`; use the monotone lower bound `R - s ≥ c ≥ -a`
    have hc : intercept a d ≤ R s - s := by
      have hanti : AntitoneOn (fun t => R t - t) (Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
        · exact (continuousOn_R hr).sub continuous_id.continuousOn
        · intro t ht
          rw [interior_Ici] at ht
          exact ((hr.hderiv t (le_of_lt ht)).sub (hasDerivAt_id' t)).differentiableAt
            |>.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have hd : HasDerivAt (fun t => R t - t) (D a d (R t) - 1) t :=
            (hr.hderiv t (le_of_lt ht)).sub (hasDerivAt_id' t)
          rw [hd.deriv]
          have := D_le_one (d := d) hr.ha (hr.hge t (le_of_lt ht))
          linarith
      refine le_of_tendsto (tendsto_R_sub hr hR0) ?_
      filter_upwards [eventually_ge_atTop s] with t ht
      exact hanti hs (le_trans hs ht) ht
    have := neg_abs_le (intercept a d)
    have := hr.ha
    linarith
  · have := abs_nonneg (intercept a d)
    linarith

end Tools

/-! ## 2. The continuous bracket of `prop:green` at arbitrary impact -/

section Bracket

variable {a d : ℝ} {R : ℝ → ℝ}

/-- `Λ_y(s) = ∫_0^s 2λ g y`, the part of the second-row Green flux not captured by `g y' - g' y`
(`g D₂ y = (g y' - g' y)' + 2λ g y`). -/
def Lam (a d : ℝ) (R : ℝ → ℝ) (y : ℝ → Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  fun m => ∫ t in (0:ℝ)..s, 2 * lam a d (R t) * g a d (R t) * y t m

/-- `Ψ_y = g y' - g' y`. -/
def Psi (a d : ℝ) (R : ℝ → ℝ) (y y₁ : ℝ → Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  g a d (R s) • y₁ s - Green.gp a d R s • y s

/-- **The bracket `𝔅`** of the row-wedge integration by parts. It contains no derivative of the
rows, so it is continuous across the break. -/
def Bb (a d : ℝ) (R : ℝ → ℝ) (x y : ℝ → Fin 2 → ℝ) (C : Fin 2 → ℝ) (s : ℝ) : ℝ :=
  -(d ^ 2 * k a (R s) * wedge (Ix a R x s) (y s)) -
    f a (R s) * Green.gp a d R s / g a d (R s) * wedge (x s) (y s) +
    f a (R s) / g a d (R s) * wedge C (y s) +
    wedge ((g a d (R s))⁻¹ • Vx a d R x C s) (Lam a d R y s)

lemma cont_lamg (hr : IsRay a d R) :
    ContinuousOn (fun t => 2 * lam a d (R t) * g a d (R t)) (Ici 0) :=
  (continuousOn_const.mul (cont_lam hr)).mul (cont_g hr)

lemma hasDerivAt_Lam (hr : IsRay a d R) {y : ℝ → Fin 2 → ℝ} (hyc : ContinuousOn y (Ici 0))
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Lam a d R y) ((2 * lam a d (R s) * g a d (R s)) • y s) s := by
  rw [hasDerivAt_pi]
  intro m
  have hc : ContinuousOn (fun t => 2 * lam a d (R t) * g a d (R t) * y t m) (Ici 0) :=
    (cont_lamg hr).mul ((continuous_apply m).comp_continuousOn hyc)
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · refine ContinuousOn.intervalIntegrable (hc.mono ?_)
    rw [uIcc_of_le hs.le]
    exact fun t ht => ht.1
  · exact (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs
  · exact hc.continuousAt (Ici_mem_nhds hs)

lemma Lam_zero (y : ℝ → Fin 2 → ℝ) : Lam a d R y 0 = 0 := by funext m; simp [Lam]

lemma cont_Lam (hr : IsRay a d R) {y : ℝ → Fin 2 → ℝ} (hyc : ContinuousOn y (Ici 0)) {X : ℝ}
    (hX : 0 ≤ X) : ContinuousOn (Lam a d R y) (Icc 0 X) := by
  rw [continuousOn_pi]
  intro m
  have hc : ContinuousOn (fun t => 2 * lam a d (R t) * g a d (R t) * y t m) (Ici 0) :=
    (cont_lamg hr).mul ((continuous_apply m).comp_continuousOn hyc)
  have := intervalIntegral.continuousOn_primitive_interval
    (μ := volume) (a := 0) (b := X) (f := fun t => 2 * lam a d (R t) * g a d (R t) * y t m)
    (ContinuousOn.integrableOn_compact isCompact_uIcc
      (hc.mono (by rw [uIcc_of_le hX]; exact Icc_subset_Ici_self)))
  rw [uIcc_of_le hX] at this
  exact this

/-- **The derivative of the bracket**: on each smooth piece,
`𝔅' = Q(x, y) + K_a C∧y + (f/g²) Φ_x∧(Ψ_y + Λ_y)`, using `f' = k g`, `g'' = λ g`,
`d² k' = -2λ g` and `U = f λ - k g'` (`eq:id1`, `eq:id2`). -/
theorem hasDerivAt_Bb (hr : IsRay a d R) {x x₁ y y₁ : ℝ → Fin 2 → ℝ} (C : Fin 2 → ℝ) {s : ℝ}
    (hs : 0 < s) (hxc : ContinuousOn x (Ici 0)) (hyc : ContinuousOn y (Ici 0))
    (hx : HasDerivAt x (x₁ s) s) (hy : HasDerivAt y (y₁ s) s) :
    HasDerivAt (Bb a d R x y C)
      (Qd a d R x x₁ y y₁ s + Green.Kray a d R (lr a d R) s * wedge C (y s) +
        f a (R s) / g a d (R s) ^ 2 *
          wedge (fluxV a d R x x₁ C s) (Psi a d R y y₁ s + Lam a d R y s)) s := by
  have hk := hr.hasDerivAt_k hs.le
  have hI := hasDerivAt_Ix hr hxc hs
  have hf := hr.hasDerivAt_f hs.le
  have hg := hr.hasDerivAt_g hs.le
  have hgp := hr.hasDerivAt_g' hs.le
  have hV := hasDerivAt_Vx_div_g hr C hs hxc hx
  have hL := hasDerivAt_Lam hr hyc hs
  have hpos := Green.g_pos hr hs.le
  have hR := hr.R_pos hs.le
  have hD := hr.D_pos' hs.le
  have w1 := hasDerivAt_wedge hI hy
  have w2 := hasDerivAt_wedge hx hy
  have w3 := hasDerivAt_wedge (hasDerivAt_const s C) hy
  have w4 := hasDerivAt_wedge hV hL
  have h := ((((hk.const_mul (d ^ 2)).mul w1).neg.sub
    (((hf.mul hgp).div hg hpos.ne').mul w2)).add ((hf.div hg hpos.ne').mul w3)).add w4
  convert h using 1
  · funext t
    simp only [Bb, Green.gp, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.div_apply]
  · simp only [Qd, fpp, U, Green.Kray, Green.kp, Green.gp, fluxV, Psi, Vx, wedge, lam, g, k, f,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.mul_apply,
      Pi.div_apply]
    field_simp
    ring

lemma cont_Bb (hr : IsRay a d R) {x y : ℝ → Fin 2 → ℝ} (C : Fin 2 → ℝ)
    (hxc : ContinuousOn x (Ici 0)) (hyc : ContinuousOn y (Ici 0)) {X : ℝ} (hX : 0 ≤ X) :
    ContinuousOn (Bb a d R x y C) (Icc 0 X) := by
  have hS : Icc 0 X ⊆ Ici 0 := Icc_subset_Ici_self
  have hf := (cont_f hr).mono hS
  have hg := (cont_g hr).mono hS
  have hgp := (cont_gp hr).mono hS
  have hk := (continuousOn_k hr).mono hS
  have hg0 : ∀ t ∈ Icc (0:ℝ) X, g a d (R t) ≠ 0 := fun t ht => (Green.g_pos hr ht.1).ne'
  have hV := cont_Vx hr hxc C hX
  have hI := cont_Ix hr hxc hX
  have hL := cont_Lam hr hyc hX
  unfold Bb
  exact ((((continuousOn_const.mul hk).mul (contOn_wedge hI (hyc.mono hS))).neg.sub
    (((hf.mul (hgp.congr fun t _ => rfl)).div hg hg0).mul
      (contOn_wedge (hxc.mono hS) (hyc.mono hS)))).add
    ((hf.div hg hg0).mul (contOn_wedge continuousOn_const (hyc.mono hS)))).add
    (contOn_wedge ((hg.inv₀ hg0).smul hV) hL)

lemma Bb_zero (hr : IsRay a d R) (hR0 : R 0 = a) (x y : ℝ → Fin 2 → ℝ) (C : Fin 2 → ℝ) :
    Bb a d R x y C 0 = 0 := by
  simp [Bb, hR0, f_self hr.ha, Ix_zero, Lam_zero, Vx_zero hr hR0, wedge]

end Bracket

/-! ## 3. A one-break generator tested at nonzero impact -/

/-- Entrywise derivative of `ofPM α β` (the real matrix with `E⁺ = α`, `E⁻ = β`). -/
lemma hasDerivAt_ofPM {α β : ℝ → ℂ} {α' β' : ℂ} {s : ℝ} (hα : HasDerivAt α α' s)
    (hβ : HasDerivAt β β' s) (i j : Fin 2) :
    HasDerivAt (fun t => ofPM (α t) (β t) i j) (ofPM α' β' i j) s := by
  have r1 := hasDerivAt_re hα
  have i1 := hasDerivAt_im hα
  have r2 := hasDerivAt_re hβ
  have i2 := hasDerivAt_im hβ
  fin_cases i <;> fin_cases j
  · simpa [ofPM] using r1.fun_add r2
  · simpa [ofPM] using i2.fun_sub i1
  · simpa [ofPM] using i1.fun_add i2
  · simpa [ofPM] using r1.fun_sub r2

lemma continuousOn_ofPM {α β : ℝ → ℂ} {S : Set ℝ} (hα : ContinuousOn α S)
    (hβ : ContinuousOn β S) (i j : Fin 2) :
    ContinuousOn (fun t => ofPM (α t) (β t) i j) S := by
  have r1 : ContinuousOn (fun t => (α t).re) S := Complex.continuous_re.comp_continuousOn hα
  have i1 : ContinuousOn (fun t => (α t).im) S := Complex.continuous_im.comp_continuousOn hα
  have r2 : ContinuousOn (fun t => (β t).re) S := Complex.continuous_re.comp_continuousOn hβ
  have i2 : ContinuousOn (fun t => (β t).im) S := Complex.continuous_im.comp_continuousOn hβ
  fin_cases i <;> fin_cases j
  · exact (r1.add r2).congr fun t _ => by simp [ofPM]
  · exact (i2.sub i1).congr fun t _ => by simp [ofPM]
  · exact (i1.add i2).congr fun t _ => by simp [ofPM]
  · exact (r1.sub r2).congr fun t _ => by simp [ofPM]

/-- **A generator of a one-break datum tested at nonzero impact.** The coframe is a general
sheared and rotating one-break coframe (`ShearRay`: complex components `α = E⁺`, `β = E⁻`,
`eq:parallel`, `eq:twist`, `j ≥ 0`, the round tail `E = (s + u) Id` and the shear jump at the
break), `C²` up to the break from the inside (`(D1)`). It is compared with the Schwarzschild ray
`R` of length `a` and impact `d < d_c(a)` from the horizon, written in the adapted frame
`b = d e¹` of its sky point, where `H` is the frame matrix of `∇b`. -/
structure _root_.NullPenrose.NonzeroImpactRay where
  X : ShearRay
  a : ℝ
  d : ℝ
  R : ℝ → ℝ
  hr : IsRay a d R
  hR0 : R 0 = a
  hα₂c : ContinuousOn X.α₂ (Icc 0 X.T)
  hβ₂c : ContinuousOn X.β₂ (Icc 0 X.T)
  H : M2

end

end NullPenrose.NonzeroImpactRay

namespace NullPenrose.NonzeroImpactRay

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM plus_ofPM minus_ofPM Kmat Lamb
  Kmat_adapted Lamb_adapted hasDerivAt_re)

variable (N : NonzeroImpactRay)

/-- The one-break matrix path `E = ofPM α β` of the generator, with tail `s Id + u Id`. -/
def path : BreakPath where
  T := N.X.T
  hT := N.X.hT
  A := N.X.u • (1 : M2)
  E s := ofPM (N.X.α s) (N.X.β s)
  E₁ s := ofPM (N.X.α₁ s) (N.X.β₁ s)
  E₂ s := ofPM (N.X.α₂ s) (N.X.β₂ s)
  hE s hs i j := hasDerivAt_ofPM (N.X.hα s hs.1.le) (N.X.hβ s ⟨hs.1.le, hs.2⟩) i j
  hEc i j := continuousOn_ofPM (N.X.continuousOn_α.mono Icc_subset_Ici_self) N.X.hβc i j
  hE₁ s hs i j := hasDerivAt_ofPM (N.X.hα₂ s hs) (N.X.hβ₂ s hs) i j
  hE₁c i j := continuousOn_ofPM (N.X.hα₁c.mono Icc_subset_Ici_self) N.X.hβ₁c i j
  hE₂c i j := continuousOn_ofPM N.hα₂c N.hβ₂c i j
  htail s hs := by
    rw [N.X.hαtail s hs, N.X.hβtail s hs]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ofPM]

lemma path_T : N.path.T = N.X.T := rfl

/-- The adapted impact vector `b = d e¹`. -/
def bv : Fin 2 → ℝ := ![N.d, 0]

lemma hbv : N.d ^ 2 = N.bv 0 ^ 2 + N.bv 1 ^ 2 := by simp [bv]

/-- The rows `x = E₁`, `y = E₂` of the coframe and of its (one-sided) derivative. -/
def x : ℝ → Fin 2 → ℝ := N.path.row 0
def y : ℝ → Fin 2 → ℝ := N.path.row 1
def x₁ : ℝ → Fin 2 → ℝ := N.path.row₁ 0
def y₁ : ℝ → Fin 2 → ℝ := N.path.row₁ 1

lemma hasDerivAt_row {i : Fin 2} {s : ℝ} (hs : 0 ≤ s) (hsT : s ≠ N.X.T) :
    HasDerivAt (N.path.row i) (N.path.row₁ i s) s := by
  rw [hasDerivAt_pi]
  exact fun m => hasDerivAt_ofPM (N.X.hα s hs) (N.X.hasDerivAt_β' hs hsT) i m

lemma row₁_tail {i : Fin 2} {s : ℝ} (hs : N.X.T < s) : N.path.row₁ i s = erow i s := by
  funext m
  simp only [BreakPath.row₁, erow, path, N.X.α₁_tail hs.le, N.X.hβ₁tail s hs]
  fin_cases i <;> fin_cases m <;> simp [ofPM]

lemma row_tail' {i : Fin 2} {s : ℝ} (hs : N.X.T ≤ s) :
    N.path.row i s = fun m => (s + N.X.u) * (1 : M2) i m := by
  rw [N.path.row_tail hs]
  funext m
  simp only [path, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

lemma continuousOn_row₁_in (i : Fin 2) : ContinuousOn (N.path.row₁ i) (Icc 0 N.X.T) :=
  N.path.continuousOn_row₁ i

/-- A function continuous on `[0, T]` and equal on `(T, S]` to a function continuous on
`[T, ∞)` is interval integrable on `[0, S]`. -/
lemma intervalIntegrable_pieces {φ ψ : ℝ → ℝ} {S : ℝ} (hS : N.X.T ≤ S)
    (h1 : ContinuousOn φ (Icc 0 N.X.T)) (h2 : ContinuousOn ψ (Ici N.X.T))
    (heq : EqOn φ ψ (Ioi N.X.T)) : IntervalIntegrable φ volume 0 S := by
  have hT := N.X.hT
  have i1 : IntervalIntegrable φ volume 0 N.X.T := h1.intervalIntegrable_of_Icc hT.le
  have i2 : IntervalIntegrable φ volume N.X.T S := by
    have : IntervalIntegrable ψ volume N.X.T S :=
      (h2.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hS
    refine this.congr ?_
    intro t ht
    rw [uIoc_of_le hS] at ht
    exact (heq ht.1).symm
  exact i1.trans i2

/-- The same on `(0, ∞)`, for `f/g²` times a tail function bounded on `[T, ∞)`. -/
lemma integrableOn_pieces {φ ψ : ℝ → ℝ} (h1 : ContinuousOn φ (Icc 0 N.X.T))
    (h2 : ContinuousOn ψ (Ici N.X.T)) (hM : ∃ M, ∀ s, N.X.T ≤ s → |ψ s| ≤ M)
    (heq : EqOn φ (fun s => f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * ψ s) (Ioi N.X.T)) :
    IntegrableOn φ (Ioi 0) := by
  obtain ⟨M, hM⟩ := hM
  have hT := N.X.hT
  have i1 : IntegrableOn φ (Ioc 0 N.X.T) :=
    h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn φ (Ioi N.X.T) := by
    have := integrableOn_fg2_mul N.hr N.hR0 (φ := ψ) (M := M) hT.le
      (h2.mono Ioi_subset_Ici_self) fun s hs => hM s hs.le
    exact this.congr_fun (fun s hs => (heq hs).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hT.le]
  exact i1.union i2

/-! ### Continuity along the ray -/

section ContRay

variable {a d : ℝ} {R : ℝ → ℝ} (hr : IsRay a d R)
include hr

lemma contIx_Ioi {x : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Ici 0)) :
    ContinuousOn (Ix a R x) (Ioi 0) := fun _ hs =>
  (hasDerivAt_Ix hr hxc hs).continuousAt.continuousWithinAt

lemma contLam_Ioi {y : ℝ → Fin 2 → ℝ} (hyc : ContinuousOn y (Ici 0)) :
    ContinuousOn (Lam a d R y) (Ioi 0) := fun _ hs =>
  (hasDerivAt_Lam hr hyc hs).continuousAt.continuousWithinAt

lemma contVx_Ioi {x : ℝ → Fin 2 → ℝ} (hxc : ContinuousOn x (Ici 0)) (C : Fin 2 → ℝ) :
    ContinuousOn (Vx a d R x C) (Ioi 0) :=
  ((((cont_f hr).mono Ioi_subset_Ici_self).smul (hxc.mono Ioi_subset_Ici_self)).sub
    (((cont_g hr).mono Ioi_subset_Ici_self).smul (contIx_Ioi hr hxc))).add
    ((((cont_g hr).mono Ioi_subset_Ici_self).mul ((cont_lr hr).mono Ioi_subset_Ici_self)).smul
      continuousOn_const)

/-- Continuity of the quadratic integrand on a set where the rows, their derivatives and the
running moment are continuous. -/
lemma cont_Qd {x x₁ y y₁ : ℝ → Fin 2 → ℝ} {S : Set ℝ} (hS : S ⊆ Ici 0)
    (hx : ContinuousOn x S) (hx₁ : ContinuousOn x₁ S) (hy : ContinuousOn y S)
    (hy₁ : ContinuousOn y₁ S) (hI : ContinuousOn (Ix a R x) S) :
    ContinuousOn (Qd a d R x x₁ y y₁) S := by
  have hf := (cont_f hr).mono hS
  have hk := (continuousOn_k hr).mono hS
  have hfpp : ContinuousOn (fpp a d R) S :=
    (continuousOn_const.mul ((cont_U hr).mono hS)).sub (continuousOn_const.mul (hk.pow 2))
  exact (((hf.mul (contOn_wedge hx₁ hy₁)).neg).add (((hfpp.div_const 2).sub
    ((continuousOn_const.mul (hk.pow 2)).div_const 4)).mul (contOn_wedge hx hy))).sub
    ((continuousOn_const.mul hk).mul (contOn_wedge hI hy₁))

lemma cont_fluxV {x x₁ : ℝ → Fin 2 → ℝ} {S : Set ℝ} (hS : S ⊆ Ici 0) (hx : ContinuousOn x S)
    (hx₁ : ContinuousOn x₁ S) (C : Fin 2 → ℝ) : ContinuousOn (fluxV a d R x x₁ C) S :=
  ((((cont_g hr).mono hS).smul hx₁).sub (((cont_gp hr).mono hS).smul hx)).add continuousOn_const

lemma cont_Psi {y y₁ : ℝ → Fin 2 → ℝ} {S : Set ℝ} (hS : S ⊆ Ici 0) (hy : ContinuousOn y S)
    (hy₁ : ContinuousOn y₁ S) : ContinuousOn (Psi a d R y y₁) S :=
  (((cont_g hr).mono hS).smul hy₁).sub (((cont_gp hr).mono hS).smul hy)

lemma cont_fg2 {S : Set ℝ} (hS : S ⊆ Ici 0) :
    ContinuousOn (fun s => f a (R s) / g a d (R s) ^ 2) S :=
  ((cont_f hr).div ((cont_g hr).pow 2) fun _ hs => pow_ne_zero 2 (Green.g_pos hr hs).ne').mono hS

end ContRay

/-! ### The two-piece integration of the quadratic part of `𝒫(E)` -/

/-- `C_x = (𝒯₁ - e¹)/L`, the ramp coefficient of the first row. -/
def Cx : Fin 2 → ℝ := N.path.Cx N.a N.d N.R 0

lemma continuousOn_x : ContinuousOn N.x (Ici 0) := N.path.continuousOn_row 0
lemma continuousOn_y : ContinuousOn N.y (Ici 0) := N.path.continuousOn_row 1

/-- The quadratic integrand `Q(x, y)` of `𝒫(E)` (`eq:polynomial`, adapted frame). -/
def qd (s : ℝ) : ℝ := Qd N.a N.d N.R N.x N.x₁ N.y N.y₁ s
/-- Its tail form, with the tail derivatives `e₁`, `e₂`. -/
def qdT (s : ℝ) : ℝ := Qd N.a N.d N.R N.x (erow 0) N.y (erow 1) s
/-- The ramp term `K_a C_x∧y`. -/
def kc (s : ℝ) : ℝ := Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * wedge N.Cx (N.y s)
/-- The flux pairing `(f/g²) Φ_x∧(Ψ_y + Λ_y)`. -/
def wf (s : ℝ) : ℝ := f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 *
  wedge (fluxV N.a N.d N.R N.x N.x₁ N.Cx s)
    (Psi N.a N.d N.R N.y N.y₁ s + Lam N.a N.d N.R N.y s)
/-- Its tail form. -/
def wfT (s : ℝ) : ℝ := f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 *
  wedge (fluxV N.a N.d N.R N.x (erow 0) N.Cx s)
    (Psi N.a N.d N.R N.y (erow 1) s + Lam N.a N.d N.R N.y s)
/-- The bracket `𝔅` of the generator. -/
def bb (s : ℝ) : ℝ := Bb N.a N.d N.R N.x N.y N.Cx s

lemma qd_tail {s : ℝ} (hs : N.X.T < s) : N.qd s = N.qdT s := by
  simp only [qd, qdT, x₁, y₁, Qd, N.row₁_tail hs]

lemma wf_tail {s : ℝ} (hs : N.X.T < s) : N.wf s = N.wfT s := by
  simp only [wf, wfT, x₁, y₁, fluxV, Psi, N.row₁_tail hs]

lemma hasDerivAt_bb {s : ℝ} (hs : 0 < s) (hsT : s ≠ N.X.T) :
    HasDerivAt N.bb (N.qd s + N.kc s + N.wf s) s :=
  hasDerivAt_Bb N.hr N.Cx hs N.continuousOn_x N.continuousOn_y (N.hasDerivAt_row hs.le hsT)
    (N.hasDerivAt_row hs.le hsT)

lemma hT_Ici : Ici N.X.T ⊆ Ici 0 := fun _ hs => le_trans N.X.hT.le hs
lemma hT_Ioi : Ici N.X.T ⊆ Ioi 0 := fun _ hs => lt_of_lt_of_le N.X.hT hs

lemma cont_qd_in : ContinuousOn N.qd (Icc 0 N.X.T) :=
  cont_Qd N.hr Icc_subset_Ici_self (N.continuousOn_x.mono Icc_subset_Ici_self)
    (N.continuousOn_row₁_in 0) (N.continuousOn_y.mono Icc_subset_Ici_self)
    (N.continuousOn_row₁_in 1) (cont_Ix N.hr N.continuousOn_x N.X.hT.le)

lemma cont_qdT : ContinuousOn N.qdT (Ici N.X.T) :=
  cont_Qd N.hr N.hT_Ici (N.continuousOn_x.mono N.hT_Ici) continuousOn_const
    (N.continuousOn_y.mono N.hT_Ici) continuousOn_const
    ((contIx_Ioi N.hr N.continuousOn_x).mono N.hT_Ioi)

lemma cont_kc : ContinuousOn N.kc (Ici 0) :=
  (cont_Kray N.hr).mul (contOn_wedge continuousOn_const N.continuousOn_y)

lemma cont_wf_in : ContinuousOn N.wf (Icc 0 N.X.T) :=
  (cont_fg2 N.hr Icc_subset_Ici_self).mul (contOn_wedge
    (cont_fluxV N.hr Icc_subset_Ici_self (N.continuousOn_x.mono Icc_subset_Ici_self)
      (N.continuousOn_row₁_in 0) N.Cx)
    ((cont_Psi N.hr Icc_subset_Ici_self (N.continuousOn_y.mono Icc_subset_Ici_self)
      (N.continuousOn_row₁_in 1)).add (cont_Lam N.hr N.continuousOn_y N.X.hT.le)))

lemma cont_wfT : ContinuousOn N.wfT (Ici N.X.T) :=
  (cont_fg2 N.hr N.hT_Ici).mul (contOn_wedge
    (cont_fluxV N.hr N.hT_Ici (N.continuousOn_x.mono N.hT_Ici) continuousOn_const N.Cx)
    ((cont_Psi N.hr N.hT_Ici (N.continuousOn_y.mono N.hT_Ici) continuousOn_const).add
      ((contLam_Ioi N.hr N.continuousOn_y).mono N.hT_Ioi)))

lemma ii_qd {S : ℝ} (hS : N.X.T ≤ S) : IntervalIntegrable N.qd volume 0 S :=
  N.intervalIntegrable_pieces hS N.cont_qd_in N.cont_qdT fun _ hs => N.qd_tail hs

lemma ii_kc {S : ℝ} (hS : N.X.T ≤ S) : IntervalIntegrable N.kc volume 0 S :=
  N.intervalIntegrable_pieces hS (N.cont_kc.mono Icc_subset_Ici_self)
    (N.cont_kc.mono N.hT_Ici) fun _ _ => rfl

lemma ii_wf {S : ℝ} (hS : N.X.T ≤ S) : IntervalIntegrable N.wf volume 0 S :=
  N.intervalIntegrable_pieces hS N.cont_wf_in N.cont_wfT fun _ hs => N.wf_tail hs

/-- **Two-piece integration of the quadratic part**: for `S ≥ T`,
`∫_0^S Q(x, y) = 𝔅(S) - ∫_0^S K_a C_x∧y - ∫_0^S (f/g²) Φ_x∧(Ψ_y + Λ_y)`; the break atom is
absorbed by the continuity of `𝔅`. -/
theorem integral_qd {S : ℝ} (hS : N.X.T ≤ S) :
    ∫ s in (0:ℝ)..S, N.qd s = N.bb S - (∫ s in (0:ℝ)..S, N.kc s) - ∫ s in (0:ℝ)..S, N.wf s := by
  have hT := N.X.hT
  have hsum : IntervalIntegrable (fun s => N.qd s + N.kc s + N.wf s) volume 0 S :=
    ((N.ii_qd hS).add (N.ii_kc hS)).add (N.ii_wf hS)
  have hcont := cont_Bb N.hr N.Cx N.continuousOn_x N.continuousOn_y (le_trans hT.le hS)
  have s1 : uIcc 0 N.X.T ⊆ uIcc 0 S := by
    rw [uIcc_of_le hT.le, uIcc_of_le (le_trans hT.le hS)]; exact Icc_subset_Icc le_rfl hS
  have s2 : uIcc N.X.T S ⊆ uIcc 0 S := by
    rw [uIcc_of_le hS, uIcc_of_le (le_trans hT.le hS)]; exact Icc_subset_Icc hT.le le_rfl
  have h1 := integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hcont.mono (Icc_subset_Icc le_rfl hS))
    (fun s hs => N.hasDerivAt_bb hs.1 hs.2.ne) (hsum.mono_set s1)
  have h2 := integral_eq_sub_of_hasDerivAt_of_le hS
    (hcont.mono (Icc_subset_Icc hT.le le_rfl))
    (fun s hs => N.hasDerivAt_bb (lt_trans hT hs.1) hs.1.ne') (hsum.mono_set s2)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hsum.mono_set s1)
    (hsum.mono_set s2)
  have hB0 : N.bb 0 = 0 := Bb_zero N.hr N.hR0 _ _ _
  have e1 := intervalIntegral.integral_add ((N.ii_qd hS).add (N.ii_kc hS)) (N.ii_wf hS)
  have e2 := intervalIntegral.integral_add (N.ii_qd hS) (N.ii_kc hS)
  have hB0' : Bb N.a N.d N.R N.x N.y N.Cx 0 = 0 := hB0
  rw [hB0'] at h1
  unfold bb
  linarith

/-! ### Far-end limits -/

lemma tendsto_wedge {u v : ℝ → Fin 2 → ℝ} {u₀ v₀ : Fin 2 → ℝ} (hu : Tendsto u atTop (𝓝 u₀))
    (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun t => wedge (u t) (v t)) atTop (𝓝 (wedge u₀ v₀)) := by
  rw [tendsto_pi_nhds] at hu hv
  exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))

section FarRay

variable {a d : ℝ} {R : ℝ → ℝ} (hr : IsRay a d R) (hR0 : R 0 = a)
include hr hR0

lemma tendsto_gp : Tendsto (Green.gp a d R) atTop (𝓝 1) := by
  have := (((tendsto_k hr hR0).mul_const (d ^ 2)).div_const 2).const_sub 1
  simp only [zero_mul, zero_div, sub_zero] at this
  exact this

/-- **The far value of the counterterm**: `S + 2u - 2a - f g'(S + u)²/g → c - a`. -/
lemma tendsto_far_count (u : ℝ) :
    Tendsto (fun S => S + 2 * u - 2 * a -
      f a (R S) * Green.gp a d R S / g a d (R S) * (S + u) ^ 2) atTop
      (𝓝 (intercept a d - a)) := by
  have hA := tendsto_R_sub hr hR0
  have hB := tendsto_R_mul_D_sub hr hR0
  have hir := tendsto_inv_R hr hR0
  have hD := tendsto_D hr hR0
  have ht1 : Tendsto (fun S => (S + u) / R S) atTop (𝓝 1) := by
    have := (tendsto_s_div_R hr hR0).add (hir.const_mul u)
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with S hS
    have := hr.R_pos hS
    field_simp
  have hgp := tendsto_gp hr hR0
  have hlim := ((((hA.neg.add_const (2 * u)).sub_const (2 * a)).sub
    (((((hir.pow 2).const_mul a).neg.mul_const (d ^ 2)).div_const 2).sub hB |>.div hD
      one_ne_zero)).sub
    ((hgp.div hD one_ne_zero).mul ((((hA.sub_const u).const_mul (-2)).add
      (((hA.sub_const u).pow 2).mul hir)).sub ((ht1.pow 2).const_mul a))))
  have e : -intercept a d + 2 * u - 2 * a - (-(a * 0 ^ 2) * d ^ 2 / 2 - 0) / 1 -
      1 / 1 * (-2 * (intercept a d - u) + (intercept a d - u) ^ 2 * 0 - a * 1 ^ 2) =
      intercept a d - a := by ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with S hS
  have hR := hr.R_pos hS
  have hDp := hr.D_pos' hS
  simp only [Green.gp, f, g, k, Pi.div_apply]
  field_simp
  ring

end FarRay

/-- `Λ_y` converges at infinity: `2λ g y = O(s/R⁴)` on the tail. -/
lemma integrableOn_lamgy (m : Fin 2) :
    IntegrableOn (fun t => 2 * lam N.a N.d (N.R t) * g N.a N.d (N.R t) * N.y t m) (Ioi 0) := by
  have hc : ContinuousOn (fun t => 2 * lam N.a N.d (N.R t) * g N.a N.d (N.R t) * N.y t m)
      (Ici 0) := (cont_lamg N.hr).mul ((continuous_apply m).comp_continuousOn N.continuousOn_y)
  have hT := N.X.hT
  have h1 : IntegrableOn (fun t => 2 * lam N.a N.d (N.R t) * g N.a N.d (N.R t) * N.y t m)
      (Ioc 0 N.X.T) := (hc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t => 2 * lam N.a N.d (N.R t) * g N.a N.d (N.R t) * N.y t m)
      (Ioi N.X.T) := by
    refine integrableOn_of_le_R3 N.hr N.hR0 (K := 3 * N.d ^ 2) (B := N.path.nA) hT.le
      (by positivity) N.path.nA_nonneg (hc.mono fun s hs => le_trans hT.le (le_of_lt hs))
      fun s hs => ?_
    have hs0 : 0 ≤ s := le_trans hT.le (le_of_lt hs)
    have hR := N.hr.R_pos hs0
    have haR := N.hr.hge s hs0
    have hD := N.hr.D_pos' hs0
    have hD1 := D_le_one (d := N.d) N.hr.ha haR
    have ha := N.hr.ha
    have hy := N.path.abs_tail_le (le_of_lt hs) 1 m
    have hyy : N.y s m = N.path.E s 1 m := rfl
    rw [hyy, abs_mul, abs_of_nonneg (by unfold lam g; positivity :
      0 ≤ 2 * lam N.a N.d (N.R s) * g N.a N.d (N.R s))]
    have hlg : 2 * lam N.a N.d (N.R s) * g N.a N.d (N.R s) ≤ 3 * N.d ^ 2 / N.R s ^ 3 := by
      have e : 2 * lam N.a N.d (N.R s) * g N.a N.d (N.R s) =
          3 * N.d ^ 2 / N.R s ^ 3 * (N.a * D N.a N.d (N.R s) / N.R s) := by
        unfold lam g; field_simp
      rw [e]
      have h1 : N.a * D N.a N.d (N.R s) / N.R s ≤ 1 := by
        rw [div_le_one hR]; nlinarith
      calc 3 * N.d ^ 2 / N.R s ^ 3 * (N.a * D N.a N.d (N.R s) / N.R s) ≤
          3 * N.d ^ 2 / N.R s ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 * N.d ^ 2 / N.R s ^ 3 := mul_one _
    calc 2 * lam N.a N.d (N.R s) * g N.a N.d (N.R s) * |N.path.E s 1 m| ≤
        3 * N.d ^ 2 / N.R s ^ 3 * (s + N.path.nA) :=
          mul_le_mul hlg hy (abs_nonneg _) (by positivity)
      _ = 3 * N.d ^ 2 * (s + N.path.nA) / N.R s ^ 3 := by ring
  rw [← Ioc_union_Ioi_eq_Ioi hT.le]
  exact h1.union h2

/-- `Λ_∞ = ∫_0^∞ 2λ g y`. -/
def LamInf : Fin 2 → ℝ :=
  fun m => ∫ t in Ioi (0:ℝ), 2 * lam N.a N.d (N.R t) * g N.a N.d (N.R t) * N.y t m

lemma tendsto_Lam : Tendsto (Lam N.a N.d N.R N.y) atTop (𝓝 N.LamInf) := by
  rw [tendsto_pi_nhds]
  intro m
  exact intervalIntegral_tendsto_integral_Ioi 0 (N.integrableOn_lamgy m) tendsto_id

lemma x_tail {s : ℝ} (hs : N.X.T ≤ s) (m : Fin 2) : N.x s m = (s + N.X.u) * (1 : M2) 0 m := by
  simp only [x, N.row_tail' hs]

lemma y_tail {s : ℝ} (hs : N.X.T ≤ s) (m : Fin 2) : N.y s m = (s + N.X.u) * (1 : M2) 1 m := by
  simp only [y, N.row_tail' hs]

/-! ### Moments in the adapted frame -/

/-- The moment `𝒯 = ∫_0^∞ 𝒦 E` (`eq:M`) with `𝒦 = diag(k_a, K_a)` in the adapted frame. -/
def Tm : M2 := Tmom N.a N.d N.R N.bv N.path

/-- Row `i` of a matrix. -/
def rowOf (A : M2) (i : Fin 2) : Fin 2 → ℝ := fun m => A i m

lemma Tm_row0 (m : Fin 2) : N.Tm 0 m = ∫ s in Ioi (0:ℝ), k N.a (N.R s) * N.x s m :=
  N.path.Tmom_adapted_row0 m

lemma Kmat_mul_adapted_row1 (s : ℝ) (m : Fin 2) :
    (Kmat N.a N.d (N.R s) (lr N.a N.d N.R s) N.bv * N.path.E s) 1 m =
      Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s m := by
  rw [show N.bv = ![N.d, 0] from rfl, Kmat_adapted, mul_apply2]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, zero_add, Green.Kray,
    Green.kp, GeneralCoframeReduction.kpr]
  rfl

lemma Tm_row1 (m : Fin 2) :
    N.Tm 1 m = ∫ s in Ioi (0:ℝ), Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s m := by
  simp only [Tm, Tmom, mIoi, Matrix.of_apply]
  exact integral_congr_ae (Eventually.of_forall fun s => N.Kmat_mul_adapted_row1 s m)

lemma integrableOn_kx (m : Fin 2) :
    IntegrableOn (fun s => k N.a (N.R s) * N.x s m) (Ioi 0) :=
  N.path.integrableOn_kE N.hr N.hR0 0 m

lemma integrableOn_Ky (m : Fin 2) :
    IntegrableOn (fun s => Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s m) (Ioi 0) :=
  (N.path.integrableOn_KE N.hr N.hR0 N.hbv 1 m).congr_fun
    (fun s _ => N.Kmat_mul_adapted_row1 s m) measurableSet_Ioi

/-! ### The far value of the bracket -/

lemma tendsto_Ix (m : Fin 2) :
    Tendsto (fun s => Ix N.a N.R N.x s m) atTop (𝓝 (N.Tm 0 m)) := by
  rw [N.Tm_row0]
  exact intervalIntegral_tendsto_integral_Ioi 0 (N.integrableOn_kx m) tendsto_id

/-- **The far value of `𝔅`**: `𝔅(S) + S + 2u - 2a → c - a + C_x∧e²`. -/
theorem tendsto_bb :
    Tendsto (fun S => N.bb S + S + 2 * N.X.u - 2 * N.a) atTop
      (𝓝 (intercept N.a N.d - N.a + N.Cx 0)) := by
  have h1 := tendsto_far_count N.hr N.hR0 N.X.u
  have hk : Tendsto (fun S => k N.a (N.R S) * S + N.X.u * k N.a (N.R S)) atTop (𝓝 0) := by
    have := (tendsto_k_mul_s N.hr N.hR0).add ((tendsto_k N.hr N.hR0).const_mul N.X.u)
    simpa using this
  have h2 := ((hk.const_mul (N.d ^ 2)).mul (N.tendsto_Ix 0))
  have hfg : Tendsto (fun S => f N.a (N.R S) * S / g N.a N.d (N.R S) +
      N.X.u * (f N.a (N.R S) / g N.a N.d (N.R S))) atTop (𝓝 1) := by
    have := (tendsto_f_s_div_g N.hr N.hR0).add ((tendsto_f_div_g N.hr N.hR0).const_mul N.X.u)
    simpa using this
  have h3 := hfg.mul_const (N.Cx 0)
  have h4 := tendsto_wedge (N.path.tendsto_Vx_div_g N.hr N.hR0 0) N.tendsto_Lam
  have hlim := ((h1.sub h2).add h3).add h4
  have e : intercept N.a N.d - N.a - N.d ^ 2 * 0 * N.Tm 0 0 + 1 * N.Cx 0 + wedge 0 N.LamInf =
      intercept N.a N.d - N.a + N.Cx 0 := by simp [wedge]
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with S hS
  have hS0 : 0 ≤ S := le_trans N.X.hT.le hS
  have hpos := Green.g_pos N.hr hS0
  simp only [bb, Bb, wedge, N.x_tail hS, N.y_tail hS]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  rw [show Vx N.a N.d N.R N.x N.Cx = Vx N.a N.d N.R (N.path.row 0) (N.path.Cx N.a N.d N.R 0)
    from rfl]
  field_simp
  ring

/-! ### The ramp term and the linear part -/

lemma tendsto_int_kc :
    Tendsto (fun S => ∫ s in (0:ℝ)..S, N.kc s) atTop (𝓝 (wedge N.Cx (rowOf N.Tm 1))) := by
  have h0 := tendsto_ii (N.integrableOn_Ky 0)
  have h1 := tendsto_ii (N.integrableOn_Ky 1)
  have hlim := (h1.const_mul (N.Cx 0)).sub (h0.const_mul (N.Cx 1))
  rw [← N.Tm_row1, ← N.Tm_row1] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with S hS
  have i0 : IntervalIntegrable (fun s => Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s 0)
      volume 0 S := (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).2
        ((N.integrableOn_Ky 0).mono_set Ioc_subset_Ioi_self)
  have i1 : IntervalIntegrable (fun s => Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s 1)
      volume 0 S := (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).2
        ((N.integrableOn_Ky 1).mono_set Ioc_subset_Ioi_self)
  simp only [kc, wedge]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (i1.const_mul _) (i0.const_mul _)]
  congr 1
  funext s
  ring

/-- The linear integrand `cof(∇X) : E = K_a H₁∧y + k_a x∧H₂` (`eq:nablaX`, adapted frame). -/
def linI (s : ℝ) : ℝ :=
  Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * wedge (rowOf N.H 0) (N.y s) +
    k N.a (N.R s) * wedge (N.x s) (rowOf N.H 1)

/-- The integrated linear part `H₁∧𝒯₂ + 𝒯₁∧H₂`. -/
def lin : ℝ := wedge (rowOf N.H 0) (rowOf N.Tm 1) + wedge (rowOf N.Tm 0) (rowOf N.H 1)

lemma cont_linI : ContinuousOn N.linI (Ici 0) :=
  ((cont_Kray N.hr).mul (contOn_wedge continuousOn_const N.continuousOn_y)).add
    ((continuousOn_k N.hr).mul (contOn_wedge N.continuousOn_x continuousOn_const))

lemma tendsto_int_linI :
    Tendsto (fun S => ∫ s in (0:ℝ)..S, N.linI s) atTop (𝓝 N.lin) := by
  have hK0 := tendsto_ii (N.integrableOn_Ky 0)
  have hK1 := tendsto_ii (N.integrableOn_Ky 1)
  have hk0 := tendsto_ii (N.integrableOn_kx 0)
  have hk1 := tendsto_ii (N.integrableOn_kx 1)
  have hlim := (((hK1.const_mul (N.H 0 0)).sub (hK0.const_mul (N.H 0 1))).add
    ((hk0.mul_const (N.H 1 1)).sub (hk1.mul_const (N.H 1 0))))
  rw [← N.Tm_row1, ← N.Tm_row1, ← N.Tm_row0, ← N.Tm_row0] at hlim
  have e : N.H 0 0 * N.Tm 1 1 - N.H 0 1 * N.Tm 1 0 + (N.Tm 0 0 * N.H 1 1 - N.Tm 0 1 * N.H 1 0) =
      N.lin := by simp only [lin, wedge, rowOf]
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with S hS
  have iK : ∀ m, IntervalIntegrable
      (fun s => Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s m) volume 0 S := fun m =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).2 ((N.integrableOn_Ky m).mono_set Ioc_subset_Ioi_self)
  have ik : ∀ m, IntervalIntegrable (fun s => k N.a (N.R s) * N.x s m) volume 0 S := fun m =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hS).2 ((N.integrableOn_kx m).mono_set Ioc_subset_Ioi_self)
  have hpt : ∀ s, N.linI s = (N.H 0 0 * (Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s 1) -
      N.H 0 1 * (Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s 0)) +
      (k N.a (N.R s) * N.x s 0 * N.H 1 1 - k N.a (N.R s) * N.x s 1 * N.H 1 0) := fun s => by
    simp only [linI, wedge, rowOf]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (((iK 1).const_mul _).sub ((iK 0).const_mul _))
      (((ik 0).mul_const _).sub ((ik 1).mul_const _)),
    intervalIntegral.integral_sub ((iK 1).const_mul _) ((iK 0).const_mul _),
    intervalIntegral.integral_sub ((ik 0).mul_const _) ((ik 1).mul_const _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

/-! ### Tail limits of the fluxes -/

lemma tendsto_g_sub_gp (u : ℝ) :
    Tendsto (fun s => g N.a N.d (N.R s) - Green.gp N.a N.d N.R s * (s + u)) atTop
      (𝓝 (intercept N.a N.d - u)) := by
  have := (tendsto_g_sub N.hr N.hR0).sub ((tendsto_gp N.hr N.hR0).mul_const u)
  simp only [one_mul] at this
  refine this.congr' (Eventually.of_forall fun s => ?_)
  simp only [Green.gp]
  ring

/-- The tail form of the first-row flux `Φ_x = g x' - g' x + C_x`. -/
def fluxT (s : ℝ) : Fin 2 → ℝ := fluxV N.a N.d N.R N.x (erow 0) N.Cx s
/-- The tail form of `Ψ_y = g y' - g' y`. -/
def PsiT (s : ℝ) : Fin 2 → ℝ := Psi N.a N.d N.R N.y (erow 1) s

lemma tendsto_fluxT :
    Tendsto N.fluxT atTop
      (𝓝 (fun m => (intercept N.a N.d - N.X.u) * (1 : M2) 0 m + N.Cx m)) := by
  rw [tendsto_pi_nhds]
  intro m
  refine ((N.tendsto_g_sub_gp N.X.u).mul_const ((1 : M2) 0 m)).add_const (N.Cx m) |>.congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with s hs
  simp only [fluxT, fluxV, erow, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    N.x_tail hs]
  ring

lemma tendsto_PsiT :
    Tendsto N.PsiT atTop (𝓝 (fun m => (intercept N.a N.d - N.X.u) * (1 : M2) 1 m)) := by
  rw [tendsto_pi_nhds]
  intro m
  refine ((N.tendsto_g_sub_gp N.X.u).mul_const ((1 : M2) 1 m)).congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with s hs
  simp only [PsiT, Psi, erow, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, N.y_tail hs]
  ring

lemma cont_fluxT : ContinuousOn N.fluxT (Ici N.X.T) :=
  cont_fluxV N.hr N.hT_Ici (N.continuousOn_x.mono N.hT_Ici) continuousOn_const N.Cx

lemma cont_PsiT : ContinuousOn N.PsiT (Ici N.X.T) :=
  cont_Psi N.hr N.hT_Ici (N.continuousOn_y.mono N.hT_Ici) continuousOn_const

lemma cont_Lam_T : ContinuousOn (Lam N.a N.d N.R N.y) (Ici N.X.T) :=
  (contLam_Ioi N.hr N.continuousOn_y).mono N.hT_Ioi

/-- A tail function continuous on `[T, ∞)` with a limit is bounded there. -/
lemma bound_T {φ : ℝ → ℝ} {l : ℝ} (hc : ContinuousOn φ (Ici N.X.T))
    (hl : Tendsto φ atTop (𝓝 l)) : ∃ M, ∀ s, N.X.T ≤ s → |φ s| ≤ M := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_tendsto hc hl
  exact ⟨M, hM⟩

lemma integrableOn_wf : IntegrableOn N.wf (Ioi 0) := by
  have hc : ContinuousOn (fun s => wedge (N.fluxT s) (N.PsiT s + Lam N.a N.d N.R N.y s))
      (Ici N.X.T) := contOn_wedge N.cont_fluxT (N.cont_PsiT.add N.cont_Lam_T)
  refine N.integrableOn_pieces N.cont_wf_in hc
    (N.bound_T hc (tendsto_wedge N.tendsto_fluxT (N.tendsto_PsiT.add N.tendsto_Lam)))
    fun s hs => ?_
  rw [N.wf_tail hs]
  rfl

/-! ### The radial polynomial `𝒫(E)` -/

/-- The truncations `S + 2u - 2a + ∫_0^S [Q(x, y) - cof(∇X) : E]` of `𝒫(E)` (`eq:polynomial`
in the adapted frame `b = d e¹`, `X = k_a b`, `Y = d I_x`). -/
def PpSeq (S : ℝ) : ℝ := S + 2 * N.X.u - 2 * N.a + ∫ s in (0:ℝ)..S, (N.qd s - N.linI s)

/-- **The radial polynomial `𝒫(E)`** of the generator. -/
def Ppoly : ℝ := limUnder atTop N.PpSeq

/-- The flux pairing `∫_0^∞ (f/g²) Φ_x∧(Ψ_y + Λ_y)`. -/
def WF : ℝ := ∫ s in Ioi (0:ℝ), N.wf s

theorem tendsto_PpSeq :
    Tendsto N.PpSeq atTop (𝓝 (intercept N.a N.d - N.a + N.Cx 0 -
      wedge N.Cx (rowOf N.Tm 1) - N.WF - N.lin)) := by
  have hlim := ((N.tendsto_bb.sub N.tendsto_int_kc).sub (tendsto_ii N.integrableOn_wf)).sub
    N.tendsto_int_linI
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with S hS
  have hlin : IntervalIntegrable N.linI volume 0 S :=
    (N.cont_linI.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_trans N.X.hT.le hS)
  simp only [PpSeq]
  rw [intervalIntegral.integral_sub (N.ii_qd hS) hlin, N.integral_qd hS]
  ring

theorem Ppoly_eq : N.Ppoly = intercept N.a N.d - N.a + N.Cx 0 -
    wedge N.Cx (rowOf N.Tm 1) - N.WF - N.lin :=
  N.tendsto_PpSeq.limUnder_eq

/-! ## 4. The Green fluxes and the symmetrization of `prop:green` -/

/-- Two-piece fundamental theorem of calculus across the break. -/
lemma ftc_two_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F φ : ℝ → E} {S : ℝ} (hS : N.X.T ≤ S) (hF : ContinuousOn F (Icc 0 S))
    (hd : ∀ s, 0 < s → s ≠ N.X.T → s < S → HasDerivAt F (φ s) s)
    (hφ : IntegrableOn φ (Ioi 0)) : ∫ s in (0:ℝ)..S, φ s = F S - F 0 := by
  have hT := N.X.hT
  have ii : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → IntervalIntegrable φ volume u v := fun hu huv =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hφ.mono_set fun t ht => lt_of_le_of_lt hu ht.1)
  have h1 := integral_eq_sub_of_hasDerivAt_of_le hT.le (hF.mono (Icc_subset_Icc le_rfl hS))
    (fun s hs => hd s hs.1 hs.2.ne (lt_of_lt_of_le hs.2 hS)) (ii le_rfl hT.le)
  have h2 := integral_eq_sub_of_hasDerivAt_of_le hS (hF.mono (Icc_subset_Icc hT.le le_rfl))
    (fun s hs => hd s (lt_trans hT hs.1) hs.1.ne' hs.2) (ii hT.le hS)
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii le_rfl hT.le) (ii hT.le hS), h1, h2]
  abel

/-- `L = L(a, d)`. -/
def L : ℝ := Lker N.a N.d

lemma L_pos : 0 < N.L := N.hr.subcrit.Lker_pos

/-- The first-row Green flux `Φ_x = g x' - g' x + C_x = (g²/f)(V_x/g)'`. -/
def Φx (s : ℝ) : Fin 2 → ℝ := fluxV N.a N.d N.R N.x N.x₁ N.Cx s

/-- The unnormalized second-row flux `Ψ_y + Λ_y`, with `(Ψ_y + Λ_y)' = g D₂ y` off the break and
jump `g [y']` at the break. -/
def Fy (s : ℝ) : Fin 2 → ℝ := Psi N.a N.d N.R N.y N.y₁ s + Lam N.a N.d N.R N.y s

/-- Its tail form. -/
def FyT (s : ℝ) : Fin 2 → ℝ := N.PsiT s + Lam N.a N.d N.R N.y s

lemma Fy_tail {s : ℝ} (hs : N.X.T < s) : N.Fy s = N.FyT s := by
  simp only [Fy, FyT, PsiT, Psi, y₁, N.row₁_tail hs]

lemma Φx_tail {s : ℝ} (hs : N.X.T < s) : N.Φx s = N.fluxT s := by
  simp only [Φx, fluxT, fluxV, x₁, N.row₁_tail hs]

lemma cont_Φx_in : ContinuousOn N.Φx (Icc 0 N.X.T) :=
  cont_fluxV N.hr Icc_subset_Ici_self (N.continuousOn_x.mono Icc_subset_Ici_self)
    (N.continuousOn_row₁_in 0) N.Cx

lemma cont_Fy_in : ContinuousOn N.Fy (Icc 0 N.X.T) :=
  (cont_Psi N.hr Icc_subset_Ici_self (N.continuousOn_y.mono Icc_subset_Ici_self)
    (N.continuousOn_row₁_in 1)).add (cont_Lam N.hr N.continuousOn_y N.X.hT.le)

lemma cont_FyT : ContinuousOn N.FyT (Ici N.X.T) := N.cont_PsiT.add N.cont_Lam_T

lemma tendsto_FyT : Tendsto N.FyT atTop
    (𝓝 ((fun m => (intercept N.a N.d - N.X.u) * (1 : M2) 1 m) + N.LamInf)) :=
  N.tendsto_PsiT.add N.tendsto_Lam

lemma comp_cont {φ : ℝ → Fin 2 → ℝ} {S : Set ℝ} (h : ContinuousOn φ S) (m : Fin 2) :
    ContinuousOn (fun s => φ s m) S := (continuous_apply m).comp_continuousOn h

lemma comp_tendsto {φ : ℝ → Fin 2 → ℝ} {l : Fin 2 → ℝ} (h : Tendsto φ atTop (𝓝 l))
    (m : Fin 2) : Tendsto (fun s => φ s m) atTop (𝓝 (l m)) := tendsto_pi_nhds.1 h m

lemma integrableOn_fgΦx (m : Fin 2) :
    IntegrableOn (fun s => f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φx s m) (Ioi 0) :=
  N.integrableOn_pieces ((cont_fg2 N.hr Icc_subset_Ici_self).mul (comp_cont N.cont_Φx_in m))
    (comp_cont N.cont_fluxT m) (N.bound_T (comp_cont N.cont_fluxT m) (comp_tendsto N.tendsto_fluxT m))
    fun s hs => by simp only [N.Φx_tail hs]

lemma integrableOn_fgFy (m : Fin 2) :
    IntegrableOn (fun s => f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Fy s m) (Ioi 0) :=
  N.integrableOn_pieces ((cont_fg2 N.hr Icc_subset_Ici_self).mul (comp_cont N.cont_Fy_in m))
    (comp_cont N.cont_FyT m) (N.bound_T (comp_cont N.cont_FyT m) (comp_tendsto N.tendsto_FyT m))
    fun s hs => by simp only [N.Fy_tail hs]

/-- **`V_x/g` vanishes at both ends, so `Φ_x` has zero weighted mean**:
`∫_0^∞ (f/g²) Φ_x = [V_x/g]_0^∞ = 0`. -/
theorem integral_fgΦx (m : Fin 2) :
    ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φx s m = 0 := by
  set F : ℝ → ℝ := fun s => ((g N.a N.d (N.R s))⁻¹ • Vx N.a N.d N.R N.x N.Cx s) m with hFdef
  have hlim : Tendsto F atTop (𝓝 0) := comp_tendsto (N.path.tendsto_Vx_div_g N.hr N.hR0 0) m
  have hF0 : F 0 = 0 := by simp [F, Vx_zero N.hr N.hR0]
  have hcont : ∀ S, 0 ≤ S → ContinuousOn F (Icc 0 S) := fun S hS =>
    comp_cont ((((cont_g N.hr).mono Icc_subset_Ici_self).inv₀
      fun t ht => (Green.g_pos N.hr ht.1).ne').smul (cont_Vx N.hr N.continuousOn_x N.Cx hS)) m
  have hd : ∀ s, 0 < s → s ≠ N.X.T → HasDerivAt F
      (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φx s m) s := fun s hs hsT => by
    have h := hasDerivAt_Vx_div_g N.hr N.Cx hs N.continuousOn_x (N.hasDerivAt_row hs.le hsT)
    rw [hasDerivAt_pi] at h
    exact h m
  have heq : ∀ᶠ S in atTop, ∫ s in (0:ℝ)..S,
      f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φx s m = F S := by
    filter_upwards [eventually_ge_atTop N.X.T] with S hS
    rw [N.ftc_two_piece hS (hcont S (le_trans N.X.hT.le hS)) (fun s hs hsT _ => hd s hs hsT)
      (N.integrableOn_fgΦx m), hF0, sub_zero]
  exact tendsto_nhds_unique (tendsto_ii (N.integrableOn_fgΦx m))
    (hlim.congr' (heq.mono fun S h => h.symm))

/-- The normalization `K_y = -L⁻¹ ∫_0^∞ (f/g²)(Ψ_y + Λ_y)` of the second-row flux. -/
def Ky : Fin 2 → ℝ :=
  fun m => -(1 / N.L) * ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Fy s m

/-- **The second-row Green flux** `Φ_y = Ψ_y + Λ_y + K_y = (g²/f)(𝒜⁻¹D₂y/g)'`. -/
def Φy (s : ℝ) : Fin 2 → ℝ := N.Fy s + N.Ky

/-- `Φ_y` has zero weighted mean (the far Dirichlet condition of `𝒜⁻¹ D₂ y`). -/
theorem integral_fgΦy (m : Fin 2) :
    ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φy s m = 0 := by
  obtain ⟨hi, hL⟩ := integral_fg2 N.hr N.hR0
  have e : ∀ s, f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φy s m =
      f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Fy s m +
        N.Ky m * (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2) := fun s => by
    simp only [Φy, Pi.add_apply]; ring
  simp_rw [e]
  rw [integral_add (N.integrableOn_fgFy m) (hi.const_mul _), MeasureTheory.integral_const_mul,
    hL]
  have := N.L_pos
  simp only [Ky, L] at *
  field_simp
  ring

/-- **The Green flux matrix** `Φ` with rows `Φ_x`, `Φ_y`: `(g²/f)((𝒜⁻¹𝒥E)/g)' = Φ`, so
`v = -(𝒜⁻¹𝒥E)⁺` and `z = -(𝒜⁻¹𝒥E)⁻` have `(g²/f)(v/g)' = -Φ⁺`, `(g²/f)(z/g)' = -Φ⁻`. -/
def Φ (s : ℝ) : M2 := !![N.Φx s 0, N.Φx s 1; N.Φy s 0, N.Φy s 1]

/-- `𝒬(v) = ∫_0^∞ (f/g²)|Φ⁺|²`. -/
def Qv : ℝ := ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * Complex.normSq (plus (N.Φ s))
/-- `𝒬(z) = ∫_0^∞ (f/g²)|Φ⁻|²`. -/
def Qz : ℝ := ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * Complex.normSq (minus (N.Φ s))

lemma normSq_plus (A : M2) : Complex.normSq (plus A) =
    ((A 0 0 + A 1 1) / 2) ^ 2 + ((A 1 0 - A 0 1) / 2) ^ 2 := by
  simp [plus, Complex.normSq_mk]; ring

lemma normSq_minus (A : M2) : Complex.normSq (minus A) =
    ((A 0 0 - A 1 1) / 2) ^ 2 + ((A 1 0 + A 0 1) / 2) ^ 2 := by
  simp [minus, Complex.normSq_mk]; ring

/-- The tail form of `Φ`. -/
def ΦT (s : ℝ) : M2 := !![N.fluxT s 0, N.fluxT s 1; N.FyT s 0 + N.Ky 0, N.FyT s 1 + N.Ky 1]

lemma Φ_tail {s : ℝ} (hs : N.X.T < s) : N.Φ s = N.ΦT s := by
  simp only [Φ, ΦT, Φy, N.Φx_tail hs, N.Fy_tail hs, Pi.add_apply]

lemma cont_Φ_in (i j : Fin 2) : ContinuousOn (fun s => N.Φ s i j) (Icc 0 N.X.T) := by
  fin_cases i <;> fin_cases j
  · exact comp_cont N.cont_Φx_in 0
  · exact comp_cont N.cont_Φx_in 1
  · exact (comp_cont N.cont_Fy_in 0).add continuousOn_const
  · exact (comp_cont N.cont_Fy_in 1).add continuousOn_const

lemma cont_ΦT (i j : Fin 2) : ContinuousOn (fun s => N.ΦT s i j) (Ici N.X.T) := by
  fin_cases i <;> fin_cases j
  · exact comp_cont N.cont_fluxT 0
  · exact comp_cont N.cont_fluxT 1
  · exact (comp_cont N.cont_FyT 0).add continuousOn_const
  · exact (comp_cont N.cont_FyT 1).add continuousOn_const

lemma tendsto_ΦT (i j : Fin 2) : ∃ l, Tendsto (fun s => N.ΦT s i j) atTop (𝓝 l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨_, comp_tendsto N.tendsto_fluxT 0⟩
  · exact ⟨_, comp_tendsto N.tendsto_fluxT 1⟩
  · exact ⟨_, (comp_tendsto N.tendsto_FyT 0).add_const _⟩
  · exact ⟨_, (comp_tendsto N.tendsto_FyT 1).add_const _⟩

/-- Integrability of `(f/g²) P(Φ)` for any polynomial-type continuous function `P` of the
entries of `Φ`. -/
lemma integrableOn_fgP (P : M2 → ℝ) (hP : Continuous P) :
    IntegrableOn (fun s => f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * P (N.Φ s)) (Ioi 0) := by
  have hent : ∀ {S : Set ℝ} {Ψ : ℝ → M2}, (∀ i j, ContinuousOn (fun s => Ψ s i j) S) →
      ContinuousOn (fun s => P (Ψ s)) S := fun h =>
    hP.comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => h i j)
  choose l hl using N.tendsto_ΦT
  have hlimM : Tendsto N.ΦT atTop (𝓝 (Matrix.of l)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hl i j
  have hc := hent N.cont_ΦT
  refine N.integrableOn_pieces ((cont_fg2 N.hr Icc_subset_Ici_self).mul (hent N.cont_Φ_in))
    hc (N.bound_T hc ((hP.tendsto _).comp hlimM)) fun s hs => ?_
  simp only [N.Φ_tail hs]

lemma det_Φ (s : ℝ) : (N.Φ s).det = wedge (N.Φx s) (N.Φy s) := by
  simp [Φ, Matrix.det_fin_two, wedge]

/-- **The symmetrization** (self-adjointness of `𝒜⁻¹`): the flux pairing is half the
polarization of the determinant, `∫ (f/g²) Φ_x∧(Ψ_y + Λ_y) = ∫ (f/g²) det Φ = 𝒬(v) - 𝒬(z)`. -/
theorem WF_eq : N.WF = N.Qv - N.Qz := by
  have hc : Continuous fun A : M2 => Complex.normSq (plus A) := by
    simp_rw [normSq_plus]; fun_prop
  have hc' : Continuous fun A : M2 => Complex.normSq (minus A) := by
    simp_rw [normSq_minus]; fun_prop
  have iv := N.integrableOn_fgP _ hc
  have iz := N.integrableOn_fgP _ hc'
  have h0 := N.integral_fgΦx 0
  have h1 := N.integral_fgΦx 1
  have hpt : ∀ s ∈ Ioi (0:ℝ), N.wf s =
      (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * Complex.normSq (plus (N.Φ s)) -
        f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * Complex.normSq (minus (N.Φ s))) -
      (N.Ky 1 * (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φx s 0) -
        N.Ky 0 * (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φx s 1)) := fun s _ => by
    rw [← mul_sub, ← det_eq, N.det_Φ]
    simp only [wf, Φy, Fy, Φx, wedge, Pi.add_apply]
    ring
  have i0 := (N.integrableOn_fgΦx 0).const_mul (N.Ky 1)
  have i1 := (N.integrableOn_fgΦx 1).const_mul (N.Ky 0)
  have e1 := integral_sub (iv.sub iz) (i0.sub i1)
  have e2 := integral_sub iv iz
  have e3 := integral_sub i0 i1
  simp only [Pi.sub_apply] at e1 e2 e3
  unfold WF Qv Qz
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, e1, e2, e3,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h0, h1]
  ring

/-- `M = L H + 𝒯 - Id` (`eq:M`). -/
def M : M2 := N.L • N.H + N.Tm - 1

lemma Cx_apply (m : Fin 2) : N.Cx m = (N.Tm 0 m - (1 : M2) 0 m) / N.L := by
  have h : N.Tm 0 m = N.path.Trow N.a N.R 0 m := N.path.Tmom_adapted_row0 m
  rw [h]
  simp only [Cx, BreakPath.Cx, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, L]
  ring

/-- **`prop:green` at nonzero impact (`eq:greenresult`)**, derived from the ray equations:
`𝒫(E) = 𝒬(z) - 𝒬(v) - det M/L + c - a - div b + L det H`, with `div b = tr H`. -/
theorem green_identity :
    N.Ppoly = N.Qz - N.Qv - N.M.det / N.L +
      (intercept N.a N.d - N.a - (N.H 0 0 + N.H 1 1) + N.L * N.H.det) := by
  rw [N.Ppoly_eq, N.WF_eq]
  have hL := N.L_pos
  simp only [lin, wedge, rowOf, M, N.Cx_apply, Matrix.det_fin_two, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  field_simp
  ring

/-! ## 5. `prop:first`: the radial integration by parts with the break atom -/

lemma wedge_ofPM (p q : ℂ) :
    wedge (fun j => ofPM p q 0 j) (fun j => ofPM p q 1 j) =
      Complex.normSq p - Complex.normSq q := by
  simp [wedge, ofPM, Complex.normSq_apply]
  ring

lemma wedge_x_y (s : ℝ) : wedge (N.x s) (N.y s) = N.X.ρ s := wedge_ofPM _ _

lemma wedge_x₁_y₁ (s : ℝ) :
    wedge (N.x₁ s) (N.y₁ s) = Complex.normSq (N.X.α₁ s) - Complex.normSq (N.X.β₁ s) :=
  wedge_ofPM _ _

/-- The radial integrand `-f det E' + (f''/2) det E` of `𝒫(E)`. -/
def qrad (s : ℝ) : ℝ :=
  -(f N.a (N.R s) * wedge (N.x₁ s) (N.y₁ s)) + fpp N.a N.d N.R s / 2 * wedge (N.x s) (N.y s)

/-- The part of `𝒫(E)` quadratic in `X = k_a b`: `|X|² det E/4 + X·cof(E')Y`
`= (d² k²/4) x∧y + d² k I_x∧y'` (adapted frame, `Y = d I_x`). -/
def xi (s : ℝ) : ℝ :=
  N.d ^ 2 * k N.a (N.R s) ^ 2 / 4 * wedge (N.x s) (N.y s) +
    N.d ^ 2 * k N.a (N.R s) * wedge (Ix N.a N.R N.x s) (N.y₁ s)

lemma qd_eq (s : ℝ) : N.qd s = N.qrad s - N.xi s := by
  simp only [qd, Qd, qrad, xi]; ring

/-- The boundary expression `𝔅_r = [f (det E)' - f' det E]/2 = f P - (k g) det E/2`. -/
def Brad (s : ℝ) : ℝ := f N.a (N.R s) * N.X.P s - k N.a (N.R s) * g N.a N.d (N.R s) * N.X.ρ s / 2

/-- The integrand `f j det E` of `∫ f j r²`. -/
def frjI (s : ℝ) : ℝ := f N.a (N.R s) * N.X.j s * N.X.ρ s

lemma hasDerivAt_Brad {s : ℝ} (hs : 0 < s) (hsT : s ≠ N.X.T) :
    HasDerivAt N.Brad (-N.qrad s - N.frjI s) s := by
  have hf := N.hr.hasDerivAt_f hs.le
  have hkg := N.hr.hasDerivAt_f'_U hs.le
  have hP := N.X.hasDerivAt_P hs hsT
  have hρ := N.X.hasDerivAt_ρ hs.le hsT
  have h := (hf.mul hP).sub ((hkg.mul hρ).div_const 2)
  refine h.congr_deriv ?_
  simp only [qrad, frjI, fpp, N.wedge_x₁_y₁, N.wedge_x_y, GeneralCoframeReduction.ShearRay.P₁]
  ring

lemma Brad_zero : N.Brad 0 = -(N.X.ρ 0 / (2 * N.a)) := by
  have ha := N.hr.ha
  have hD : D N.a N.d N.a = 1 := by simp [D, Q, f_self ha]
  simp only [Brad, N.hR0, f_self ha, g, hD, k]
  field_simp
  ring

lemma Brad_tail {s : ℝ} (hs : N.X.T ≤ s) : N.Brad s =
    f N.a (N.R s) * (s + N.X.u) - k N.a (N.R s) * g N.a N.d (N.R s) * (s + N.X.u) ^ 2 / 2 := by
  simp only [Brad, N.X.P_tail hs, N.X.ρ_tail hs]

lemma cont_Brad : ContinuousOn N.Brad (Ici 0) :=
  ((cont_f N.hr).mul N.X.continuousOn_P).sub
    ((((continuousOn_k N.hr).mul (cont_g N.hr)).mul N.X.continuousOn_ρ).div_const 2)

lemma integrableOn_frjI : IntegrableOn N.frjI (Ioi 0) := by
  refine GeneralCoframeReduction.integrableOn_Ioi_of_Icc N.X.hT.le ?_ fun s hs => by
    simp [frjI, N.X.hjtail s hs]
  exact (((cont_f N.hr).mono Icc_subset_Ici_self).mul N.X.hjc).mul
    (N.X.continuousOn_ρ.mono Icc_subset_Ici_self)

/-- `S + 2u - 2a - 𝔅_r(S) → u - a/2` at every subcritical impact. -/
lemma tendsto_Brad :
    Tendsto (fun S => S + 2 * N.X.u - 2 * N.a - N.Brad S) atTop (𝓝 (N.X.u - N.a / 2)) := by
  have ht1 : Tendsto (fun S => (S + N.X.u) / N.R S) atTop (𝓝 1) := by
    have := (tendsto_s_div_R N.hr N.hR0).add ((tendsto_inv_R N.hr N.hR0).const_mul N.X.u)
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with S hS
    have := N.hr.R_pos hS
    field_simp
  have hlim := ((ht1.const_mul N.a).add_const (N.X.u - 2 * N.a)).add
    (((tendsto_D N.hr N.hR0).mul (ht1.pow 2)).const_mul (N.a / 2))
  have e : N.a * 1 + (N.X.u - 2 * N.a) + N.a / 2 * (1 * 1 ^ 2) = N.X.u - N.a / 2 := by ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with S hS
  have hS0 : 0 ≤ S := le_trans N.X.hT.le hS
  have hR := N.hr.R_pos hS0
  rw [N.Brad_tail hS]
  simp only [f, g, k]
  field_simp
  ring

lemma cont_qrad_in : ContinuousOn N.qrad (Icc 0 N.X.T) := by
  have hS : Icc 0 N.X.T ⊆ Ici 0 := Icc_subset_Ici_self
  have hfpp : ContinuousOn (fpp N.a N.d N.R) (Ici 0) :=
    (continuousOn_const.mul (cont_U N.hr)).sub (continuousOn_const.mul ((continuousOn_k N.hr).pow 2))
  exact (((cont_f N.hr).mono hS).mul (contOn_wedge (N.continuousOn_row₁_in 0)
    (N.continuousOn_row₁_in 1))).neg.add (((hfpp.mono hS).div_const 2).mul
    (contOn_wedge (N.continuousOn_x.mono hS) (N.continuousOn_y.mono hS)))

/-- The tail form of `qrad`. -/
def qradT (s : ℝ) : ℝ := -f N.a (N.R s) + fpp N.a N.d N.R s / 2 * wedge (N.x s) (N.y s)

lemma cont_qradT : ContinuousOn N.qradT (Ici N.X.T) := by
  have hfpp : ContinuousOn (fpp N.a N.d N.R) (Ici 0) :=
    (continuousOn_const.mul (cont_U N.hr)).sub (continuousOn_const.mul ((continuousOn_k N.hr).pow 2))
  exact ((cont_f N.hr).mono N.hT_Ici).neg.add
    (((hfpp.mono N.hT_Ici).div_const 2).mul
      (contOn_wedge (N.continuousOn_x.mono N.hT_Ici) (N.continuousOn_y.mono N.hT_Ici)))

lemma qrad_tail {s : ℝ} (hs : N.X.T < s) : N.qrad s = N.qradT s := by
  simp only [qrad, qradT, x₁, y₁, N.row₁_tail hs]
  simp [wedge, erow]

lemma ii_qrad {S : ℝ} (hS : N.X.T ≤ S) : IntervalIntegrable N.qrad volume 0 S :=
  N.intervalIntegrable_pieces hS N.cont_qrad_in N.cont_qradT fun _ hs => N.qrad_tail hs

lemma ii_xi {S : ℝ} (hS : N.X.T ≤ S) : IntervalIntegrable N.xi volume 0 S := by
  refine ((N.ii_qrad hS).sub (N.ii_qd hS)).congr ?_
  intro s _
  simp only [N.qd_eq]
  ring

/-- The truncations `S + 2u - 2a + ∫_0^S (-f det E' + (f''/2) det E)`. -/
def PradSeq (S : ℝ) : ℝ := S + 2 * N.X.u - 2 * N.a + ∫ s in (0:ℝ)..S, N.qrad s

/-- **`prop:first`, radial part, at nonzero impact**: integrating `(det E)'' = cof E : E'' +
2 det E'` by parts against `f` with `eq:twist`, including the break,
`S + 2u - 2a + ∫_0^S (-f det E' + (f''/2) det E) → u - a/2 - r_i²/(2a) - ∫_0^∞ f j r²`. -/
theorem tendsto_PradSeq :
    Tendsto N.PradSeq atTop (𝓝 (N.X.u - N.a / 2 - N.X.ρ 0 / (2 * N.a) -
      ∫ s in Ioi (0:ℝ), N.frjI s)) := by
  have hmain := (N.tendsto_Brad.sub_const (N.X.ρ 0 / (2 * N.a))).sub
    (tendsto_ii N.integrableOn_frjI)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with S hS
  have hS0 : 0 ≤ S := le_trans N.X.hT.le hS
  have hJ : IntervalIntegrable N.frjI volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hS0).2
      (N.integrableOn_frjI.mono_set Ioc_subset_Ioi_self)
  have hFTC := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le _ _ hS0
    (Set.countable_singleton N.X.T) (N.cont_Brad.mono Icc_subset_Ici_self)
    (fun s hs => N.hasDerivAt_Brad hs.1.1 hs.2) ((N.ii_qrad hS).neg.sub hJ)
  rw [intervalIntegral.integral_sub (f := fun x => -N.qrad x) (N.ii_qrad hS).neg hJ,
    intervalIntegral.integral_neg, N.Brad_zero] at hFTC
  simp only [PradSeq]
  linarith

/-- The `X`-quadratic part `Ξ = lim ∫_0^S (|X|² det E/4 + X·cof(E')Y)`. -/
def Xi : ℝ := limUnder atTop fun S => ∫ s in (0:ℝ)..S, N.xi s

theorem tendsto_Xi : Tendsto (fun S => ∫ s in (0:ℝ)..S, N.xi s) atTop
    (𝓝 (N.X.u - N.a / 2 - N.X.ρ 0 / (2 * N.a) - (∫ s in Ioi (0:ℝ), N.frjI s) - N.Ppoly - N.lin)) := by
  have hP : Tendsto N.PpSeq atTop (𝓝 N.Ppoly) := by
    rw [N.Ppoly_eq]; exact N.tendsto_PpSeq
  refine ((N.tendsto_PradSeq.sub hP).sub N.tendsto_int_linI).congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with S hS
  have hlin : IntervalIntegrable N.linI volume 0 S :=
    (N.cont_linI.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_trans N.X.hT.le hS)
  have e1 : ∫ s in (0:ℝ)..S, (N.qd s - N.linI s) =
      (∫ s in (0:ℝ)..S, N.qrad s) - (∫ s in (0:ℝ)..S, N.xi s) - ∫ s in (0:ℝ)..S, N.linI s := by
    rw [intervalIntegral.integral_sub (N.ii_qd hS) hlin, ← intervalIntegral.integral_sub
      (N.ii_qrad hS) (N.ii_xi hS)]
    congr 1
    exact intervalIntegral.integral_congr fun s _ => N.qd_eq s
  simp only [PradSeq, PpSeq, e1]
  ring

/-- **`prop:first` per ray at nonzero impact**: the radial integration by parts with the break
atom gives `𝒫(E) + ∫ f j r² = u - a/2 - r_i²/(2a) - Ξ - (H₁∧𝒯₂ + 𝒯₁∧H₂)`, where `Ξ` is the part
of `𝒫(E)` quadratic in `X` and `H₁∧𝒯₂ + 𝒯₁∧H₂ = ∫ cof(∇X) : E` its linear part. -/
theorem first_variation :
    N.Ppoly + ∫ s in Ioi (0:ℝ), N.frjI s =
      N.X.u - N.a / 2 - N.X.ρ 0 / (2 * N.a) - N.Xi - N.lin := by
  rw [Xi, N.tendsto_Xi.limUnder_eq]
  ring

/-! ## 6. The complex Green fluxes `Φ⁺`, `Φ⁻` -/

/-- The constant-and-`Λ` part of `Φ`. -/
def Cmat (s : ℝ) : M2 :=
  !![N.Cx 0, N.Cx 1; Lam N.a N.d N.R N.y s 0 + N.Ky 0, Lam N.a N.d N.R N.y s 1 + N.Ky 1]

lemma Φ_eq (s : ℝ) : N.Φ s = g N.a N.d (N.R s) • ofPM (N.X.α₁ s) (N.X.β₁ s) -
    Green.gp N.a N.d N.R s • ofPM (N.X.α s) (N.X.β s) + N.Cmat s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Φ, Φx, Φy, Fy, fluxV, Psi, Cmat, x, y, x₁, y₁, BreakPath.row, BreakPath.row₁, path] <;>
    ring

lemma plus_eq (A : M2) : plus A = (((A 0 0 + A 1 1) / 2 : ℝ) : ℂ) +
    (((A 1 0 - A 0 1) / 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [plus]

lemma minus_eq (A : M2) : minus A = (((A 0 0 - A 1 1) / 2 : ℝ) : ℂ) +
    (((A 1 0 + A 0 1) / 2 : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [minus]

lemma minus_sub' (A B : M2) : minus (A - B) = minus A - minus B := by
  apply Complex.ext <;> simp [minus] <;> ring

/-- `Φ⁺ = (g²/f)(-v/g)'`. -/
def Pp (s : ℝ) : ℂ := plus (N.Φ s)
/-- `Φ⁻ = (g²/f)(-z/g)'`. -/
def Pm (s : ℝ) : ℂ := minus (N.Φ s)

lemma Pp_eq (s : ℝ) : N.Pp s = (g N.a N.d (N.R s) : ℂ) * N.X.α₁ s -
    (Green.gp N.a N.d N.R s : ℂ) * N.X.α s + plus (N.Cmat s) := by
  rw [Pp, N.Φ_eq, plus_add, plus_sub, plus_smul, plus_smul, plus_ofPM, plus_ofPM]

lemma Pm_eq (s : ℝ) : N.Pm s = (g N.a N.d (N.R s) : ℂ) * N.X.β₁ s -
    (Green.gp N.a N.d N.R s : ℂ) * N.X.β s + minus (N.Cmat s) := by
  rw [Pm, N.Φ_eq, minus_add, minus_sub', minus_smul, minus_smul, minus_ofPM, minus_ofPM]

lemma y_apply (s : ℝ) : N.y s 0 = (N.X.α s).im + (N.X.β s).im ∧
    N.y s 1 = (N.X.α s).re - (N.X.β s).re := by
  simp [y, BreakPath.row, path, ofPM]

lemma hasDerivAt_plusC {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => plus (N.Cmat t))
      ((lam N.a N.d (N.R s) * g N.a N.d (N.R s) : ℝ) * (N.X.α s - (starRingEnd ℂ) (N.X.β s))) s := by
  have hL := hasDerivAt_Lam N.hr N.continuousOn_y hs
  rw [hasDerivAt_pi] at hL
  have h := ((((hL 1).const_add (N.Cx 0 + N.Ky 1)).div_const 2).ofReal_comp).add
    (((((hL 0).add_const (N.Ky 0 - N.Cx 1)).div_const 2).ofReal_comp).mul_const Complex.I)
  refine h.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards with t
    apply Complex.ext <;> simp [plus, Cmat] <;> ring
  · obtain ⟨h0, h1⟩ := N.y_apply s
    apply Complex.ext <;>
      simp [Pi.smul_apply, smul_eq_mul, h0, h1] <;> ring

lemma hasDerivAt_minusC {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => minus (N.Cmat t))
      ((lam N.a N.d (N.R s) * g N.a N.d (N.R s) : ℝ) * (N.X.β s - (starRingEnd ℂ) (N.X.α s))) s := by
  have hL := hasDerivAt_Lam N.hr N.continuousOn_y hs
  rw [hasDerivAt_pi] at hL
  have h := (((((hL 1).neg.const_add (N.Cx 0 - N.Ky 1)).div_const 2).ofReal_comp).add
    (((((hL 0).add_const (N.Ky 0 + N.Cx 1)).div_const 2).ofReal_comp).mul_const Complex.I))
  refine h.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards with t
    apply Complex.ext <;> simp [minus, Cmat] <;> ring
  · obtain ⟨h0, h1⟩ := N.y_apply s
    apply Complex.ext <;>
      simp [Pi.smul_apply, smul_eq_mul, h0, h1] <;> ring

/-- **`Φ⁺' = g A₀`** with `A₀ = (𝒥E)⁺ = α'' - λ β̄`, wherever `α'` is differentiable (with `α'' = 0`
on the tail, where `A₀ = 0`). -/
lemma hasDerivAt_Pp {A₂ : ℂ} {s : ℝ} (hs : 0 < s) (h2 : HasDerivAt N.X.α₁ A₂ s) :
    HasDerivAt N.Pp ((g N.a N.d (N.R s) : ℂ) *
      (A₂ - (lam N.a N.d (N.R s) : ℂ) * (starRingEnd ℂ) (N.X.β s))) s := by
  have hg := (N.hr.hasDerivAt_g hs.le).ofReal_comp
  have hgp := (N.hr.hasDerivAt_g' hs.le).ofReal_comp
  have h := ((hg.mul h2).sub (hgp.mul (N.X.hα s hs.le))).add (N.hasDerivAt_plusC hs)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => N.Pp_eq t)).congr_deriv ?_
  push_cast
  ring

/-- **`Φ⁻' = g B₀`** with `B₀ = (𝒥E)⁻ = β'' - λ ᾱ` on the inner branch. -/
lemma hasDerivAt_Pm {s : ℝ} (hs : s ∈ Ioo 0 N.X.T) :
    HasDerivAt N.Pm ((g N.a N.d (N.R s) : ℂ) *
      (N.X.β₂ s - (lam N.a N.d (N.R s) : ℂ) * (starRingEnd ℂ) (N.X.α s))) s := by
  have hg := (N.hr.hasDerivAt_g hs.1.le).ofReal_comp
  have hgp := (N.hr.hasDerivAt_g' hs.1.le).ofReal_comp
  have h := ((hg.mul (N.X.hβ₂ s hs)).sub (hgp.mul (N.X.hβ s ⟨hs.1.le, hs.2⟩))).add
    (N.hasDerivAt_minusC hs.1)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => N.Pm_eq t)).congr_deriv ?_
  push_cast
  ring

/-- **The slot identity at nonzero impact** `A₀ = μ̄ B₀ - j ϖ α` (`eq:slots`): the `λ` terms of
`A₀ = α'' - λβ̄` and `μ̄B₀ = μ̄(β'' - λᾱ)` cancel since `μ̄ᾱ = β̄`. -/
theorem slots {s : ℝ} (hs : s ∈ Ioo 0 N.X.T) :
    N.X.α₂ s - (lam N.a N.d (N.R s) : ℂ) * (starRingEnd ℂ) (N.X.β s) =
      (starRingEnd ℂ) (N.X.μ s) * (N.X.β₂ s - (lam N.a N.d (N.R s) : ℂ) *
        (starRingEnd ℂ) (N.X.α s)) - ((N.X.j s * N.X.ϖ s : ℝ) : ℂ) * N.X.α s := by
  have h0 := N.X.slots hs
  have hα := N.X.α_ne hs.1.le
  have hβμ : (starRingEnd ℂ) (N.X.μ s) * (starRingEnd ℂ) (N.X.α s) =
      (starRingEnd ℂ) (N.X.β s) := by
    rw [← map_mul]; congr 1; unfold GeneralCoframeReduction.ShearRay.μ; field_simp
  linear_combination h0 + (lam N.a N.d (N.R s) : ℂ) * hβμ

/-! ## 7. The Dirichlet test field `v̂ = v + ζ H₀` and `eq:crossG` -/

/-- The weight `f/g²`. -/
def wt (s : ℝ) : ℝ := f N.a (N.R s) / g N.a N.d (N.R s) ^ 2

/-- The fitted constant of the ray, `M⁺ = L H⁺ + 𝒯⁺ - 1`. -/
def ζr : ℂ := plus N.M

lemma cont_plusOf {S : Set ℝ} {A : ℝ → M2} (h : ∀ i j, ContinuousOn (fun t => A t i j) S) :
    ContinuousOn (fun t => plus (A t)) S := by
  have h1 : ContinuousOn (fun t => (((A t 0 0 + A t 1 1) / 2 : ℝ) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (((h 0 0).add (h 1 1)).div_const 2)
  have h2 : ContinuousOn (fun t => (((A t 1 0 - A t 0 1) / 2 : ℝ) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (((h 1 0).sub (h 0 1)).div_const 2)
  exact (h1.add (h2.mul continuousOn_const)).congr fun t _ => plus_eq _

lemma cont_minusOf {S : Set ℝ} {A : ℝ → M2} (h : ∀ i j, ContinuousOn (fun t => A t i j) S) :
    ContinuousOn (fun t => minus (A t)) S := by
  have h1 : ContinuousOn (fun t => (((A t 0 0 - A t 1 1) / 2 : ℝ) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (((h 0 0).sub (h 1 1)).div_const 2)
  have h2 : ContinuousOn (fun t => (((A t 1 0 + A t 0 1) / 2 : ℝ) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (((h 1 0).add (h 0 1)).div_const 2)
  exact (h1.add (h2.mul continuousOn_const)).congr fun t _ => minus_eq _

lemma cont_Cmat {S : ℝ} (hS : 0 ≤ S) (i j : Fin 2) :
    ContinuousOn (fun t => N.Cmat t i j) (Icc 0 S) := by
  have hL := cont_Lam N.hr N.continuousOn_y hS
  fin_cases i <;> fin_cases j
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (comp_cont hL 0).add continuousOn_const
  · exact (comp_cont hL 1).add continuousOn_const

lemma cont_plusC {S : ℝ} (hS : 0 ≤ S) : ContinuousOn (fun t => plus (N.Cmat t)) (Icc 0 S) :=
  cont_plusOf (N.cont_Cmat hS)

lemma cont_minusC {S : ℝ} (hS : 0 ≤ S) : ContinuousOn (fun t => minus (N.Cmat t)) (Icc 0 S) :=
  cont_minusOf (N.cont_Cmat hS)

lemma cont_Pp {S : ℝ} (hS : 0 ≤ S) : ContinuousOn N.Pp (Icc 0 S) := by
  have hI : Icc 0 S ⊆ Ici 0 := Icc_subset_Ici_self
  have hg := Complex.continuous_ofReal.comp_continuousOn ((cont_g N.hr).mono hI)
  have hgp := Complex.continuous_ofReal.comp_continuousOn ((cont_gp N.hr).mono hI)
  have h := ((hg.mul (N.X.hα₁c.mono hI)).sub (hgp.mul (N.X.continuousOn_α.mono hI))).add
    (N.cont_plusC hS)
  exact h.congr fun t _ => N.Pp_eq t

lemma cont_Pm_in : ContinuousOn N.Pm (Icc 0 N.X.T) := by
  have hI : Icc 0 N.X.T ⊆ Ici 0 := Icc_subset_Ici_self
  have hg := Complex.continuous_ofReal.comp_continuousOn ((cont_g N.hr).mono hI)
  have hgp := Complex.continuous_ofReal.comp_continuousOn ((cont_gp N.hr).mono hI)
  have h := ((hg.mul N.X.hβ₁c).sub (hgp.mul N.X.hβc)).add (N.cont_minusC N.X.hT.le)
  exact h.congr fun t _ => N.Pm_eq t

lemma cont_wt {S : Set ℝ} (hS : S ⊆ Ici 0) : ContinuousOn N.wt S := cont_fg2 N.hr hS

lemma contAt_wtPp {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun t => (N.wt t : ℂ) * N.Pp t) s := by
  have hn : Icc 0 (s + 1) ∈ 𝓝 s := Icc_mem_nhds hs (by linarith)
  exact ((Complex.continuous_ofReal.comp_continuousOn (N.cont_wt Icc_subset_Ici_self)).mul
    (N.cont_Pp (by linarith))).continuousAt hn

/-- `v/g = -∫_0^s (f/g²) Φ⁺`. -/
def vg (s : ℝ) : ℂ := -∫ t in (0:ℝ)..s, (N.wt t : ℂ) * N.Pp t

/-- `(v/g)' = -(f/g²) Φ⁺`. -/
def wv (s : ℝ) : ℂ := -((N.wt s : ℂ) * N.Pp s)

lemma hasDerivAt_vg {s : ℝ} (hs : 0 < s) : HasDerivAt N.vg (N.wv s) s := by
  have hc : ContinuousOn (fun t => (N.wt t : ℂ) * N.Pp t) (Icc 0 s) :=
    (Complex.continuous_ofReal.comp_continuousOn (N.cont_wt Icc_subset_Ici_self)).mul
      (N.cont_Pp hs.le)
  have hmeas : StronglyMeasurableAtFilter (fun t => (N.wt t : ℂ) * N.Pp t) (𝓝 s) := by
    have hc' : ContinuousOn (fun t => (N.wt t : ℂ) * N.Pp t) (Ioi 0) := fun t ht =>
      (N.contAt_wtPp ht).continuousWithinAt
    exact hc'.stronglyMeasurableAtFilter isOpen_Ioi s hs
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable_of_Icc hs.le) hmeas
    (N.contAt_wtPp hs)).neg

lemma vg_zero : N.vg 0 = 0 := by simp [vg]

lemma wtPp_eq (t : ℝ) : (N.wt t : ℂ) * N.Pp t =
    ((f N.a (N.R t) / g N.a N.d (N.R t) ^ 2 * ((N.Φ t 0 0 + N.Φ t 1 1) / 2) : ℝ) : ℂ) +
    ((f N.a (N.R t) / g N.a N.d (N.R t) ^ 2 * ((N.Φ t 1 0 - N.Φ t 0 1) / 2) : ℝ) : ℂ) *
      Complex.I := by
  simp only [Pp, wt, plus_eq]; push_cast; ring

lemma integrableOn_wtPp : IntegrableOn (fun t => (N.wt t : ℂ) * N.Pp t) (Ioi 0) := by
  have hre := N.integrableOn_fgP (fun A => (A 0 0 + A 1 1) / 2) (by fun_prop)
  have him := N.integrableOn_fgP (fun A => (A 1 0 - A 0 1) / 2) (by fun_prop)
  exact (hre.ofReal.add (him.ofReal.mul_const Complex.I)).congr_fun
    (fun t _ => (N.wtPp_eq t).symm) measurableSet_Ioi

lemma integral_wtΦ (i j : Fin 2) :
    ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φ s i j = 0 := by
  fin_cases i <;> fin_cases j
  · exact N.integral_fgΦx 0
  · exact N.integral_fgΦx 1
  · exact N.integral_fgΦy 0
  · exact N.integral_fgΦy 1

lemma integral_wtPp : ∫ t in Ioi (0:ℝ), (N.wt t : ℂ) * N.Pp t = 0 := by
  have hre := N.integrableOn_fgP (fun A => (A 0 0 + A 1 1) / 2) (by fun_prop)
  have him := N.integrableOn_fgP (fun A => (A 1 0 - A 0 1) / 2) (by fun_prop)
  have hre' : IntegrableOn (fun t => ((f N.a (N.R t) / g N.a N.d (N.R t) ^ 2 *
      ((N.Φ t 0 0 + N.Φ t 1 1) / 2) : ℝ) : ℂ)) (Ioi 0) := hre.ofReal
  have him' : IntegrableOn (fun t => ((f N.a (N.R t) / g N.a N.d (N.R t) ^ 2 *
      ((N.Φ t 1 0 - N.Φ t 0 1) / 2) : ℝ) : ℂ) * Complex.I) (Ioi 0) := him.ofReal.mul_const _
  simp_rw [N.wtPp_eq]
  rw [MeasureTheory.integral_add hre' him', MeasureTheory.integral_mul_const]
  set F1 : ℝ → ℝ := fun t => f N.a (N.R t) / g N.a N.d (N.R t) ^ 2 *
    ((N.Φ t 0 0 + N.Φ t 1 1) / 2) with hF1
  set F2 : ℝ → ℝ := fun t => f N.a (N.R t) / g N.a N.d (N.R t) ^ 2 *
    ((N.Φ t 1 0 - N.Φ t 0 1) / 2) with hF2
  rw [show (∫ t in Ioi (0:ℝ), ((F1 t : ℝ) : ℂ)) = ((∫ t in Ioi (0:ℝ), F1 t : ℝ) : ℂ) from
      _root_.integral_ofReal,
    show (∫ t in Ioi (0:ℝ), ((F2 t : ℝ) : ℂ)) = ((∫ t in Ioi (0:ℝ), F2 t : ℝ) : ℂ) from
      _root_.integral_ofReal, hF1, hF2]
  have hc := N.integrableOn_fgP (fun A => A 0 0) (by fun_prop)
  have hd := N.integrableOn_fgP (fun A => A 1 1) (by fun_prop)
  have he := N.integrableOn_fgP (fun A => A 1 0) (by fun_prop)
  have hf := N.integrableOn_fgP (fun A => A 0 1) (by fun_prop)
  have e1 : ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 *
      ((N.Φ s 0 0 + N.Φ s 1 1) / 2) = 0 := by
    have : ∀ s, f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * ((N.Φ s 0 0 + N.Φ s 1 1) / 2) =
        (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φ s 0 0 +
          f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φ s 1 1) / 2 := fun s => by ring
    simp_rw [this]
    rw [MeasureTheory.integral_div, MeasureTheory.integral_add hc hd, N.integral_wtΦ,
      N.integral_wtΦ]
    simp
  have e2 : ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 *
      ((N.Φ s 1 0 - N.Φ s 0 1) / 2) = 0 := by
    have : ∀ s, f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * ((N.Φ s 1 0 - N.Φ s 0 1) / 2) =
        (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φ s 1 0 -
          f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Φ s 0 1) / 2 := fun s => by ring
    simp_rw [this]
    rw [MeasureTheory.integral_div, MeasureTheory.integral_sub he hf, N.integral_wtΦ,
      N.integral_wtΦ]
    simp
  rw [e1, e2]
  simp

/-- **`v/g → 0` at infinity** (the far Dirichlet condition of `v = (-𝒜)⁻¹A₀`). -/
lemma tendsto_vg : Tendsto N.vg atTop (𝓝 0) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 N.integrableOn_wtPp tendsto_id).neg
  rw [N.integral_wtPp, neg_zero] at h
  exact h

/-- `v̂/g = v/g + ζ l/L` (`eq:ramp`, `H₀/g = l/L`). -/
def vhg (s : ℝ) : ℂ := N.vg s + N.ζr * ((lr N.a N.d N.R s / N.L : ℝ) : ℂ)

/-- `(v̂/g)' = -(f/g²)(Φ⁺ - ζ/L)`. -/
def vhgd (s : ℝ) : ℂ := N.wv s + N.ζr * ((N.wt s / N.L : ℝ) : ℂ)

/-- The test field `v̂ = g (v̂/g)`. -/
def vhat (s : ℝ) : ℂ := (g N.a N.d (N.R s) : ℂ) * N.vhg s

lemma hasDerivAt_vhg {s : ℝ} (hs : 0 < s) : HasDerivAt N.vhg (N.vhgd s) s := by
  have hl := ((hasDerivAt_lr N.hr hs.le).div_const N.L).ofReal_comp.const_mul N.ζr
  exact (N.hasDerivAt_vg hs).add hl

lemma vhg_zero : N.vhg 0 = 0 := by simp [vhg, vg_zero, lr_zero N.hR0]

lemma vhgd_eq (s : ℝ) : N.vhgd s = -((N.wt s : ℂ) * (N.Pp s - N.ζr / N.L)) := by
  simp only [vhgd, wv]
  have := N.L_pos
  push_cast
  field_simp
  ring

lemma tendsto_vhg : Tendsto N.vhg atTop (𝓝 N.ζr) := by
  have hl := ((tendsto_lr N.hr N.hR0).div_const N.L).ofReal.const_mul N.ζr
  have hL : Lker N.a N.d / N.L = 1 := div_self N.L_pos.ne'
  rw [hL, Complex.ofReal_one, mul_one] at hl
  have h := N.tendsto_vg.add hl
  rw [zero_add] at h
  exact h

lemma cont_vhg {S : ℝ} (hS : 0 ≤ S) : ContinuousOn N.vhg (Icc 0 S) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    -- continuity at the vertex from the integral formula
    have hc : ContinuousOn (fun t => (N.wt t : ℂ) * N.Pp t) (Icc 0 S) :=
      (Complex.continuous_ofReal.comp_continuousOn (N.cont_wt Icc_subset_Ici_self)).mul
        (N.cont_Pp hS)
    have h1 : ContinuousOn N.vg (Icc 0 S) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := S)
        (ContinuousOn.integrableOn_compact isCompact_uIcc (by rw [uIcc_of_le hS]; exact hc))
      rw [uIcc_of_le hS] at this
      exact this.neg
    have h2 : ContinuousOn (fun t => N.ζr * ((lr N.a N.d N.R t / N.L : ℝ) : ℂ)) (Icc 0 S) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (((cont_lr N.hr).mono Icc_subset_Ici_self).div_const _))
    exact (h1.add h2) 0 ht
  · exact (N.hasDerivAt_vhg h).continuousAt.continuousWithinAt

/-- The limit `Φ_∞` of `Φ` at infinity. -/
def Φinf : M2 :=
  !![(intercept N.a N.d - N.X.u) * (1 : M2) 0 0 + N.Cx 0, (intercept N.a N.d - N.X.u) * (1 : M2) 0 1 + N.Cx 1;
    (intercept N.a N.d - N.X.u) * (1 : M2) 1 0 + N.LamInf 0 + N.Ky 0,
    (intercept N.a N.d - N.X.u) * (1 : M2) 1 1 + N.LamInf 1 + N.Ky 1]

lemma tendsto_Φ : Tendsto N.Φ atTop (𝓝 N.Φinf) := by
  have hT : Tendsto N.ΦT atTop (𝓝 N.Φinf) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · exact comp_tendsto N.tendsto_fluxT 0
    · exact comp_tendsto N.tendsto_fluxT 1
    · exact (comp_tendsto N.tendsto_FyT 0).add_const _
    · exact (comp_tendsto N.tendsto_FyT 1).add_const _
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop N.X.T] with s hs
  exact (N.Φ_tail hs).symm

lemma tendsto_Pp : Tendsto N.Pp atTop (𝓝 (plus N.Φinf)) := by
  have hc : Continuous plus := by
    have : (plus : M2 → ℂ) = fun A => (((A 0 0 + A 1 1) / 2 : ℝ) : ℂ) +
        (((A 1 0 - A 0 1) / 2 : ℝ) : ℂ) * Complex.I := funext plus_eq
    rw [this]; fun_prop
  exact (hc.tendsto _).comp N.tendsto_Φ

/-! ### The potentials of `eq:crossG` -/

lemma cont_Pp_Ici : ContinuousOn N.Pp (Ici 0) := fun s hs =>
  ((N.cont_Pp (by linarith [show (0:ℝ) ≤ s from hs] : (0:ℝ) ≤ s + 1)) s
    ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio (s + 1), isOpen_Iio, by simp, fun t ht => ⟨ht.2, ht.1.le⟩⟩)

/-- `Φ⁺ - ζ/L = -(g²/f)(v̂/g)'`. -/
def Pc (s : ℝ) : ℂ := N.Pp s - N.ζr / (N.L : ℂ)

lemma cont_Pc : ContinuousOn N.Pc (Ici 0) := N.cont_Pp_Ici.sub continuousOn_const

lemma tendsto_Pc : Tendsto N.Pc atTop (𝓝 (plus N.Φinf - N.ζr / (N.L : ℂ))) :=
  N.tendsto_Pp.sub_const _

lemma bound_Pc : ∃ M, 0 ≤ M ∧ ∀ s, 0 ≤ s → Complex.normSq (N.Pc s) ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_tendsto
    (Complex.continuous_normSq.comp_continuousOn N.cont_Pc)
    ((Complex.continuous_normSq.tendsto _).comp N.tendsto_Pc)
  exact ⟨M, hM0, fun s hs => le_trans (le_abs_self _) (hM s hs)⟩

/-- `(f/g²)|Φ⁺ - ζ/L|²`, the integrand of `𝒬(v̂)`. -/
def QA (s : ℝ) : ℝ := N.wt s * Complex.normSq (N.Pc s)

lemma integrableOn_QA : IntegrableOn N.QA (Ioi 0) := by
  obtain ⟨M, -, hM⟩ := N.bound_Pc
  refine integrableOn_fg2_mul N.hr N.hR0 le_rfl
    ((Complex.continuous_normSq.comp_continuousOn N.cont_Pc).mono Ioi_subset_Ici_self)
    (M := M) fun s hs => ?_
  rw [abs_of_nonneg (Complex.normSq_nonneg _)]
  exact hM s (le_of_lt hs)

/-- `w_m = (μ v̂/g)'`. -/
def wm (s : ℝ) : ℂ := N.X.μ₁ s * N.vhg s + N.X.μ s * N.vhgd s

/-- `Re((μv̂/g)'̄ · (g²/f)(z/g)')` with `(g²/f)(z/g)' = -Φ⁻`: the integrand of `Re 𝒬(μv̂, z)`. -/
def QMZ (s : ℝ) : ℝ := -((starRingEnd ℂ) (N.wm s) * N.Pm s).re

/-- `j ϖ Re(v̂̄ α)`. -/
def jx (s : ℝ) : ℝ := N.X.j s * N.X.ϖ s * ((starRingEnd ℂ) (N.vhat s) * N.X.α s).re

/-- The flux potential `-Re((v̂/g)̄ (Φ⁺ - ζ/L))`. -/
def Φ1 (s : ℝ) : ℝ := -((starRingEnd ℂ) (N.vhg s) * N.Pc s).re

/-- The flux potential `-Re((μv̂/g)̄ Φ⁻)`, which vanishes from the break on (`μ = 0`). -/
def Φ2 (s : ℝ) : ℝ := -((starRingEnd ℂ) (N.X.μ s * N.vhg s) * N.Pm s).re

lemma cont_vhg_Ici : ContinuousOn N.vhg (Ici 0) := fun s hs =>
  ((N.cont_vhg (by linarith [show (0:ℝ) ≤ s from hs] : (0:ℝ) ≤ s + 1)) s
    ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio (s + 1), isOpen_Iio, by simp, fun t ht => ⟨ht.2, ht.1.le⟩⟩)

lemma cont_vhgd : ContinuousOn N.vhgd (Ici 0) := by
  refine ((Complex.continuous_ofReal.comp_continuousOn (N.cont_wt subset_rfl)).mul
    N.cont_Pc).neg.congr fun s _ => ?_
  rw [N.vhgd_eq s]; rfl

lemma Φ1_tendsto : Tendsto N.Φ1 atTop
    (𝓝 (-((starRingEnd ℂ) N.ζr * (plus N.Φinf - N.ζr / (N.L : ℂ))).re)) :=
  (Complex.continuous_re.tendsto _ |>.comp
    (((Complex.continuous_conj.tendsto _).comp N.tendsto_vhg).mul N.tendsto_Pc)).neg

lemma Φ2_tail {s : ℝ} (hs : N.X.T ≤ s) : N.Φ2 s = 0 := by
  simp [Φ2, N.X.μ_tail hs]

lemma hasDerivAt_Φ1 {A₂ : ℂ} {s : ℝ} (hs : 0 < s) (h2 : HasDerivAt N.X.α₁ A₂ s) :
    HasDerivAt N.Φ1 (N.QA s - ((starRingEnd ℂ) (N.vhat s) *
      (A₂ - (lam N.a N.d (N.R s) : ℂ) * (starRingEnd ℂ) (N.X.β s))).re) s := by
  have h := (hasDerivAt_re ((GeneralCoframeReduction.hasDerivAt_conj (N.hasDerivAt_vhg hs)).mul
    ((N.hasDerivAt_Pp hs h2).sub_const (N.ζr / (N.L : ℂ))))).neg
  show HasDerivAt (fun t => -((starRingEnd ℂ) (N.vhg t) * (N.Pp t - N.ζr / (N.L : ℂ))).re) _ s
  convert h using 1
  rw [N.vhgd_eq s]
  simp only [QA, vhat, Pc]
  set P := N.Pp s - N.ζr / (N.L : ℂ)
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re]
  ring

lemma hasDerivAt_Φ2_in {s : ℝ} (hs : s ∈ Ioo 0 N.X.T) :
    HasDerivAt N.Φ2 (N.QMZ s - ((starRingEnd ℂ) (N.X.μ s * N.vhat s) *
      (N.X.β₂ s - (lam N.a N.d (N.R s) : ℂ) * (starRingEnd ℂ) (N.X.α s))).re) s := by
  have hμv : HasDerivAt (fun t => N.X.μ t * N.vhg t) (N.wm s) s :=
    (N.X.hasDerivAt_μ hs.1.le hs.2.ne).mul (N.hasDerivAt_vhg hs.1)
  have h := (hasDerivAt_re ((GeneralCoframeReduction.hasDerivAt_conj hμv).mul (N.hasDerivAt_Pm hs))).neg
  show HasDerivAt (fun t => -((starRingEnd ℂ) (N.X.μ t * N.vhg t) * N.Pm t).re) _ s
  convert h using 1
  simp only [QMZ, vhat]
  simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.add_re]
  ring

/-- The cross potential `Φ₁ - Φ₂`. -/
def Gc (s : ℝ) : ℝ := N.Φ1 s - N.Φ2 s

lemma wm_tail {s : ℝ} (hs : N.X.T < s) : N.wm s = 0 := by
  simp [wm, N.X.μ₁_tail hs, N.X.μ_tail hs.le]

lemma jx_tail {s : ℝ} (hs : N.X.T < s) : N.jx s = 0 := by
  simp [jx, N.X.hjtail s hs]

/-- **`(Φ₁ - Φ₂)' = 𝒬-density(v̂) - Re 𝒬-density(μv̂, z) + j ϖ Re(v̂̄ α)` off the break**, by the
slot identity at nonzero impact on the inner branch, and trivially on the tail. -/
lemma hasDerivAt_Gc {s : ℝ} (hs : 0 < s) (hsT : s ≠ N.X.T) :
    HasDerivAt N.Gc (N.QA s - N.QMZ s + N.jx s) s := by
  rcases lt_or_gt_of_ne hsT with h | h
  · have hin : s ∈ Ioo 0 N.X.T := ⟨hs, h⟩
    have h1 := N.hasDerivAt_Φ1 hs (N.X.hα₂ s hin)
    have h2 := N.hasDerivAt_Φ2_in hin
    have hsl := N.slots hin
    refine (h1.sub h2).congr_deriv ?_
    rw [hsl]
    simp only [jx, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  · have h1 := N.hasDerivAt_Φ1 hs (N.X.hasDerivAt_α₁_tail h)
    have h2 : HasDerivAt N.Φ2 0 s := by
      refine (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with t ht
      exact N.Φ2_tail ht.le
    refine (h1.sub h2).congr_deriv ?_
    rw [N.X.hβtail s h.le, N.jx_tail h]
    simp [QMZ, N.wm_tail h]

lemma cont_Φ2 {S : ℝ} (hS : N.X.T ≤ S) : ContinuousOn N.Φ2 (Icc 0 S) := by
  have hT := N.X.hT
  have h1 : ContinuousOn N.Φ2 (Icc 0 N.X.T) :=
    (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn
        ((N.X.continuousOn_μ.mono Icc_subset_Ici_self).mul (N.cont_vhg hT.le))).mul
        N.cont_Pm_in)).neg
  have h2 : ContinuousOn N.Φ2 (Icc N.X.T S) :=
    continuousOn_const.congr fun t ht => N.Φ2_tail ht.1
  rw [← Icc_union_Icc_eq_Icc hT.le hS]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

lemma cont_Gc {S : ℝ} (hS : N.X.T ≤ S) : ContinuousOn N.Gc (Icc 0 S) := by
  have hS0 : 0 ≤ S := le_trans N.X.hT.le hS
  have h1 : ContinuousOn N.Φ1 (Icc 0 S) :=
    (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (N.cont_vhg hS0)).mul
        (N.cont_Pc.mono Icc_subset_Ici_self))).neg
  exact h1.sub (N.cont_Φ2 hS)

lemma cont_wm : ContinuousOn N.wm (Icc 0 N.X.T) :=
  (N.X.continuousOn_μ₁.mul (N.cont_vhg N.X.hT.le)).add
    ((N.X.continuousOn_μ.mono Icc_subset_Ici_self).mul (N.cont_vhgd.mono Icc_subset_Ici_self))

lemma cont_vhat {S : ℝ} (hS : 0 ≤ S) : ContinuousOn N.vhat (Icc 0 S) :=
  (Complex.continuous_ofReal.comp_continuousOn ((cont_g N.hr).mono Icc_subset_Ici_self)).mul
    (N.cont_vhg hS)

lemma integrableOn_QMZ : IntegrableOn N.QMZ (Ioi 0) :=
  GeneralCoframeReduction.integrableOn_Ioi_of_Icc N.X.hT.le
    (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn N.cont_wm).mul N.cont_Pm_in)).neg
    fun s hs => by simp [QMZ, N.wm_tail hs]

lemma integrableOn_jx : IntegrableOn N.jx (Ioi 0) :=
  GeneralCoframeReduction.integrableOn_Ioi_of_Icc N.X.hT.le
    ((N.X.hjc.mul (N.X.continuousOn_ϖ.mono Icc_subset_Ici_self)).mul
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn (N.cont_vhat N.X.hT.le)).mul
          (N.X.continuousOn_α.mono Icc_subset_Ici_self))))
    fun _ hs => N.jx_tail hs

/-- **`eq:crossG` on one ray at nonzero impact.** Testing `-𝒜v̂ = A₀` against `v̂` and
`-𝒜z = B₀` against `μv̂`, the slot identity `A₀ = μ̄B₀ - jϖα` gives
`Re 𝒬(μv̂, z) - Re ∫ j v̂̄ ϖ α - 𝒬(v̂) = Re(ζ̄ (Φ⁺(∞) - ζ/L))`. The atom of `B₀` at the break is
paired with `μ(T) = 0`. -/
theorem cross_core : (∫ s in Ioi (0:ℝ), N.QMZ s) - (∫ s in Ioi (0:ℝ), N.jx s) -
    ∫ s in Ioi (0:ℝ), N.QA s =
      ((starRingEnd ℂ) N.ζr * (plus N.Φinf - N.ζr / (N.L : ℂ))).re := by
  have hφ : IntegrableOn (fun s => N.QA s - N.QMZ s + N.jx s) (Ioi 0) :=
    (N.integrableOn_QA.sub N.integrableOn_QMZ).add N.integrableOn_jx
  have heq : ∀ᶠ S in atTop, ∫ s in (0:ℝ)..S, (N.QA s - N.QMZ s + N.jx s) = N.Φ1 S := by
    filter_upwards [eventually_ge_atTop N.X.T] with S hS
    have h0 : N.Gc 0 = 0 := by simp [Gc, Φ1, Φ2, N.vhg_zero]
    have hS' : N.Gc S = N.Φ1 S := by simp only [Gc, N.Φ2_tail hS, sub_zero]
    rw [N.ftc_two_piece hS (N.cont_Gc hS) (fun s hs hsT _ => N.hasDerivAt_Gc hs hsT) hφ, h0, hS',
      sub_zero]
  have hlim := tendsto_nhds_unique (tendsto_ii hφ) (N.Φ1_tendsto.congr' (heq.mono fun S h => h.symm))
  have e1 := integral_add (N.integrableOn_QA.sub N.integrableOn_QMZ) N.integrableOn_jx
  have e2 := integral_sub N.integrableOn_QA N.integrableOn_QMZ
  simp only [Pi.sub_apply] at e1 e2
  rw [e1, e2] at hlim
  linarith

/-! ### The far value of `Φ⁺`: the moment identity on the second row -/

lemma hasDerivAt_Fy_in {s : ℝ} (hs : s ∈ Ioo 0 N.X.T) (m : Fin 2) :
    HasDerivAt (fun t => N.Fy t m)
      (g N.a N.d (N.R s) * (N.path.E₂ s 1 m + lam N.a N.d (N.R s) * N.y s m)) s := by
  have hg := N.hr.hasDerivAt_g hs.1.le
  have hgp := N.hr.hasDerivAt_g' hs.1.le
  have hy := (hasDerivAt_pi.1 (N.path.hasDerivAt_row_in hs 1)) m
  have hy₁ := (hasDerivAt_pi.1 (N.path.hasDerivAt_row₁_in hs 1)) m
  have hL := (hasDerivAt_pi.1 (hasDerivAt_Lam N.hr N.continuousOn_y hs.1)) m
  have h := ((hg.mul hy₁).sub (hgp.mul hy)).add hL
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp [Fy, Psi, Green.gp, y, y₁]
  · simp only [Pi.smul_apply, smul_eq_mul, y, BreakPath.row₂]
    ring

lemma hasDerivAt_FyT {s : ℝ} (hs : N.X.T < s) (m : Fin 2) :
    HasDerivAt (fun t => N.FyT t m) (g N.a N.d (N.R s) * (lam N.a N.d (N.R s) * N.y s m)) s := by
  have hs0 : 0 ≤ s := le_trans N.X.hT.le hs.le
  have hg := N.hr.hasDerivAt_g hs0
  have hgp := N.hr.hasDerivAt_g' hs0
  have hy := (hasDerivAt_pi.1 (N.path.hasDerivAt_row_out hs 1)) m
  have hL := (hasDerivAt_pi.1 (hasDerivAt_Lam N.hr N.continuousOn_y (lt_trans N.X.hT hs))) m
  have h := ((hg.mul_const ((1 : M2) 1 m)).sub (hgp.mul hy)).add hL
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp [FyT, PsiT, Psi, Green.gp, erow, y]
  · simp only [Pi.smul_apply, smul_eq_mul, y, erow]
    ring

lemma LambE_row1 (s : ℝ) (m : Fin 2) :
    (Lamb N.a (N.R s) N.bv * N.path.E s) 1 m = lam N.a N.d (N.R s) * N.y s m := by
  rw [show N.bv = ![N.d, 0] from rfl, Lamb_adapted, mul_apply2]
  simp [y, BreakPath.row]

lemma Tm_apply (i m : Fin 2) : N.Tm i m =
    ∫ s in Ioi (0:ℝ), (Kmat N.a N.d (N.R s) (lr N.a N.d N.R s) N.bv * N.path.E s) i m := by
  simp [Tm, Tmom, mIoi]

/-- **The moment identity on the second row.** `Λ_∞ + K_y = (𝒯₂ - e²)/L`: the far value of the
second-row Green flux is `(c - u) e² + (𝒯₂ - e²)/L`, as for the first row. It follows from
`eq:moment` (`BreakPath.moment_entry`) by integrating `(l Φ_y)' = (f/g²) Φ_y + l g D₂ y` across
the break, where `Φ_y` jumps by `g [y']`. -/
theorem LamInf_add_Ky (m : Fin 2) :
    N.LamInf m + N.Ky m = (N.Tm 1 m - (1 : M2) 1 m) / N.L := by
  have hL := N.L_pos
  have hLk : Lker N.a N.d ≠ 0 := N.L_pos.ne'
  have hT := N.X.hT
  have hIcc : Icc 0 N.X.T ⊆ Ici 0 := Icc_subset_Ici_self
  -- `eq:moment`, entry `(1, m)`
  have hmom := N.path.moment_entry N.hr N.hR0 N.hbv 1 m
  simp_rw [N.LambE_row1] at hmom
  rw [← N.Tm_apply] at hmom
  have eL : Lker N.a N.d = N.L := rfl
  have eA : N.path.A 1 m = N.X.u * (1 : M2) 1 m := by simp [path]
  rw [eL, eA] at hmom
  simp only [N.path_T] at hmom
  -- continuity of the pieces
  have cH := continuousOn_H0 N.hr (a := N.a) (d := N.d) (R := N.R)
  have cy := comp_cont N.continuousOn_y m
  have cly : ContinuousOn (fun s => lam N.a N.d (N.R s) * N.y s m) (Ici 0) := (cont_lam N.hr).mul cy
  have cE₂ : ContinuousOn (fun s => N.path.E₂ s 1 m) (Icc 0 N.X.T) := N.path.hE₂c 1 m
  have cwF : ContinuousOn (fun s => N.wt s * N.Fy s m) (Icc 0 N.X.T) :=
    (N.cont_wt hIcc).mul (comp_cont N.cont_Fy_in m)
  have cHin : ContinuousOn (fun s => H0 N.a N.d N.R s *
      (N.path.E₂ s 1 m + lam N.a N.d (N.R s) * N.y s m)) (Icc 0 N.X.T) :=
    (cH.mono hIcc).mul (cE₂.add (cly.mono hIcc))
  -- the inner piece
  have hdin : ∀ s ∈ Ioo 0 N.X.T, HasDerivAt (fun t => lr N.a N.d N.R t * N.Fy t m)
      (N.wt s * N.Fy s m + N.L * (H0 N.a N.d N.R s *
        (N.path.E₂ s 1 m + lam N.a N.d (N.R s) * N.y s m))) s := fun s hs => by
    refine ((hasDerivAt_lr N.hr hs.1.le).mul (N.hasDerivAt_Fy_in hs m)).congr_deriv ?_
    simp only [wt, H0, L]
    field_simp
  have hin := integral_eq_sub_of_hasDerivAt_of_le hT.le
    (((cont_lr N.hr).mono hIcc).mul (comp_cont N.cont_Fy_in m)) hdin
    ((cwF.add (continuousOn_const.mul cHin)).intervalIntegrable_of_Icc hT.le)
  have iB : IntervalIntegrable (fun s => N.L * (H0 N.a N.d N.R s *
      (N.path.E₂ s 1 m + lam N.a N.d (N.R s) * N.y s m))) volume 0 N.X.T :=
    (cHin.intervalIntegrable_of_Icc hT.le).const_mul N.L
  simp only [Pi.mul_apply] at hin
  rw [intervalIntegral.integral_add (cwF.intervalIntegrable_of_Icc hT.le) iB,
    intervalIntegral.integral_const_mul, lr_zero N.hR0, zero_mul, sub_zero] at hin
  -- the tail pieces
  have hHint : IntegrableOn (fun s => H0 N.a N.d N.R s * (lam N.a N.d (N.R s) * N.y s m))
      (Ioi N.X.T) := by
    have h := N.path.integrableOn_H0LE N.hr N.hR0 N.hbv 1 m
    simp_rw [N.LambE_row1] at h
    exact h
  have hout : ∀ S, N.X.T ≤ S → lr N.a N.d N.R S * N.FyT S m =
      lr N.a N.d N.R N.X.T * N.FyT N.X.T m + ((∫ s in N.X.T..S, N.wt s * N.FyT s m) +
        N.L * ∫ s in N.X.T..S, H0 N.a N.d N.R s * (lam N.a N.d (N.R s) * N.y s m)) := by
    intro S hS
    have hsub : Icc N.X.T S ⊆ Ici 0 := fun t ht => le_trans hT.le ht.1
    have c1 : ContinuousOn (fun s => N.wt s * N.FyT s m) (Icc N.X.T S) :=
      (N.cont_wt hsub).mul ((comp_cont N.cont_FyT m).mono Icc_subset_Ici_self)
    have c2 : ContinuousOn (fun s => H0 N.a N.d N.R s * (lam N.a N.d (N.R s) * N.y s m))
        (Icc N.X.T S) := (cH.mul cly).mono hsub
    have hd : ∀ s ∈ Ioo N.X.T S, HasDerivAt (fun t => lr N.a N.d N.R t * N.FyT t m)
        (N.wt s * N.FyT s m + N.L * (H0 N.a N.d N.R s * (lam N.a N.d (N.R s) * N.y s m))) s :=
      fun s hs => by
        refine ((hasDerivAt_lr N.hr (le_trans hT.le hs.1.le)).mul
          (N.hasDerivAt_FyT hs.1 m)).congr_deriv ?_
        simp only [wt, H0, L]
        field_simp
    have h := integral_eq_sub_of_hasDerivAt_of_le hS
      (((cont_lr N.hr).mono hsub).mul ((comp_cont N.cont_FyT m).mono Icc_subset_Ici_self)) hd
      ((c1.add (continuousOn_const.mul c2)).intervalIntegrable_of_Icc hS)
    have iB : IntervalIntegrable (fun s => N.L * (H0 N.a N.d N.R s *
        (lam N.a N.d (N.R s) * N.y s m))) volume N.X.T S :=
      (c2.intervalIntegrable_of_Icc hS).const_mul N.L
    simp only [Pi.mul_apply] at h
    rw [intervalIntegral.integral_add (c1.intervalIntegrable_of_Icc hS) iB,
      intervalIntegral.integral_const_mul] at h
    linarith
  -- the jump of `Φ_y` at the break
  have hjump : lr N.a N.d N.R N.X.T * N.FyT N.X.T m - lr N.a N.d N.R N.X.T * N.Fy N.X.T m =
      N.L * (H0 N.a N.d N.R N.X.T * ((1 : M2) 1 m - N.path.E₁ N.X.T 1 m)) := by
    simp only [FyT, Fy, PsiT, Psi, H0, L, erow, y₁, BreakPath.row₁, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  -- the limit
  have hlimL : Tendsto (fun S => lr N.a N.d N.R S * N.FyT S m) atTop
      (𝓝 (N.L * ((intercept N.a N.d - N.X.u) * (1 : M2) 1 m + N.LamInf m))) :=
    (tendsto_lr N.hr N.hR0).mul (comp_tendsto N.tendsto_FyT m)
  have hFy := tendsto_ii (N.integrableOn_fgFy m)
  have hKy : ∫ s in Ioi (0:ℝ), f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Fy s m = -N.L * N.Ky m := by
    simp only [Ky]; field_simp
  rw [hKy] at hFy
  have hlimR := (hFy.add_const (N.L * ((∫ s in (0:ℝ)..N.X.T, H0 N.a N.d N.R s *
      (N.path.E₂ s 1 m + lam N.a N.d (N.R s) * N.y s m)) +
      H0 N.a N.d N.R N.X.T * ((1 : M2) 1 m - N.path.E₁ N.X.T 1 m)))).add
    ((intervalIntegral_tendsto_integral_Ioi N.X.T hHint tendsto_id).const_mul N.L)
  have heq : ∀ᶠ S in atTop, lr N.a N.d N.R S * N.FyT S m =
      ((∫ s in (0:ℝ)..S, f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Fy s m) +
        N.L * ((∫ s in (0:ℝ)..N.X.T, H0 N.a N.d N.R s *
          (N.path.E₂ s 1 m + lam N.a N.d (N.R s) * N.y s m)) +
          H0 N.a N.d N.R N.X.T * ((1 : M2) 1 m - N.path.E₁ N.X.T 1 m))) +
      N.L * ∫ s in N.X.T..id S, H0 N.a N.d N.R s * (lam N.a N.d (N.R s) * N.y s m) := by
    filter_upwards [eventually_ge_atTop N.X.T] with S hS
    have hsplit : (∫ s in (0:ℝ)..S, f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 * N.Fy s m) =
        (∫ s in (0:ℝ)..N.X.T, N.wt s * N.Fy s m) + ∫ s in N.X.T..S, N.wt s * N.FyT s m := by
      have i1 : IntervalIntegrable (fun s => N.wt s * N.Fy s m) volume 0 N.X.T :=
        cwF.intervalIntegrable_of_Icc hT.le
      have i2 : IntervalIntegrable (fun s => N.wt s * N.Fy s m) volume N.X.T S := by
        have hsub : Icc N.X.T S ⊆ Ici 0 := fun t ht => le_trans hT.le ht.1
        refine (((N.cont_wt hsub).mul ((comp_cont N.cont_FyT m).mono
          Icc_subset_Ici_self)).intervalIntegrable_of_Icc (μ := volume) hS).congr ?_
        intro t ht
        rw [uIoc_of_le hS] at ht
        simp only [N.Fy_tail ht.1, Pi.mul_apply]
      show (∫ s in (0:ℝ)..S, N.wt s * N.Fy s m) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
      rw [uIoc_of_le hS] at ht
      simp only [N.Fy_tail ht.1]
    rw [hsplit, hout S hS]
    simp only [id]
    linarith [hjump]
  have huniq := tendsto_nhds_unique hlimL (hlimR.congr' (heq.mono fun S h => h.symm))
  have h1 : N.L * (1 / N.L * (N.Tm 1 m - (1 : M2) 1 m)) = N.Tm 1 m - (1 : M2) 1 m := by
    field_simp
  rw [eq_div_iff hL.ne']
  linear_combination huniq + N.L * hmom + h1

/-- **The far value of the Green flux** `Φ(∞) = (c - u) Id + (𝒯 - Id)/L`. -/
theorem Φinf_eq : N.Φinf = (intercept N.a N.d - N.X.u) • (1 : M2) + (1 / N.L) • (N.Tm - 1) := by
  have h0 := N.LamInf_add_Ky 0
  have h1 := N.LamInf_add_Ky 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Φinf, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, N.Cx_apply] <;>
    first
    | (rw [add_assoc, h0]; ring)
    | (rw [add_assoc, h1]; ring)
    | ring

/-- `Φ⁺(∞) = c - u + (𝒯⁺ - 1)/L`. -/
theorem plus_Φinf : plus N.Φinf = ((intercept N.a N.d - N.X.u : ℝ) : ℂ) +
    (plus N.Tm - 1) / (N.L : ℂ) := by
  rw [N.Φinf_eq, plus_add, plus_smul, plus_smul, plus_sub, plus_one]
  push_cast
  ring

/-- **`eq:crossG` on one ray, final form.** With the fitted constant `ζ = M⁺ = L H⁺ + 𝒯⁺ - 1`,
`Re 𝒬(μv̂, z) - Re ∫ j v̂̄ ϖ α - 𝒬(v̂) = -Re(ζ̄ (H⁺ + u - c))`: the boundary flux of the mean flux
`H⁺ + u - c`, whose sky mean vanishes once `⟨u⟩ = ⟨c⟩` (`eq:fit`). -/
theorem cross_identity : (∫ s in Ioi (0:ℝ), N.QMZ s) - (∫ s in Ioi (0:ℝ), N.jx s) -
    ∫ s in Ioi (0:ℝ), N.QA s =
      -((starRingEnd ℂ) N.ζr * (plus N.H + ((N.X.u - intercept N.a N.d : ℝ) : ℂ))).re := by
  rw [N.cross_core, N.plus_Φinf]
  have hL : (N.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 N.L_pos.ne'
  have hζ : N.ζr = (N.L : ℂ) * plus N.H + plus N.Tm - 1 := by
    rw [ζr, M, plus_sub, plus_add, plus_smul, plus_one]
  have e : ((intercept N.a N.d - N.X.u : ℝ) : ℂ) + (plus N.Tm - 1) / (N.L : ℂ) -
      N.ζr / (N.L : ℂ) = -(plus N.H + ((N.X.u - intercept N.a N.d : ℝ) : ℂ)) := by
    rw [hζ]; push_cast; field_simp; ring
  rw [e, mul_neg, Complex.neg_re]

/-! ## 8. Vertex bounds -/

lemma f_zero : f N.a (N.R 0) = 0 := by rw [N.hR0]; exact f_self N.hr.ha

lemma f_pos {s : ℝ} (hs : 0 < s) : 0 < f N.a (N.R s) := by
  have h := N.hr.strictMono (show (0:ℝ) ∈ Ici 0 from le_rfl) (show s ∈ Ici (0:ℝ) from hs.le) hs
  rw [N.hR0] at h
  have hR := N.hr.R_pos hs.le
  unfold f
  rw [sub_pos, div_lt_one hR]
  exact h

lemma kg_pos {t : ℝ} (ht : 0 ≤ t) : 0 < k N.a (N.R t) * g N.a N.d (N.R t) := by
  have := N.hr.ha
  have := N.hr.R_pos ht
  exact mul_pos (by unfold k; positivity) (Green.g_pos N.hr ht)

lemma cont_kg : ContinuousOn (fun t => k N.a (N.R t) * g N.a N.d (N.R t)) (Ici 0) :=
  (show ContinuousOn (fun t => k N.a (N.R t)) (Ici 0) from
    fun _ ht => (N.hr.hasDerivAt_k ht).continuousAt.continuousWithinAt).mul (cont_g N.hr)

/-- **`f ≍ s` at the vertex.** On `[0, S]`, `c s ≤ f(R(s)) ≤ C s` (`f(a) = 0`, `f' = k g > 0`). -/
lemma f_bounds {S : ℝ} (hS : 0 < S) : ∃ c C, 0 < c ∧ 0 < C ∧ ∀ s ∈ Icc 0 S,
    c * s ≤ f N.a (N.R s) ∧ f N.a (N.R s) ≤ C * s := by
  have hkg := N.cont_kg.mono (Icc_subset_Ici_self : Icc 0 S ⊆ Ici 0)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hS.le⟩ hkg
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hS.le⟩ hkg
  refine ⟨_, _, N.kg_pos hx.1, N.kg_pos hy.1, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; simp [N.f_zero]
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t => f N.a (N.R t))
      (fun t => k N.a (N.R t) * g N.a N.d (N.R t)) h
      ((cont_f N.hr).mono Icc_subset_Ici_self) (fun t ht => N.hr.hasDerivAt_f ht.1.le)
    simp only [N.f_zero, sub_zero] at hξeq
    have hξS : ξ ∈ Icc 0 S := ⟨hξ.1.le, le_trans hξ.2.le hs.2⟩
    have hf : f N.a (N.R s) = (k N.a (N.R ξ) * g N.a N.d (N.R ξ)) * s := by
      rw [hξeq]; field_simp
    rw [hf]
    exact ⟨mul_le_mul_of_nonneg_right (hmin hξS) h.le, mul_le_mul_of_nonneg_right (hmax hξS) h.le⟩

/-- `0 < g_min ≤ g ≤ g_max` on `[0, S]`. -/
lemma g_bounds {S : ℝ} (hS : 0 ≤ S) : ∃ m M, 0 < m ∧ ∀ s ∈ Icc 0 S,
    m ≤ g N.a N.d (N.R s) ∧ g N.a N.d (N.R s) ≤ M := by
  have hc := (cont_g N.hr).mono (Icc_subset_Ici_self : Icc 0 S ⊆ Ici 0)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hS⟩ hc
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hS⟩ hc
  exact ⟨_, _, Green.g_pos N.hr hx.1, fun s hs => ⟨hmin hs, hmax hs⟩⟩

lemma bound_Pc_norm : ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s → ‖N.Pc s‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_tendsto (continuous_norm.comp_continuousOn N.cont_Pc)
    ((continuous_norm.tendsto _).comp N.tendsto_Pc)
  exact ⟨B, hB0, fun s hs => le_trans (le_abs_self _) (hB s hs)⟩

/-- `|(v̂/g)'| ≤ K s` on `[0, S]`. -/
lemma bound_vhgd {S : ℝ} (hS : 0 < S) : ∃ K, 0 ≤ K ∧ ∀ s ∈ Icc 0 S, ‖N.vhgd s‖ ≤ K * s := by
  obtain ⟨c, C, hc, hC, hf⟩ := N.f_bounds hS
  obtain ⟨m, M, hm, hg⟩ := N.g_bounds hS.le
  obtain ⟨B, hB0, hB⟩ := N.bound_Pc_norm
  refine ⟨C / m ^ 2 * B, by positivity, fun s hs => ?_⟩
  have hgs := hg s hs
  have hfs := hf s hs
  have hf0 : 0 ≤ f N.a (N.R s) := le_trans (mul_nonneg hc.le hs.1) hfs.1
  rw [N.vhgd_eq s, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by unfold wt; exact div_nonneg hf0 (sq_nonneg _))]
  have h1 : N.wt s ≤ C / m ^ 2 * s := by
    unfold wt
    rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le hm hgs.1) 2)]
    calc f N.a (N.R s) ≤ C * s := hfs.2
      _ = C / m ^ 2 * s * m ^ 2 := by field_simp
      _ ≤ C / m ^ 2 * s * g N.a N.d (N.R s) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hgs.1 2)
            (by have := hs.1; positivity)
  calc N.wt s * ‖N.Pc s‖ ≤ C / m ^ 2 * s * B :=
        mul_le_mul h1 (hB s hs.1) (norm_nonneg _) (by have := hs.1; positivity)
    _ = C / m ^ 2 * B * s := by ring

/-- `v̂/g = ∫_0^s (v̂/g)'`. -/
lemma vhg_eq_integral {s : ℝ} (hs : 0 ≤ s) : N.vhg s = ∫ t in (0:ℝ)..s, N.vhgd t := by
  have h := integral_eq_sub_of_hasDerivAt_of_le hs (N.cont_vhg hs)
    (fun t ht => N.hasDerivAt_vhg ht.1)
    ((N.cont_vhgd.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs)
  rw [h, N.vhg_zero, sub_zero]

/-- `|v̂/g| ≤ K s²` on `[0, S]`. -/
lemma bound_vhg {S : ℝ} (hS : 0 < S) : ∃ K, 0 ≤ K ∧ ∀ s ∈ Icc 0 S, ‖N.vhg s‖ ≤ K * s ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := N.bound_vhgd hS
  refine ⟨K, hK0, fun s hs => ?_⟩
  rw [N.vhg_eq_integral hs.1]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := K * s)
    (f := N.vhgd) fun t ht => by
      rw [uIoc_of_le hs.1] at ht
      exact le_trans (hK t ⟨ht.1.le, le_trans ht.2 hs.2⟩)
        (mul_le_mul_of_nonneg_left ht.2 hK0)
  rw [sub_zero, abs_of_nonneg hs.1] at h
  calc _ ≤ K * s * s := h
    _ = K * s ^ 2 := by ring

/-! ## 9. The improper two-piece Picone identity at nonzero impact -/

/-- The Dirichlet weight `W = g²/f`. -/
def Wt (s : ℝ) : ℝ := g N.a N.d (N.R s) ^ 2 / f N.a (N.R s)

/-- `v̂' = g'(v̂/g) + g(v̂/g)'`. -/
def vhat' (s : ℝ) : ℂ :=
  (Green.gp N.a N.d N.R s : ℂ) * N.vhg s + (g N.a N.d (N.R s) : ℂ) * N.vhgd s

lemma hasDerivAt_vhat {s : ℝ} (hs : 0 < s) : HasDerivAt N.vhat (N.vhat' s) s := by
  have h := (N.hr.hasDerivAt_g hs.le).ofReal_comp.mul (N.hasDerivAt_vhg hs)
  refine h.congr_deriv ?_
  simp only [vhat', Green.gp]

/-- The Picone test field `Y₀ = √ϖ v̂`. -/
def Yc (s : ℝ) : ℂ := ((Real.sqrt (N.X.ϖ s) : ℝ) : ℂ) * N.vhat s

/-- `Y₀' = √ϖ v̂' + (ϖ'/(2√ϖ)) v̂`. -/
def Yc' (s : ℝ) : ℂ := ((Real.sqrt (N.X.ϖ s) : ℝ) : ℂ) * N.vhat' s +
  ((-2 * ((starRingEnd ℂ) (N.X.μ s) * N.X.μ₁ s).re / (2 * Real.sqrt (N.X.ϖ s)) : ℝ) : ℂ) *
    N.vhat s

/-- `(g²/f)|(μv̂/g)'|²`, the integrand of `𝒬(μv̂)`. -/
def QM (s : ℝ) : ℝ := N.Wt s * Complex.normSq (N.wm s)
/-- The Picone bulk with the matter term. -/
def bulkJ (s : ℝ) : ℝ := Picone.bulk N.a N.d N.R N.X.r N.X.r₁ N.X.j N.X.ωs N.Yc N.Yc' s
/-- The non-matter Picone bulk. -/
def bulkNM (s : ℝ) : ℝ := Picone.bulk N.a N.d N.R N.X.r N.X.r₁ (fun _ => 0) N.X.ωs N.Yc N.Yc' s
/-- The Picone flux `δ|Y₀|²/f`. -/
def pflux (s : ℝ) : ℝ := Picone.flux N.a N.d N.R N.X.r N.X.r₁ N.Yc s
/-- `j|Y₀|²/f`. -/
def PJ (s : ℝ) : ℝ := N.X.j s * Complex.normSq (N.Yc s) / f N.a (N.R s)

lemma hasDerivAt_Yc {s : ℝ} (hs : 0 < s) (hsT : s ≠ N.X.T) : HasDerivAt N.Yc (N.Yc' s) s :=
  PerRayDerivations.hasDerivAt_Y0 (N.X.hasDerivAt_μ hs.le hsT) (N.hasDerivAt_vhat hs)
    (N.X.normSq_μ_lt hs.le)

/-- **The Picone integrand at nonzero impact**: the Picone left side with `γ = g'/g` is the
difference of the densities of `𝒬(v̂)` and `𝒬(μv̂)`. -/
lemma lhs_eq {s : ℝ} (hs : 0 < s) :
    Picone.lhs N.a N.d N.R N.X.σ2 N.X.ωs N.Yc N.Yc' s = N.QA s - N.QM s := by
  have hϖ := N.X.ϖ_pos hs.le
  have hf := N.f_pos hs
  have hg := Green.g_pos N.hr hs.le
  have hid := PerRayDerivations.picone_integrand_identity (N.vhat s) (N.vhat' s) (N.X.μ s)
    (N.X.μ₁ s) (Picone.G1 N.a N.d N.R s / Picone.G N.a N.d N.R s) (Real.sqrt (N.X.ϖ s))
    (Real.sqrt_pos.2 hϖ) (by rw [Real.sq_sqrt hϖ.le]; rfl)
  unfold Picone.lhs Yc Yc' ShearRay.ωs ShearRay.σ2
  set S := Real.sqrt (N.X.ϖ s) with hSdef
  have hS2 : S ^ 2 = N.X.ϖ s := Real.sq_sqrt hϖ.le
  rw [← hS2, ← hid]
  have hg' : (g N.a N.d (N.R s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg.ne'
  have e3 : N.vhat' s - ((Picone.G1 N.a N.d N.R s / Picone.G N.a N.d N.R s : ℝ) : ℂ) * N.vhat s =
      (g N.a N.d (N.R s) : ℂ) * N.vhgd s := by
    simp only [vhat', vhat, Picone.G1, Picone.G, Green.gp]
    push_cast; field_simp; ring
  have e4 : N.X.μ₁ s * N.vhat s + N.X.μ s * N.vhat' s -
      ((Picone.G1 N.a N.d N.R s / Picone.G N.a N.d N.R s : ℝ) : ℂ) * (N.X.μ s * N.vhat s) =
      (g N.a N.d (N.R s) : ℂ) * N.wm s := by
    simp only [vhat', vhat, wm, Picone.G1, Picone.G, Green.gp]
    push_cast; field_simp; ring
  rw [e3, e4]
  unfold QA QM Wt Pc
  rw [N.vhgd_eq s, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal]
  unfold wt Picone.F
  field_simp

lemma hasDerivAt_pflux {s : ℝ} (hs : 0 < s) (hsT : s ≠ N.X.T) :
    HasDerivAt N.pflux (N.QA s - N.QM s - N.bulkJ s) s := by
  have h := Picone.picone_total_at (a := N.a) (d := N.d) (R := N.R) (r := N.X.r)
    (r₁ := N.X.r₁) (r₂ := N.X.r₂) (σ2 := N.X.σ2) (j := N.X.j) (ω := N.X.ωs) (Y := N.Yc)
    (Y' := N.Yc') N.hr.ha N.hr.hd0 N.hr.hd (N.hr.hge s hs.le) (N.hr.hderiv s hs.le)
    (N.X.hasDerivAt_r hs.le hsT) (N.X.hasDerivAt_r₁ hs hsT) (N.f_pos hs) (N.X.r_pos hs.le)
    (N.X.focus_off hs hsT) (N.hasDerivAt_Yc hs hsT)
  rw [N.lhs_eq hs] at h
  exact h

lemma bulkJ_eq (s : ℝ) : N.bulkJ s = N.bulkNM s + N.PJ s := by
  unfold bulkJ bulkNM Picone.bulk PJ Picone.F
  ring

lemma bulkJ_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ N.bulkJ s :=
  Picone.bulk_nonneg (N.f_pos hs) (N.X.hj0 s)

lemma bulkNM_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ N.bulkNM s :=
  Picone.bulk_nonneg (N.f_pos hs) le_rfl

lemma pflux_zero : N.pflux 0 = 0 := by
  unfold pflux Picone.flux
  rw [show Picone.F N.a N.R 0 = 0 from N.f_zero, div_zero, zero_mul]

lemma cont_vhat_Ioi : ContinuousOn N.vhat (Ioi 0) := fun _ hs =>
  (N.hasDerivAt_vhat hs).continuousAt.continuousWithinAt

lemma cont_Yc : ContinuousOn N.Yc (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn
    (N.X.continuousOn_ϖ.mono Ioi_subset_Ici_self))).mul N.cont_vhat_Ioi

lemma continuousOn_pflux : ContinuousOn N.pflux (Ioi 0) := by
  have hI : Ioi (0:ℝ) ⊆ Ici 0 := Ioi_subset_Ici_self
  have cr := N.X.continuousOn_r.mono hI
  have cr₁ := N.X.continuousOn_r₁.mono hI
  have cF := (cont_f N.hr).mono hI
  have cF1 := N.cont_kg.mono hI
  have cG := (cont_g N.hr).mono hI
  have cG1 := (cont_gp N.hr).mono hI
  have hδ := ((cr₁.div cr fun t ht => (N.X.r_pos (le_of_lt ht)).ne').add
    (cF1.div (continuousOn_const.mul cF) fun t ht => mul_ne_zero two_ne_zero (N.f_pos ht).ne')).sub
    (cG1.div cG fun t ht => (Green.g_pos N.hr (le_of_lt ht)).ne')
  refine ((hδ.div cF fun t ht => (N.f_pos ht).ne').mul
    (Complex.continuous_normSq.comp_continuousOn N.cont_Yc)).congr fun t _ => ?_
  rfl

/-- The flux vanishes at the vertex: `δ = O(1/s)`, `Y₀ = O(s²)`, `f ≍ s`. -/
lemma tendsto_pflux_zero : Tendsto N.pflux (𝓝[>] 0) (𝓝 0) := by
  have h01 : Icc (0:ℝ) 1 ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (N.X.continuousOn_r₁.mono h01)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩
    (N.X.continuousOn_r.mono h01)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn ((cont_gp N.hr).mono h01)
  obtain ⟨y, hy, hmaxkg⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    (N.cont_kg.mono h01)
  obtain ⟨c, C, hc, hC, hf⟩ := N.f_bounds one_pos
  obtain ⟨mg, Mg, hmg, hg⟩ := N.g_bounds zero_le_one
  obtain ⟨K, hK0, hK⟩ := N.bound_vhg one_pos
  set m := N.X.r x
  have hm0 : 0 < m := N.X.r_pos hx.1
  have hB₁0 : 0 ≤ B₁ := le_trans (norm_nonneg _) (hB₁ 0 ⟨le_rfl, zero_le_one⟩)
  have hB₂0 : 0 ≤ B₂ := le_trans (norm_nonneg _) (hB₂ 0 ⟨le_rfl, zero_le_one⟩)
  set Mkg := k N.a (N.R y) * g N.a N.d (N.R y)
  have hMkg : 0 < Mkg := N.kg_pos hy.1
  have hMg : 0 < Mg := lt_of_lt_of_le hmg
    (le_trans (hg 0 ⟨le_rfl, zero_le_one⟩).1 (hg 0 ⟨le_rfl, zero_le_one⟩).2)
  set Kc := max (max (B₁ / m + Mkg / (2 * c) + B₂ / mg) (Mg ^ 2 * K ^ 2)) (1 / c) with hKc
  have hKc1 : 1 / c ≤ Kc := le_max_right _ _
  have hKcpos : 0 < Kc := lt_of_lt_of_le (by positivity) hKc1
  refine Picone.flux_tendsto_zero (δf := Picone.δ N.a N.d N.R N.X.r N.X.r₁)
    (Ff := Picone.F N.a N.R) (P := fun s => Complex.normSq (N.Yc s)) hKcpos one_pos ?_
    (fun s => Complex.normSq_nonneg _) ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs0.le, hs.2.le⟩
    have hfs := hf s hsI
    have hgs := hg s hsI
    have hfpos : 0 < f N.a (N.R s) := N.f_pos hs0
    have hgpos : 0 < g N.a N.d (N.R s) := lt_of_lt_of_le hmg hgs.1
    unfold Picone.δ Picone.F1 Picone.F Picone.G1 Picone.G
    have e1 : |N.X.r₁ s / N.X.r s| ≤ B₁ / m := by
      rw [abs_div, abs_of_pos (N.X.r_pos hs0.le)]
      have h1 := hB₁ s hsI
      rw [Real.norm_eq_abs] at h1
      exact div_le_div₀ hB₁0 h1 hm0 (hmin hsI)
    have e2 : k N.a (N.R s) * g N.a N.d (N.R s) / (2 * f N.a (N.R s)) ≤ Mkg / (2 * c) / s := by
      rw [div_div, div_le_div_iff₀ (mul_pos two_pos hfpos) (by positivity)]
      have h3 : 2 * c * s ≤ 2 * f N.a (N.R s) := by linarith [hfs.1]
      exact mul_le_mul (hmaxkg hsI) h3 (by positivity) hMkg.le
    have e2' : 0 ≤ k N.a (N.R s) * g N.a N.d (N.R s) / (2 * f N.a (N.R s)) :=
      div_nonneg (N.kg_pos hs0.le).le (mul_pos two_pos hfpos).le
    have e3 : |(1 - k N.a (N.R s) * N.d ^ 2 / 2) / g N.a N.d (N.R s)| ≤ B₂ / mg := by
      rw [abs_div, abs_of_pos hgpos]
      have h1 := hB₂ s hsI
      rw [Real.norm_eq_abs] at h1
      exact div_le_div₀ hB₂0 h1 hmg hgs.1
    calc |N.X.r₁ s / N.X.r s + k N.a (N.R s) * g N.a N.d (N.R s) / (2 * f N.a (N.R s)) -
          (1 - k N.a (N.R s) * N.d ^ 2 / 2) / g N.a N.d (N.R s)|
        ≤ |N.X.r₁ s / N.X.r s| + |k N.a (N.R s) * g N.a N.d (N.R s) / (2 * f N.a (N.R s))| +
          |(1 - k N.a (N.R s) * N.d ^ 2 / 2) / g N.a N.d (N.R s)| :=
          le_trans (abs_sub _ _) (add_le_add_left (abs_add_le _ _) _)
      _ ≤ B₁ / m + Mkg / (2 * c) / s + B₂ / mg := by
          rw [abs_of_nonneg e2']; linarith
      _ ≤ (B₁ / m + Mkg / (2 * c) + B₂ / mg) / s := by
          rw [add_div, add_div]
          have h1 : B₁ / m ≤ B₁ / m / s := by
            rw [le_div_iff₀ hs0]; nlinarith [div_nonneg hB₁0 hm0.le, hs.2]
          have h2 : B₂ / mg ≤ B₂ / mg / s := by
            rw [le_div_iff₀ hs0]; nlinarith [div_nonneg hB₂0 hmg.le, hs.2]
          linarith
      _ ≤ Kc / s := div_le_div_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) hs0.le
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs0.le, hs.2.le⟩
    have hϖ1 := N.X.ϖ_le_one s
    have hϖ0 := (N.X.ϖ_pos hs0.le).le
    have hgs := hg s hsI
    have hgpos : 0 < g N.a N.d (N.R s) := lt_of_lt_of_le hmg hgs.1
    simp only [Yc, vhat, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [Real.mul_self_sqrt hϖ0, Complex.normSq_eq_norm_sq]
    have hq := hK s hsI
    have hq2 : ‖N.vhg s‖ ^ 2 ≤ (K * s ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    have hg2 : g N.a N.d (N.R s) * g N.a N.d (N.R s) ≤ Mg ^ 2 := by nlinarith [hgs.2]
    calc N.X.ϖ s * (g N.a N.d (N.R s) * g N.a N.d (N.R s) * ‖N.vhg s‖ ^ 2)
        ≤ 1 * (Mg ^ 2 * (K * s ^ 2) ^ 2) :=
          mul_le_mul hϖ1 (mul_le_mul hg2 hq2 (sq_nonneg _) (by positivity)) (by positivity)
            zero_le_one
      _ = Mg ^ 2 * K ^ 2 * s ^ 4 := by ring
      _ ≤ Kc * s ^ 4 := mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hfs := hf s ⟨hs0.le, hs.2.le⟩
    unfold Picone.F
    calc s / Kc ≤ s / (1 / c) := div_le_div_of_nonneg_left hs0.le (by positivity) hKc1
      _ = c * s := by field_simp
      _ ≤ f N.a (N.R s) := hfs.1

/-! ### The far flux of the Picone identity (`eq:far`) -/

lemma f_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f N.a (N.R s) := by
  unfold f
  rw [sub_nonneg, div_le_one (N.hr.R_pos hs)]
  exact N.hr.hge s hs

lemma tendsto_sqrt_f : Tendsto (fun s => Real.sqrt (f N.a (N.R s))) atTop (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp (tendsto_f N.hr N.hR0)
  rw [Real.sqrt_one] at h
  exact h

omit N in
lemma sqrt_aux (t A Rv x : ℝ) (ht : 0 ≤ t) (ht2 : t ^ 2 = 1 - A / Rv) :
    x * t - x = -A * (x / Rv) / (t + 1) := by
  have h1 : t + 1 ≠ 0 := by linarith
  calc x * t - x = x * (t ^ 2 - 1) / (t + 1) := by field_simp; ring
    _ = -A * (x / Rv) / (t + 1) := by rw [ht2]; ring

lemma sq_sqrt_f {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (f N.a (N.R s)) ^ 2 = 1 - N.a / N.R s := by
  rw [Real.sq_sqrt (N.f_nonneg hs)]; rfl

lemma tendsto_add_div_R (u : ℝ) : Tendsto (fun s => (s + u) / N.R s) atTop (𝓝 1) := by
  have h := (tendsto_s_div_R N.hr N.hR0).add ((tendsto_inv_R N.hr N.hR0).const_mul u)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  have := N.hr.R_pos hs
  field_simp

lemma tendsto_sqrt_f_sub (u : ℝ) :
    Tendsto (fun s => (s + u) * Real.sqrt (f N.a (N.R s)) - (s + u)) atTop (𝓝 (-N.a / 2)) := by
  have h := ((N.tendsto_add_div_R u).const_mul (-N.a)).div (N.tendsto_sqrt_f.add_const 1)
    (by norm_num)
  have e : -N.a * 1 / (1 + 1) = -N.a / 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  simp only [Pi.div_apply]
  rw [sqrt_aux _ N.a (N.R s) (s + u) (Real.sqrt_nonneg _) (N.sq_sqrt_f hs)]

lemma tendsto_g_sub_s : Tendsto (fun s => g N.a N.d (N.R s) - s) atTop (𝓝 (intercept N.a N.d)) := by
  have h := (tendsto_g_sub N.hr N.hR0).sub (((tendsto_k_mul_s N.hr N.hR0).mul_const (N.d ^ 2)).div_const 2)
  simp only [zero_mul, zero_div, sub_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  ring

lemma tendsto_g_div_s : Tendsto (fun s => g N.a N.d (N.R s) / s) atTop (𝓝 1) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
  have h := (N.tendsto_g_sub_s.mul hinv).add_const 1
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  field_simp
  ring

/-- **`eq:far` at nonzero impact.** On the tail `Y₀ = v̂ = g(v̂/g)`, `r = s + u`, and
`δ|Y₀|²/f → (c - u + a/2)|ζ|²`. -/
lemma tendsto_pflux_atTop : Tendsto N.pflux atTop
    (𝓝 ((intercept N.a N.d - N.X.u + N.a / 2) * Complex.normSq N.ζr)) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
  have hH : Tendsto (fun s => Picone.h0 N.a N.R N.X.r s - s) atTop
      (𝓝 (N.X.u - N.a / 2)) := by
    have h := (N.tendsto_sqrt_f_sub N.X.u).const_add N.X.u
    rw [show N.X.u + -N.a / 2 = N.X.u - N.a / 2 by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop N.X.T] with s hs
    simp only [Picone.h0, Picone.F, N.X.r_tail hs]
    ring
  have hH' : Tendsto (fun s => s * (Picone.h0' N.a N.d N.R N.X.r N.X.r₁ s - 1)) atTop (𝓝 0) := by
    have h1 := N.tendsto_sqrt_f_sub 0
    simp only [add_zero] at h1
    have hD := tendsto_D N.hr N.hR0
    have h2 := ((((N.tendsto_add_div_R 0).mul (N.tendsto_add_div_R N.X.u)).mul hD).div
      N.tendsto_sqrt_f one_ne_zero).const_mul (N.a / 2)
    have h := h1.add h2
    rw [show -N.a / 2 + N.a / 2 * (1 * 1 * 1 / 1) = 0 by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop N.X.T, eventually_gt_atTop 0] with s hs hs0
    have hR := N.hr.R_pos hs0.le
    have hf := N.f_pos hs0
    have hsq : 0 < Real.sqrt (f N.a (N.R s)) := Real.sqrt_pos.2 hf
    simp only [Pi.div_apply, Picone.h0', Picone.F, Picone.F1, N.X.r_tail hs, N.X.r₁_tail hs,
      add_zero]
    unfold k g
    field_simp
    ring
  have hG' : Tendsto (fun s => s * ((1 - k N.a (N.R s) * N.d ^ 2 / 2) - 1)) atTop (𝓝 0) := by
    have h := ((tendsto_k_mul_s N.hr N.hR0).mul_const (N.d ^ 2)).div_const (-2)
    simp only [zero_mul, zero_div] at h
    refine h.congr' (Eventually.of_forall fun s => ?_)
    ring
  have hP : Tendsto (fun s => Complex.normSq (N.Yc s) / s ^ 2) atTop (𝓝 (Complex.normSq N.ζr)) := by
    have h := (N.tendsto_g_div_s.pow 2).mul ((Complex.continuous_normSq.tendsto _).comp N.tendsto_vhg)
    rw [one_pow, one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop N.X.T, eventually_gt_atTop 0] with s hs hs0
    simp only [Function.comp_apply, Yc, vhat, N.X.ϖ_tail hs, Real.sqrt_one, Complex.ofReal_one,
      one_mul, Complex.normSq_mul, Complex.normSq_ofReal]
    field_simp
  have h := Picone.flux_tendsto_atTop hH N.tendsto_g_sub_s hH' hG' hP (tendsto_f N.hr N.hR0)
  rw [show (intercept N.a N.d - (N.X.u - N.a / 2)) = intercept N.a N.d - N.X.u + N.a / 2 by ring]
    at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs0
  have hf := N.f_pos hs0
  simp only [pflux, Picone.flux, Picone.δ,
    Picone.h0'_div_h0_at (a := N.a) (d := N.d) (R := N.R) (r := N.X.r) (r₁ := N.X.r₁) hf
      (N.X.r_pos hs0.le)]
  rfl

/-! ### Integrability and the improper Picone identity -/

lemma cont_Wt : ContinuousOn N.Wt (Ioi 0) :=
  (((cont_g N.hr).mono Ioi_subset_Ici_self).pow 2).div ((cont_f N.hr).mono Ioi_subset_Ici_self)
    fun _ ht => (N.f_pos ht).ne'

lemma norm_wm_le : ∃ Kw, 0 ≤ Kw ∧ ∀ s ∈ Icc 0 N.X.T, ‖N.wm s‖ ≤ Kw * s := by
  have hT := N.X.hT
  obtain ⟨K₁, hK₁0, hK₁⟩ := N.bound_vhg hT
  obtain ⟨K₂, hK₂0, hK₂⟩ := N.bound_vhgd hT
  obtain ⟨Mμ, hMμ0, hMμ⟩ := N.X.exists_bound_μ₁
  refine ⟨Mμ * K₁ * N.X.T + K₂, by positivity, fun s hs => ?_⟩
  have e1 := hMμ s hs
  have e2 := hK₁ s hs
  have e3 := N.X.norm_μ_le hs.1
  have e4 := hK₂ s hs
  calc ‖N.wm s‖ ≤ ‖N.X.μ₁ s‖ * ‖N.vhg s‖ + ‖N.X.μ s‖ * ‖N.vhgd s‖ := by
        refine le_trans (norm_add_le _ _) (le_of_eq ?_); rw [norm_mul, norm_mul]
    _ ≤ Mμ * (K₁ * s ^ 2) + 1 * (K₂ * s) :=
        add_le_add (mul_le_mul e1 e2 (norm_nonneg _) hMμ0)
          (mul_le_mul e3 e4 (norm_nonneg _) zero_le_one)
    _ ≤ (Mμ * K₁ * N.X.T + K₂) * s := by
        have : s ^ 2 ≤ N.X.T * s := by nlinarith [hs.1, hs.2]
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hMμ0 hK₁0)]

lemma integrableOn_QM : IntegrableOn N.QM (Ioi 0) := by
  have hT := N.X.hT
  obtain ⟨c, C, hc, hC, hf⟩ := N.f_bounds hT
  obtain ⟨mg, Mg, hmg, hg⟩ := N.g_bounds hT.le
  obtain ⟨Kw, hKw0, hKw⟩ := N.norm_wm_le
  refine PerRayDerivations.integrableOn_Ioi_of_Ioc hT.le
    ((N.cont_Wt.mono Ioc_subset_Ioi_self).mul (Complex.continuous_normSq.comp_continuousOn
      (N.cont_wm.mono Ioc_subset_Icc_self))) (M := Mg ^ 2 * Kw ^ 2 * N.X.T / c) ?_
    fun s hs => by simp [QM, N.wm_tail hs]
  intro s hs
  have hsI : s ∈ Icc 0 N.X.T := Ioc_subset_Icc_self hs
  have hs0 : 0 < s := hs.1
  have hgs := hg s hsI
  have hfs := hf s hsI
  have hgpos : 0 < g N.a N.d (N.R s) := lt_of_lt_of_le hmg hgs.1
  have hfpos := N.f_pos hs0
  have hQ0 : 0 ≤ N.QM s := mul_nonneg (div_nonneg (sq_nonneg _) hfpos.le) (Complex.normSq_nonneg _)
  rw [abs_of_nonneg hQ0]
  unfold QM Wt
  rw [Complex.normSq_eq_norm_sq, div_mul_eq_mul_div]
  have hw := hKw s hsI
  have hnum : g N.a N.d (N.R s) ^ 2 * ‖N.wm s‖ ^ 2 ≤ Mg ^ 2 * (Kw * s) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ hgpos.le hgs.2 2) (pow_le_pow_left₀ (norm_nonneg _) hw 2)
      (by positivity) (by positivity)
  calc g N.a N.d (N.R s) ^ 2 * ‖N.wm s‖ ^ 2 / f N.a (N.R s)
      ≤ Mg ^ 2 * (Kw * s) ^ 2 / (c * s) :=
        div_le_div₀ (by positivity) hnum (by positivity) hfs.1
    _ = Mg ^ 2 * Kw ^ 2 * s / c := by field_simp
    _ ≤ Mg ^ 2 * Kw ^ 2 * N.X.T / c := by
        gcongr; exact hs.2

lemma integrableOn_PJ : IntegrableOn N.PJ (Ioi 0) := by
  have hT := N.X.hT
  obtain ⟨c, C, hc, hC, hf⟩ := N.f_bounds hT
  obtain ⟨mg, Mg, hmg, hg⟩ := N.g_bounds hT.le
  obtain ⟨K, hK0, hK⟩ := N.bound_vhg hT
  obtain ⟨Mj, hMj⟩ := isCompact_Icc.exists_bound_of_continuousOn N.X.hjc
  refine PerRayDerivations.integrableOn_Ioi_of_Ioc hT.le ?_
    (M := Mj * (Mg ^ 2 * K ^ 2 * N.X.T ^ 3) / c) ?_
    fun s hs => by simp [PJ, N.X.hjtail s hs]
  · exact ((N.X.hjc.mono Ioc_subset_Icc_self).mul (Complex.continuous_normSq.comp_continuousOn
      (N.cont_Yc.mono Ioc_subset_Ioi_self))).div ((cont_f N.hr).mono
        (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)) fun _ ht => (N.f_pos ht.1).ne'
  · intro s hs
    have hsI : s ∈ Icc 0 N.X.T := Ioc_subset_Icc_self hs
    have hs0 : 0 < s := hs.1
    have hgs := hg s hsI
    have hfs := hf s hsI
    have hgpos : 0 < g N.a N.d (N.R s) := lt_of_lt_of_le hmg hgs.1
    have hfpos := N.f_pos hs0
    have hj := hMj s hsI
    rw [Real.norm_eq_abs, abs_of_nonneg (N.X.hj0 s)] at hj
    have hϖ1 := N.X.ϖ_le_one s
    have hϖ0 := (N.X.ϖ_pos hs0.le).le
    have hY : Complex.normSq (N.Yc s) ≤ Mg ^ 2 * K ^ 2 * s ^ 4 := by
      simp only [Yc, vhat, Complex.normSq_mul, Complex.normSq_ofReal]
      rw [Real.mul_self_sqrt hϖ0, Complex.normSq_eq_norm_sq]
      have hq2 : ‖N.vhg s‖ ^ 2 ≤ (K * s ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK s hsI) 2
      have hg2 : g N.a N.d (N.R s) * g N.a N.d (N.R s) ≤ Mg ^ 2 := by nlinarith [hgs.2]
      calc N.X.ϖ s * (g N.a N.d (N.R s) * g N.a N.d (N.R s) * ‖N.vhg s‖ ^ 2)
          ≤ 1 * (Mg ^ 2 * (K * s ^ 2) ^ 2) :=
            mul_le_mul hϖ1 (mul_le_mul hg2 hq2 (sq_nonneg _) (by positivity)) (by positivity)
              zero_le_one
        _ = Mg ^ 2 * K ^ 2 * s ^ 4 := by ring
    have hP0 : 0 ≤ N.PJ s :=
      div_nonneg (mul_nonneg (N.X.hj0 s) (Complex.normSq_nonneg _)) hfpos.le
    rw [abs_of_nonneg hP0]
    unfold PJ
    calc N.X.j s * Complex.normSq (N.Yc s) / f N.a (N.R s)
        ≤ Mj * (Mg ^ 2 * K ^ 2 * s ^ 4) / (c * s) :=
          div_le_div₀ (by have := le_trans (N.X.hj0 s) hj; positivity)
            (mul_le_mul hj hY (Complex.normSq_nonneg _) (le_trans (N.X.hj0 s) hj))
            (by positivity) hfs.1
      _ = Mj * (Mg ^ 2 * K ^ 2 * s ^ 3) / c := by field_simp
      _ ≤ Mj * (Mg ^ 2 * K ^ 2 * N.X.T ^ 3) / c := by
          have hMj0 : 0 ≤ Mj := le_trans (N.X.hj0 s) hj
          gcongr
          exact hs.2

lemma continuousOn_QA : ContinuousOn N.QA (Ici 0) :=
  (N.cont_wt subset_rfl).mul (Complex.continuous_normSq.comp_continuousOn N.cont_Pc)

lemma continuousOn_QM_in : ContinuousOn N.QM (Ioo 0 N.X.T) :=
  (N.cont_Wt.mono Ioo_subset_Ioi_self).mul
    (Complex.continuous_normSq.comp_continuousOn (N.cont_wm.mono Ioo_subset_Icc_self))

lemma QM_tail {s : ℝ} (hs : N.X.T < s) : N.QM s = 0 := by simp [QM, N.wm_tail hs]

lemma integrableOn_QAM : IntegrableOn (fun s => N.QA s - N.QM s) (Ioi 0) :=
  N.integrableOn_QA.sub N.integrableOn_QM

lemma continuousAt_QAM {s : ℝ} (hs : 0 < s) (hsT : s ≠ N.X.T) :
    ContinuousAt (fun s => N.QA s - N.QM s) s := by
  have hA := (N.continuousOn_QA s hs.le).continuousAt (Ici_mem_nhds hs)
  rcases lt_or_gt_of_ne hsT with h | h
  · exact hA.sub ((N.continuousOn_QM_in s ⟨hs, h⟩).continuousAt (Ioo_mem_nhds hs h))
  · have h0 : ContinuousAt (fun _ : ℝ => (0:ℝ)) s := continuousAt_const
    refine hA.sub (h0.congr ?_)
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact (N.QM_tail ht).symm

lemma hasDerivAt_primQ {c s : ℝ} (hc : 0 ≤ c) (hcs : c ≤ s) (hs : 0 < s) (hsT : s ≠ N.X.T) :
    HasDerivAt (fun x => ∫ t in c..x, (N.QA t - N.QM t)) (N.QA s - N.QM s) s := by
  have hint : IntervalIntegrable (fun t => N.QA t - N.QM t) volume c s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcs).2
      (N.integrableOn_QAM.mono_set fun t ht => lt_of_le_of_lt hc ht.1)
  have hmeas : StronglyMeasurableAtFilter (fun t => N.QA t - N.QM t) (𝓝 s) := by
    rcases lt_or_gt_of_ne hsT with h | h
    · exact ((N.continuousOn_QA.mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)).sub
        N.continuousOn_QM_in).stronglyMeasurableAtFilter isOpen_Ioo s ⟨hs, h⟩
    · refine ((N.continuousOn_QA.mono
        ((Ioi_subset_Ioi N.X.hT.le).trans Ioi_subset_Ici_self)).congr
        (fun t ht => by simp only [N.QM_tail ht, sub_zero])).stronglyMeasurableAtFilter
          isOpen_Ioi s h
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (N.continuousAt_QAM hs hsT)

/-- **The improper two-piece Picone identity at nonzero impact** (`thm:squares`, "the remaining
endpoint"): `𝒬(v̂) - 𝒬(μv̂) = ∫_0^∞ (Picone bulk) + (c - u + a/2)|ζ|²`. The pieces `(0, T]` and
`[T, ∞)` are glued at the break, where `r, r'` and `Y₀` are continuous although the shear jumps;
the vertex flux vanishes (`f ≍ s`, `Y₀ = O(s²)`) and the far flux is `eq:far`. -/
theorem picone_core :
    IntegrableOn N.bulkJ (Ioi 0) ∧
      ∫ s in Ioi (0:ℝ), (N.QA s - N.QM s) =
        (∫ s in Ioi (0:ℝ), N.bulkJ s) +
          (intercept N.a N.d - N.X.u + N.a / 2) * Complex.normSq N.ζr := by
  have hT := N.X.hT
  set Φ := (intercept N.a N.d - N.X.u + N.a / 2) * Complex.normSq N.ζr with hΦ
  -- the inner piece `[0, T]`
  set H : ℝ → ℝ := fun x => (∫ t in (0:ℝ)..x, (N.QA t - N.QM t)) - N.pflux x with hHdef
  have hQc : IntegrableOn (fun t => N.QA t - N.QM t) (uIcc 0 N.X.T) := by
    rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact N.integrableOn_QAM.mono_set Ioc_subset_Ioi_self
  have hprimc : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, (N.QA t - N.QM t)) (Icc 0 N.X.T) := by
    have := intervalIntegral.continuousOn_primitive_interval hQc
    rwa [uIcc_of_le hT.le] at this
  have hfluxc : ContinuousOn N.pflux (Icc 0 N.X.T) := by
    intro s hs
    rcases hs.1.lt_or_eq with hs0 | hs0
    · exact ((N.continuousOn_pflux s hs0).continuousAt (Ioi_mem_nhds hs0)).continuousWithinAt
    · subst hs0
      have h1 : ContinuousWithinAt N.pflux (Ioi 0) 0 := by
        rw [ContinuousWithinAt, N.pflux_zero]; exact N.tendsto_pflux_zero
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
  have hHc : ContinuousOn H (Icc 0 N.X.T) := hprimc.sub hfluxc
  have hHd : ∀ s ∈ Ioo 0 N.X.T, HasDerivAt H (N.bulkJ s) s := fun s hs => by
    have := (N.hasDerivAt_primQ le_rfl hs.1.le hs.1 hs.2.ne).sub (N.hasDerivAt_pflux hs.1 hs.2.ne)
    convert this using 1; ring
  have hpos1 : ∀ s ∈ Ioo 0 N.X.T, 0 ≤ N.bulkJ s := fun s hs => N.bulkJ_nonneg hs.1
  have hint1 : IntegrableOn N.bulkJ (Ioc 0 N.X.T) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hHc hHd hpos1
  have hval1 := integral_eq_sub_of_hasDerivAt_of_le hT.le hHc hHd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hint1)
  have hH0 : H 0 = 0 := by simp [hHdef, N.pflux_zero]
  rw [hH0, sub_zero] at hval1
  -- the outer piece `[T, ∞)`
  set H₂ : ℝ → ℝ := fun x => (∫ t in N.X.T..x, (N.QA t - N.QM t)) - N.pflux x with hH₂def
  have hprim2 : ContinuousWithinAt (fun x => ∫ t in N.X.T..x, (N.QA t - N.QM t)) (Ici N.X.T)
      N.X.T := by
    have hI : IntegrableOn (fun t => N.QA t - N.QM t) (uIcc N.X.T (N.X.T + 1)) := by
      rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
      exact N.integrableOn_QAM.mono_set fun t ht => lt_trans hT ht.1
    have h := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le (by linarith)] at h
    exact (continuousWithinAt_Icc_iff_Ici (by linarith)).1 (h N.X.T ⟨le_rfl, by linarith⟩)
  have hcont2 : ContinuousWithinAt H₂ (Ici N.X.T) N.X.T :=
    hprim2.sub ((N.continuousOn_pflux N.X.T hT).continuousAt (Ioi_mem_nhds hT)).continuousWithinAt
  have hderiv2 : ∀ s ∈ Ioi N.X.T, HasDerivAt H₂ (N.bulkJ s) s := fun s hs => by
    have := (N.hasDerivAt_primQ hT.le (le_of_lt hs) (lt_trans hT hs) (ne_of_gt hs)).sub
      (N.hasDerivAt_pflux (lt_trans hT hs) (ne_of_gt hs))
    convert this using 1; ring
  have hpos2 : ∀ s ∈ Ioi N.X.T, 0 ≤ N.bulkJ s := fun s hs => N.bulkJ_nonneg (lt_trans hT hs)
  have hlim2 : Tendsto H₂ atTop (𝓝 ((∫ s in Ioi N.X.T, (N.QA s - N.QM s)) - Φ)) :=
    (intervalIntegral_tendsto_integral_Ioi N.X.T
      (N.integrableOn_QAM.mono_set (Ioi_subset_Ioi hT.le)) tendsto_id).sub N.tendsto_pflux_atTop
  have hint2 := integrableOn_Ioi_deriv_of_nonneg hcont2 hderiv2 hpos2 hlim2
  have hval2 := integral_Ioi_of_hasDerivAt_of_nonneg hcont2 hderiv2 hpos2 hlim2
  have hH₂T : H₂ N.X.T = -N.pflux N.X.T := by simp [hH₂def]
  rw [hH₂T] at hval2
  have hintB : IntegrableOn N.bulkJ (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le]; exact hint1.union hint2
  refine ⟨hintB, ?_⟩
  have hsplitB := intervalIntegral.integral_interval_add_Ioi hintB hint2
  have hsplitQ := intervalIntegral.integral_interval_add_Ioi N.integrableOn_QAM
    (N.integrableOn_QAM.mono_set (Ioi_subset_Ioi hT.le))
  rw [← hsplitB, ← hsplitQ, hval1, hval2]
  simp only [hHdef]
  ring

/-! ## 10. The per-ray Dirichlet data and the per-ray identities -/

lemma tendsto_minusOf {A : ℝ → M2} {B : M2}
    (h : ∀ i j, Tendsto (fun s => A s i j) atTop (𝓝 (B i j))) :
    Tendsto (fun s => minus (A s)) atTop (𝓝 (minus B)) := by
  have e : (fun s => minus (A s)) = fun s => (((A s 0 0 - A s 1 1) / 2 : ℝ) : ℂ) +
      (((A s 1 0 + A s 0 1) / 2 : ℝ) : ℂ) * Complex.I := funext fun s => minus_eq _
  rw [e, minus_eq B]
  exact ((Complex.continuous_ofReal.tendsto _).comp (((h 0 0).sub (h 1 1)).div_const 2)).add
    (((Complex.continuous_ofReal.tendsto _).comp (((h 1 0).add (h 0 1)).div_const 2)).mul_const _)

/-- The far value of the constant-and-`Λ` part of `Φ`. -/
def Cinf : M2 := !![N.Cx 0, N.Cx 1; N.LamInf 0 + N.Ky 0, N.LamInf 1 + N.Ky 1]

lemma tendsto_minusC : Tendsto (fun s => minus (N.Cmat s)) atTop (𝓝 (minus N.Cinf)) := by
  refine tendsto_minusOf fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact (comp_tendsto N.tendsto_Lam 0).add_const _
  · exact (comp_tendsto N.tendsto_Lam 1).add_const _

lemma cont_Cmat_T (i j : Fin 2) : ContinuousOn (fun t => N.Cmat t i j) (Ici N.X.T) := by
  fin_cases i <;> fin_cases j
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (comp_cont N.cont_Lam_T 0).add continuousOn_const
  · exact (comp_cont N.cont_Lam_T 1).add continuousOn_const

lemma Pm_tail {s : ℝ} (hs : N.X.T < s) : N.Pm s = minus (N.Cmat s) := by
  rw [N.Pm_eq, N.X.hβ₁tail s hs, N.X.hβtail s hs.le]; simp

lemma integrableOn_wtPm : IntegrableOn (fun s => N.wt s * Complex.normSq (N.Pm s)) (Ioi 0) := by
  have hc : ContinuousOn (fun s => Complex.normSq (minus (N.Cmat s))) (Ici N.X.T) :=
    Complex.continuous_normSq.comp_continuousOn (cont_minusOf N.cont_Cmat_T)
  exact N.integrableOn_pieces ((N.cont_wt Icc_subset_Ici_self).mul
    (Complex.continuous_normSq.comp_continuousOn N.cont_Pm_in)) hc
    (N.bound_T hc ((Complex.continuous_normSq.tendsto _).comp N.tendsto_minusC))
    fun s hs => by simp only [wt, N.Pm_tail hs]

lemma integrableOn_wtPp2 : IntegrableOn (fun s => N.wt s * Complex.normSq (N.Pp s)) (Ioi 0) := by
  obtain ⟨M, -, hM⟩ := exists_bound_of_tendsto
    (Complex.continuous_normSq.comp_continuousOn N.cont_Pp_Ici)
    ((Complex.continuous_normSq.tendsto _).comp N.tendsto_Pp)
  exact integrableOn_fg2_mul N.hr N.hR0 le_rfl
    ((Complex.continuous_normSq.comp_continuousOn N.cont_Pp_Ici).mono Ioi_subset_Ici_self)
    fun s hs => hM s (le_of_lt hs)

lemma Wt_wt {s : ℝ} (hs : 0 < s) : N.Wt s * N.wt s = 1 := by
  have hf := N.f_pos hs
  have hg := Green.g_pos N.hr hs.le
  unfold Wt wt; field_simp

lemma Wt_normSq_wt {s : ℝ} (hs : 0 < s) (z : ℂ) :
    N.Wt s * Complex.normSq (-((N.wt s : ℂ) * z)) = N.wt s * Complex.normSq z := by
  rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_assoc, ← mul_assoc,
    N.Wt_wt hs, one_mul]

/-- **The Dirichlet data of a nonzero-impact ray**: `v = -(𝒜)⁻¹A₀` and `z = -(𝒜)⁻¹B₀` through
their Green fluxes, `(g²/f)(v/g)' = -Φ⁺`, `(g²/f)(z/g)' = -Φ⁻`, on the Schwarzschild comparison
ray of impact `d`. -/
def dir : CoframeTransport.RayDirichlet where
  F := fun s => f N.a (N.R s)
  G := fun s => g N.a N.d (N.R s)
  W := N.Wt
  Lc := N.L
  vg := N.vg
  wv := N.wv
  wz := fun s => -((N.wt s : ℂ) * N.Pm s)
  wm := N.wm
  j := N.X.j
  η := N.X.ϖ
  vhat := N.vhat
  α := N.X.α
  hF := fun _ hs => N.f_pos hs
  hG := fun _ hs => Green.g_pos N.hr hs.le
  hW := fun _ _ => rfl
  hLdef := (integral_fg2 N.hr N.hR0).2.symm
  hLpos := N.L_pos
  hv := fun _ hs => N.hasDerivAt_vg hs
  hv0 := by
    have hc : ContinuousOn (fun t => (N.wt t : ℂ) * N.Pp t) (Icc 0 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (N.cont_wt Icc_subset_Ici_self)).mul
        (N.cont_Pp zero_le_one)
    have h1 : ContinuousOn N.vg (Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
        (ContinuousOn.integrableOn_compact isCompact_uIcc (by rw [uIcc_of_le zero_le_one]; exact hc))
      rw [uIcc_of_le zero_le_one] at this
      exact this.neg
    exact (continuousWithinAt_Icc_iff_Ici zero_lt_one).1 (h1 0 ⟨le_rfl, zero_le_one⟩)
  hvz := N.vg_zero
  hvinf := N.tendsto_vg
  hη := fun _ hs => N.X.ϖ_pos (le_of_lt hs)
  hα := fun _ hs => N.X.α_ne (le_of_lt hs)
  int_wv := N.integrableOn_wtPp.neg
  int_Wv := N.integrableOn_wtPp2.congr_fun (fun s hs => (N.Wt_normSq_wt hs _).symm)
    measurableSet_Ioi
  int_Wφv := by
    have h0 : IntegrableOn (fun s => ((1 / N.L : ℝ) : ℂ) * -((N.wt s : ℂ) * N.Pp s)) (Ioi 0) :=
      N.integrableOn_wtPp.neg.const_mul _
    refine h0.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have h := N.Wt_wt hs
    unfold wt at h
    have hs' : N.Wt s * (f N.a (N.R s) / (g N.a N.d (N.R s) ^ 2 * N.L)) = 1 / N.L := by
      have e : N.Wt s * (f N.a (N.R s) / (g N.a N.d (N.R s) ^ 2 * N.L)) =
          N.Wt s * (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2) / N.L := by ring
      rw [e, h]
    show ((1 / N.L : ℝ) : ℂ) * -((N.wt s : ℂ) * N.Pp s) =
      ((N.Wt s * (f N.a (N.R s) / (g N.a N.d (N.R s) ^ 2 * N.L)) : ℝ) : ℂ) * N.wv s
    rw [hs']; rfl
  int_Wφ := by
    have h0 : IntegrableOn (fun s => f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 / N.L ^ 2) (Ioi 0) :=
      (integral_fg2 N.hr N.hR0).1.div_const _
    refine h0.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have h := N.Wt_wt hs
    unfold wt at h
    show f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 / N.L ^ 2 =
      N.Wt s * (f N.a (N.R s) / (g N.a N.d (N.R s) ^ 2 * N.L)) ^ 2
    have e : N.Wt s * (f N.a (N.R s) / (g N.a N.d (N.R s) ^ 2 * N.L)) ^ 2 =
        N.Wt s * (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2) *
          (f N.a (N.R s) / g N.a N.d (N.R s) ^ 2 / N.L ^ 2) := by ring
    rw [e, h, one_mul]
  int_Wz := N.integrableOn_wtPm.congr_fun (fun s hs => (N.Wt_normSq_wt hs _).symm)
    measurableSet_Ioi
  int_Wm := N.integrableOn_QM
  int_Wmz := N.integrableOn_QMZ.congr_fun (fun s hs => by
    show -((starRingEnd ℂ) (N.wm s) * N.Pm s).re =
      N.Wt s * ((starRingEnd ℂ) (N.wm s) * -((N.wt s : ℂ) * N.Pm s)).re
    rw [show (starRingEnd ℂ) (N.wm s) * -((N.wt s : ℂ) * N.Pm s) =
      -((N.wt s : ℂ) * ((starRingEnd ℂ) (N.wm s) * N.Pm s)) by ring, Complex.neg_re,
      Complex.re_ofReal_mul, mul_neg, ← mul_assoc, N.Wt_wt hs, one_mul]) measurableSet_Ioi
  int_J := N.integrableOn_PJ
  int_jx := N.integrableOn_jx
  int_frj := N.integrableOn_frjI.congr_fun (fun s hs => by
    show f N.a (N.R s) * N.X.j s * N.X.ρ s =
      f N.a (N.R s) * N.X.j s * (Real.sqrt (N.X.ϖ s) * ‖N.X.α s‖) ^ 2
    rw [mul_pow, Real.sq_sqrt (N.X.ϖ_pos (le_of_lt hs)).le, ← Complex.normSq_eq_norm_sq,
      ← N.X.ρ_eq_ϖ (le_of_lt hs)]) measurableSet_Ioi

lemma dir_Lc : N.dir.Lc = N.L := rfl

lemma dir_Qvhat : N.dir.Qvhat N.ζr = ∫ s in Ioi (0:ℝ), N.QA s := by
  unfold CoframeTransport.RayDirichlet.Qvhat CoframeTransport.RayDirichlet.φ
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hL := N.L_pos
  have e : N.wv s + N.ζr * (((f N.a (N.R s)) / (g N.a N.d (N.R s) ^ 2 * N.L) : ℝ) : ℂ) =
      -((N.wt s : ℂ) * N.Pc s) := by
    simp only [wv, Pc, wt]; push_cast; field_simp; ring
  show N.Wt s * Complex.normSq (N.wv s + N.ζr *
    (((f N.a (N.R s)) / (g N.a N.d (N.R s) ^ 2 * N.L) : ℝ) : ℂ)) = N.QA s
  rw [e, N.Wt_normSq_wt hs]; rfl

lemma dir_Qv : N.dir.Qv = N.Qv :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hs => N.Wt_normSq_wt hs _

lemma dir_Qz : N.dir.Qz = N.Qz :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hs => N.Wt_normSq_wt hs _

lemma dir_ReQmuz : N.dir.ReQmuz = ∫ s in Ioi (0:ℝ), N.QMZ s :=
  setIntegral_congr_fun measurableSet_Ioi fun s hs => by
    show N.Wt s * ((starRingEnd ℂ) (N.wm s) * -((N.wt s : ℂ) * N.Pm s)).re = N.QMZ s
    rw [show (starRingEnd ℂ) (N.wm s) * -((N.wt s : ℂ) * N.Pm s) =
      -((N.wt s : ℂ) * ((starRingEnd ℂ) (N.wm s) * N.Pm s)) by ring, Complex.neg_re,
      Complex.re_ofReal_mul, mul_neg, ← mul_assoc, N.Wt_wt hs, one_mul]
    rfl

lemma dir_frj : N.dir.frj = ∫ s in Ioi (0:ℝ), N.frjI s :=
  setIntegral_congr_fun measurableSet_Ioi fun s hs => by
    show f N.a (N.R s) * N.X.j s * (Real.sqrt (N.X.ϖ s) * ‖N.X.α s‖) ^ 2 =
      f N.a (N.R s) * N.X.j s * N.X.ρ s
    rw [mul_pow, Real.sq_sqrt (N.X.ϖ_pos (le_of_lt hs)).le, ← Complex.normSq_eq_norm_sq,
      ← N.X.ρ_eq_ϖ (le_of_lt hs)]

/-- **`prop:green` on a nonzero-impact ray, Dirichlet form.** -/
theorem green_ray : N.Ppoly = N.dir.Qz - N.dir.Qv - N.M.det / N.dir.Lc +
    (intercept N.a N.d - N.a - (N.H 0 0 + N.H 1 1) + N.L * N.H.det) := by
  rw [N.dir_Qz, N.dir_Qv, N.dir_Lc]; exact N.green_identity

/-- **`prop:first` on a nonzero-impact ray, Dirichlet form.** -/
theorem first_ray : N.Ppoly + N.dir.frj =
    N.X.u - N.a / 2 - N.X.ρ 0 / (2 * N.a) - N.Xi - N.lin := by
  rw [N.dir_frj]; exact N.first_variation

/-- **`eq:crossG` on a nonzero-impact ray, Dirichlet form.** -/
theorem cross_ray : N.dir.ReQmuz - N.dir.jcross - N.dir.Qvhat N.ζr =
    -((starRingEnd ℂ) N.ζr * (plus N.H + ((N.X.u - intercept N.a N.d : ℝ) : ℂ))).re := by
  rw [N.dir_ReQmuz, N.dir_Qvhat]; exact N.cross_identity

/-- The non-matter Picone bulk of the ray. -/
def PicBulk : ℝ := ∫ s in Ioi (0:ℝ), N.bulkNM s

lemma PicBulk_nonneg : 0 ≤ N.PicBulk :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs => N.bulkNM_nonneg hs

/-- **The improper Picone identity on a nonzero-impact ray, Dirichlet form**, with far flux
`(c - u + a/2)|ζ|²`. -/
theorem picone_ray : N.dir.Qvhat N.ζr - N.dir.Qmuvhat =
    N.PicBulk + N.dir.PicJ + (intercept N.a N.d - N.X.u + N.a / 2) * Complex.normSq N.ζr := by
  obtain ⟨hint, hP⟩ := N.picone_core
  have hJ := N.integrableOn_PJ
  have hNM : IntegrableOn N.bulkNM (Ioi 0) :=
    (hint.sub hJ).congr_fun (fun s _ => by
      show N.bulkJ s - N.PJ s = N.bulkNM s
      rw [N.bulkJ_eq s]; ring) measurableSet_Ioi
  have hsplit : ∫ s in Ioi (0:ℝ), N.bulkJ s = N.PicBulk + ∫ s in Ioi (0:ℝ), N.PJ s := by
    rw [PicBulk, ← integral_add hNM hJ]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ => N.bulkJ_eq s
  have e := integral_sub N.integrableOn_QA N.integrableOn_QM
  rw [e, hsplit] at hP
  rw [N.dir_Qvhat]
  have e1 : N.dir.Qmuvhat = ∫ s in Ioi (0:ℝ), N.QM s := rfl
  have e2 : N.dir.PicJ = ∫ s in Ioi (0:ℝ), N.PJ s := rfl
  rw [e1, e2]
  linarith

/-! ## 11. A witness at impact `d = 1` -/

/-- **A non-trivial nonzero-impact ray.** On the comparison ray of mass parameter `a = 1` and
impact `|b| = 1` (subcritical: `d_c(1) = 3√3/2`), with a genuinely sheared one-break coframe
(`β ≢ 0`), all four per-ray identities hold: `prop:green`, `prop:first`, `eq:crossG` and the
improper Picone identity. -/
theorem exists_nonzero_impact_ray_solved : ∃ N : NonzeroImpactRay, N.a = 1 ∧ N.d = 1 ∧
    N.X.β 0 ≠ 0 ∧
    N.Ppoly = N.dir.Qz - N.dir.Qv - N.M.det / N.dir.Lc +
      (intercept N.a N.d - N.a - (N.H 0 0 + N.H 1 1) + N.L * N.H.det) ∧
    N.Ppoly + N.dir.frj = N.X.u - N.a / 2 - N.X.ρ 0 / (2 * N.a) - N.Xi - N.lin ∧
    N.dir.ReQmuz - N.dir.jcross - N.dir.Qvhat N.ζr =
      -((starRingEnd ℂ) N.ζr * (plus N.H + ((N.X.u - intercept N.a N.d : ℝ) : ℂ))).re ∧
    N.dir.Qvhat N.ζr - N.dir.Qmuvhat =
      N.PicBulk + N.dir.PicJ + (intercept N.a N.d - N.X.u + N.a / 2) * Complex.normSq N.ζr := by
  obtain ⟨R, hr, hR0⟩ := exists_ray_one_one
  let N : NonzeroImpactRay :=
    { X := GeneralCoframeReduction.wRay
      a := 1
      d := 1
      R := R
      hr := hr
      hR0 := hR0
      hα₂c := continuousOn_const
      hβ₂c := continuousOn_const
      H := !![3 / 5, -4 / 5; 4 / 5, 3 / 5] }
  refine ⟨N, rfl, rfl, ?_, N.green_ray, N.first_ray, N.cross_ray, N.picone_ray⟩
  show GeneralCoframeReduction.wRay.β 0 ≠ 0
  rw [GeneralCoframeReduction.wRay_β]
  norm_num

end

end NullPenrose.NonzeroImpactRay
