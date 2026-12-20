module

public import NullPenrose.PerRayDerivations

/-!
# General sheared one-break coframes

* **The kernel identity of `eq:moment` for every impact.** Along any comparison ray
  `(gl)'' = λ g l + k_a` (`hasDerivAt_glp`), and for every sky vector `b` with `|b| = d`,
  `(gl)'' Id + g l Λ_b = 𝒦` (`kernel_matrix_identity`), with `Λ_b` symmetric trace free
  (`symTF_Lamb`) and, in the adapted basis `b = d e¹`, `Λ_b = diag(-λ, λ)`, `𝒦 = diag(k_a, K_a)`.
* **A general sheared one-break ray (`ShearRay`).** At zero impact the coframe is described by its
  complex components `α = E⁺`, `β = E⁻` (`det E = |α|² - |β|²`). On the inner branch `[0, T]`
  the coframe is an arbitrary `C²` field with `E'E⁻¹` symmetric (`Im(ᾱα' - β̄β') = 0`) and
  `E''E⁻¹` symmetric of trace `-2j` (`ᾱα'' - β̄β'' = -j det E`, `eq:twist`); beyond the break it is
  the appended round tail `E = (s + u) Id`. The shear `β` jumps in derivative at the break,
  `[E'](T) = S E(T)` with `S⁻ = -β'(T⁻)/(T + u)`, while `α` is `C¹`.
* **Every per-ray identity is derived** for such a ray: `eq:moment` with the break atom
  (`moment_alpha`, `moment_beta`), `prop:first` (`first_ray`), `prop:green` (`green_ray`), the
  mean flux `lim (g²/f)(v̂/g)' = u - c` and `eq:crossG` (`cross_ray`), and the improper two-piece
  Picone identity with its far flux `(c - u + a/2)|ζ|²` (`picone_ray`), using the focusing
  identity `r'' = -(σ² + j) r` with `σ = |μ'|/ϖ` (`focus_identity`).
* **`SquaresHyp` for sheared cones (`ShearCone.squaresHyp`).** Only the physical equations and the
  two fitting equations `⟨c⟩ = ⟨u⟩`, `M⁺ = ζ` are assumed; no field of `FittedCone` is postulated.
* **A strict sheared vacuum witness (`exists_shearCone_strict`).** `E = diag((3s+1)/2, (s+3)/2)`
  on `[0, 1]` and `E = (s + 1) Id` beyond: `j = e = 0`, `J_m = 0`, the shear jumps at the break
  (`S ≠ 0`), the sheared moment `𝒯⁻ = -1/8` is nonzero so `z ≠ 0` with `𝒬(z) = 3/32 > 0`, and
  `2𝓔_* = 1 > √3/2 = a∘`.
* **Not covered here:** nonzero impact beyond the kernel identity (`lem:transport` and the angular
  terms of `prop:first`, `prop:green`, `eq:crossG`), `lem:balance`, and the derivation of
  `eq:parallel`/`eq:twist` from the null constraints.
-/

@[expose] public section

namespace NullPenrose.GeneralCoframeReduction

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild

/-! ## 1. The kernel identity of `eq:moment` for every impact -/

section Kernel

open NullPenrose.Matrix2x2

/-- The outer product `b ⊗ b`, the endomorphism `ξ ↦ b(ξ) b♯`. -/
def bb (b : Fin 2 → ℝ) : M2 := !![b 0 * b 0, b 0 * b 1; b 1 * b 0, b 1 * b 1]

/-- `Λ_b = (3a/(2R⁵))(d² Id - 2 b ⊗ b)` (`eq:kernelmatrix`). -/
def Lamb (a R : ℝ) (b : Fin 2 → ℝ) : M2 :=
  (3 * a / (2 * R ^ 5)) • ((b 0 ^ 2 + b 1 ^ 2) • (1 : M2) - (2 : ℝ) • bb b)

/-- `k_a' = -3aD/R⁴` along the ray. -/
def kpr (a d R : ℝ) : ℝ := -3 * a * D a d R / R ^ 4

/-- `𝒦 = K_a Id + k_a' l b ⊗ b` with `K_a = k_a - d² k_a' l` (`eq:kernelmatrix`). -/
def Kmat (a d R l : ℝ) (b : Fin 2 → ℝ) : M2 :=
  (k a R - d ^ 2 * kpr a d R * l) • (1 : M2) + (kpr a d R * l) • bb b

/-- The real `2 × 2` matrix with complex-linear part `p` and antilinear part `m`. -/
def ofPM (p m : ℂ) : M2 := !![p.re + m.re, m.im - p.im; p.im + m.im, p.re - m.re]

theorem plus_ofPM (p m : ℂ) : plus (ofPM p m) = p := by
  apply Complex.ext <;> simp [plus, ofPM]
  ring

theorem minus_ofPM (p m : ℂ) : minus (ofPM p m) = m := by
  apply Complex.ext <;> simp [minus, ofPM]
  ring

/-- `Λ_b` is symmetric and trace free. -/
theorem symTF_Lamb (a R : ℝ) (b : Fin 2 → ℝ) : SymTF (Lamb a R b) := by
  constructor
  · simp [Lamb, bb, mul_comm]
  · simp [Lamb, bb]; ring

/-- **The kernel identity of `eq:moment`.** With `d² = |b|²` and `g = R D`,
`(λ g l + k_a) Id + g l Λ_b = 𝒦`; together with `(gl)'' = λ g l + k_a` (`hasDerivAt_glp`) this is
`(gl)'' Id + gl Λ_b = 𝒦`. -/
theorem kernel_matrix_identity (a d R l : ℝ) (b : Fin 2 → ℝ) (hd : d ^ 2 = b 0 ^ 2 + b 1 ^ 2)
    (hR : R ≠ 0) :
    (lam a d R * (g a d R * l) + k a R) • (1 : M2) + (g a d R * l) • Lamb a R b =
      Kmat a d R l b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Lamb, Kmat, bb, kpr, lam, g, k, hd] <;> field_simp <;> ring

/-- In the adapted basis `b = d e¹`, `Λ_b = diag(-λ, λ)`. -/
theorem Lamb_adapted (a d R : ℝ) :
    Lamb a R ![d, 0] = !![-lam a d R, 0; 0, lam a d R] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Lamb, bb, lam]
  all_goals ring

/-- In the adapted basis `b = d e¹`, `𝒦 = diag(k_a, K_a)`. -/
theorem Kmat_adapted (a d R l : ℝ) :
    Kmat a d R l ![d, 0] = !![k a R, 0; 0, k a R - d ^ 2 * kpr a d R * l] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Kmat, bb]
  ring

/-- **`(gl)'' = λ g l + k_a` along any comparison ray** (`eq:moment`, first step): with
`l' = f/g²`, the derivative `(gl)' = g' l + f/g` has derivative `λ g l + k_a`. -/
theorem hasDerivAt_glp {a d : ℝ} {R l : ℝ → ℝ} (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s)
    (hl : HasDerivAt l (f a (R s) / g a d (R s) ^ 2) s) :
    HasDerivAt (fun t => (1 - k a (R t) * d ^ 2 / 2) * l t + f a (R t) / g a d (R t))
      (lam a d (R s) * (g a d (R s) * l s) + k a (R s)) s := by
  have hg := hr.hasDerivAt_g hs
  have hg' := hr.hasDerivAt_g' hs
  have hf := hr.hasDerivAt_f hs
  have hpos : 0 < g a d (R s) := mul_pos (hr.R_pos hs) (hr.D_pos' hs)
  have h := (hg'.mul hl).add (hf.div hg hpos.ne')
  convert h using 1
  field_simp
  ring

/-- `(gl)' = g' l + f/g`: the first derivative of `g l`. -/
theorem hasDerivAt_gl {a d : ℝ} {R l : ℝ → ℝ} (hr : IsRay a d R) {s : ℝ} (hs : 0 ≤ s)
    (hl : HasDerivAt l (f a (R s) / g a d (R s) ^ 2) s) :
    HasDerivAt (fun t => g a d (R t) * l t)
      ((1 - k a (R s) * d ^ 2 / 2) * l s + f a (R s) / g a d (R s)) s := by
  have hpos : 0 < g a d (R s) := mul_pos (hr.R_pos hs) (hr.D_pos' hs)
  have h := (hr.hasDerivAt_g hs).mul hl
  convert h using 1
  field_simp

end Kernel

/-! ## 2. Complex components at zero impact -/

section Components

/-- `f/g² = s/(s+a)³` at zero impact. -/
def κ (a s : ℝ) : ℝ := s / (s + a) ^ 3

/-- `k_a = a/(s+a)³` at zero impact. -/
def kz (a s : ℝ) : ℝ := a / (s + a) ^ 3

/-- `f/g = s/(s+a)²` at zero impact. -/
def fg (a s : ℝ) : ℝ := s / (s + a) ^ 2

/-- `H₀/g = l/L = s²/(s+a)²` at zero impact (`eq:ramp`). -/
def ramp (a s : ℝ) : ℝ := s ^ 2 / (s + a) ^ 2

/-- The running moment `I_x(s) = ∫_0^s k_a x` of a complex component `x`. -/
def Imom (a : ℝ) (x : ℝ → ℂ) (s : ℝ) : ℂ := ∫ t in (0:ℝ)..s, (kz a t : ℂ) * x t

/-- The moment `𝒯_x = ∫_0^∞ k_a x` (`eq:M` at zero impact, componentwise). -/
def Tmom (a : ℝ) (x : ℝ → ℂ) : ℂ := ∫ t in Ioi (0:ℝ), (kz a t : ℂ) * x t

/-- `q_x = I_x - (f/g) x`, minus the Dirichlet quotient of the naive primitive. -/
def qf (a : ℝ) (x : ℝ → ℂ) (s : ℝ) : ℂ := Imom a x s - (fg a s : ℂ) * x s

/-- The flux `Ψ_x = g x' - g' x = (s + a) x' - x`. -/
def Ψf (a : ℝ) (x x₁ : ℝ → ℂ) (s : ℝ) : ℂ := ((s + a : ℝ) : ℂ) * x₁ s - x s

variable {a : ℝ}

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun t => (f t).re) f'.re s :=
  (Complex.reCLM.hasFDerivAt (x := f s)).comp_hasDerivAt s h

lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun t => (starRingEnd ℂ) (f t)) ((starRingEnd ℂ) f') s :=
  h.star

lemma hasDerivAt_fg (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fg a) ((a - s) / (s + a) ^ 3) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h2 : HasDerivAt (fun t => (t + a) ^ 2) (2 * (s + a)) s := by
    have := ((hasDerivAt_id' s).add_const a).fun_pow 2
    convert this using 1; ring
  have := (hasDerivAt_id' s).div h2 (pow_ne_zero 2 hsa)
  unfold fg
  convert this using 1
  field_simp
  ring

lemma hasDerivAt_ramp (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (ramp a) (2 * a * κ a s) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have h3 : HasDerivAt (fun t => (t + a) ^ 2) (2 * (s + a)) s := by
    have := ((hasDerivAt_id' s).add_const a).fun_pow 2
    convert this using 1; ring
  have := h1.div h3 (pow_ne_zero 2 hsa)
  unfold ramp κ
  convert this using 1
  field_simp
  ring

lemma continuousOn_kz (ha : 0 < a) : ContinuousOn (kz a) (Ici 0) := fun s hs => by
  have : (0:ℝ) < s + a := by have : (0:ℝ) ≤ s := hs; linarith
  show ContinuousWithinAt (fun t => a / (t + a) ^ 3) (Ici 0) s
  exact (continuousAt_const.div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 3) s)
    (pow_pos this 3).ne').continuousWithinAt

lemma continuousOn_κ (ha : 0 < a) : ContinuousOn (κ a) (Ici 0) := fun s hs => by
  have : (0:ℝ) < s + a := by have : (0:ℝ) ≤ s := hs; linarith
  show ContinuousWithinAt (fun t => t / (t + a) ^ 3) (Ici 0) s
  exact (continuousAt_id.div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 3) s)
    (pow_pos this 3).ne').continuousWithinAt

lemma continuousOn_fg (ha : 0 < a) : ContinuousOn (fg a) (Ici 0) := fun _ hs =>
  (hasDerivAt_fg ha hs).continuousAt.continuousWithinAt

lemma continuousOn_ramp (ha : 0 < a) : ContinuousOn (ramp a) (Ici 0) := fun _ hs =>
  (hasDerivAt_ramp ha hs).continuousAt.continuousWithinAt

lemma κ_nonneg (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ κ a s := by
  have : 0 < s + a := by linarith
  unfold κ; positivity

lemma κ_le (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) : κ a s ≤ 1 / (s + a) ^ 2 :=
  PerRayDerivations.s_div_cube_le ha hs

lemma kz_le (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) : kz a s ≤ 1 / (s + a) ^ 2 := by
  have hsa : 0 < s + a := by linarith
  unfold kz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hsa 2]

/-- The weight `g²/f = (s+a)³/s` of the Dirichlet form `𝒬` at zero impact. -/
def Wg (a s : ℝ) : ℝ := (s + a) ^ 2 / (s / (s + a))

lemma Wg_mul_κ (ha : 0 < a) {s : ℝ} (hs : 0 < s) : Wg a s * κ a s = 1 := by
  have : s + a ≠ 0 := by linarith
  unfold Wg κ; field_simp

lemma Wg_eq (ha : 0 < a) {s : ℝ} (hs : 0 < s) : Wg a s = (s + a) ^ 3 / s := by
  have : s + a ≠ 0 := by linarith
  unfold Wg; field_simp

lemma continuousOn_Wg (ha : 0 < a) : ContinuousOn (Wg a) (Ioi 0) := fun s hs => by
  have hs0 : (0:ℝ) < s := hs
  have : (0:ℝ) < s + a := by linarith
  exact ((by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 2) s).div
    (continuousAt_id.div (continuousAt_id.add continuousAt_const) this.ne')
    (div_pos hs0 this).ne').continuousWithinAt

lemma κ_le_s (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) : κ a s ≤ s / a ^ 3 :=
  div_le_div_of_nonneg_left hs (by positivity) (pow_le_pow_left₀ ha.le (by linarith) 3)

/-- A function on `(0, ∞)` with norm at most `B/(s+a)²` is integrable there. -/
lemma integrableOn_of_norm_le {E : Type*} [NormedAddCommGroup E] (ha : 0 < a) {φ : ℝ → E}
    {B : ℝ} (hm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)))
    (hb : ∀ s ∈ Ioi (0:ℝ), ‖φ s‖ ≤ B * (1 / (s + a) ^ 2)) : IntegrableOn φ (Ioi 0) :=
  ((PerRayDerivations.integrableOn_inv_sq ha).const_mul B).mono' hm
    (ae_restrict_of_forall_mem measurableSet_Ioi hb)

/-- `∫_0^∞ κ = L(a, 0) = 1/(2a)`. -/
lemma integral_κ (ha : 0 < a) : IntegrableOn (κ a) (Ioi 0) ∧ ∫ s in Ioi (0:ℝ), κ a s = 1 / (2 * a) :=
  PerRayDerivations.integral_kernel_zero ha

/-- `∫_0^∞ k_a (s + u) = 1` and integrability. -/
lemma integral_kz_lin (ha : 0 < a) :
    IntegrableOn (fun s => kz a s * (s + a)) (Ioi 0) ∧ ∫ s in Ioi (0:ℝ), kz a s * (s + a) = 1 := by
  have h0 := FiniteInequality.integral_Ioi_shift_inv_pow 0 (T := 0) (u := a) (by linarith)
  have hpt : ∀ s ∈ Ioi (0:ℝ), kz a s * (s + a) = a * (1 / (s + a) ^ (0 + 2)) := fun s hs => by
    have : s + a ≠ 0 := by have : (0:ℝ) < s := hs; linarith
    unfold kz; field_simp
  have h1 : IntegrableOn (fun s => a * (1 / (s + a) ^ (0 + 2))) (Ioi 0) := h0.1.const_mul a
  refine ⟨h1.congr_fun (fun s hs => (hpt s hs).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_const_mul, h0.2]
  push_cast
  field_simp
  ring

/-! ### The moment primitive of a component -/

variable {x x₁ : ℝ → ℂ}

lemma continuousOn_kx (ha : 0 < a) (hx : ContinuousOn x (Ici 0)) :
    ContinuousOn (fun t => (kz a t : ℂ) * x t) (Ici 0) :=
  ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_kz ha))).mul hx

lemma intervalIntegrable_kx (ha : 0 < a) (hx : ContinuousOn x (Ici 0)) {S : ℝ} (hS : 0 ≤ S) :
    IntervalIntegrable (fun t => (kz a t : ℂ) * x t) volume 0 S :=
  ((continuousOn_kx ha hx).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hS

lemma hasDerivAt_Imom (ha : 0 < a) (hx : ContinuousOn x (Ici 0)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Imom a x) ((kz a s : ℂ) * x s) s :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_kx ha hx hs.le)
    (((continuousOn_kx ha hx).mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (((continuousOn_kx ha hx) s hs.le).continuousAt (Ici_mem_nhds hs))

lemma continuousOn_Imom (ha : 0 < a) (hx : ContinuousOn x (Ici 0)) {S : ℝ} (hS : 0 ≤ S) :
    ContinuousOn (Imom a x) (Icc 0 S) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (f := fun t => (kz a t : ℂ) * x t) (a := 0) (b := S) (by
      rw [uIcc_of_le hS]
      exact ((continuousOn_kx ha hx).mono Icc_subset_Ici_self).integrableOn_Icc)
  rwa [uIcc_of_le hS] at h

lemma Imom_zero : Imom a x 0 = 0 := by simp [Imom]

lemma qf_zero : qf a x 0 = 0 := by simp [qf, Imom_zero, fg]

lemma continuousOn_qf (ha : 0 < a) (hx : ContinuousOn x (Ici 0)) {S : ℝ} (hS : 0 ≤ S) :
    ContinuousOn (qf a x) (Icc 0 S) :=
  (continuousOn_Imom ha hx hS).sub
    (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_fg ha)).mono
      Icc_subset_Ici_self).mul (hx.mono Icc_subset_Ici_self))

/-- `q_x' = -(f/g²) Ψ_x`: the terms in `x` from `k_a x` and `(f/g)' x` combine. -/
lemma hasDerivAt_qf (ha : 0 < a) (hx : ContinuousOn x (Ici 0)) {s : ℝ} (hs : 0 < s)
    (hd : HasDerivAt x (x₁ s) s) :
    HasDerivAt (qf a x) (-((κ a s : ℂ) * Ψf a x x₁ s)) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h := (hasDerivAt_Imom ha hx hs).sub ((hasDerivAt_fg ha hs.le).ofReal_comp.mul hd)
  unfold qf
  convert h using 1
  have hsa' : (s : ℂ) + (a : ℂ) ≠ 0 := by exact_mod_cast hsa
  unfold κ kz Ψf fg
  push_cast
  field_simp
  ring

end Components

/-! ## 3. A general sheared one-break ray at zero impact -/

/-- Integrability on `(0, ∞)` of a function continuous on `[0, T]` and zero beyond `T`. -/
lemma integrableOn_Ioi_of_Icc {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hc : ContinuousOn φ (Icc 0 T)) (hz : ∀ s, T < s → φ s = 0) :
    IntegrableOn φ (Ioi 0) := by
  have h1 : IntegrableOn φ (Ioc 0 T) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn φ (Ioi T) :=
    integrableOn_zero.congr_fun (fun s hs => (hz s hs).symm) measurableSet_Ioi
  rw [← Ioc_union_Ioi_eq_Ioi hT]
  exact h1.union h2

lemma intervalIntegrable_of_integrableOn {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E}
    (h : IntegrableOn φ (Ioi 0)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable φ volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
  exact h.mono_set fun t ht => show t ∈ Ioi (0:ℝ) from lt_of_le_of_lt hx ht.1

lemma hasDerivAt_tail_lin (u s : ℝ) : HasDerivAt (fun t : ℝ => ((t + u : ℝ) : ℂ)) 1 s := by
  simpa using ((hasDerivAt_id s).add_const u).ofReal_comp

lemma re_conj_mul_self (z : ℂ) : ((starRingEnd ℂ) z * z).re = Complex.normSq z := by
  simp [Complex.normSq_apply]

/-- One generator of a zero-impact one-break datum with a **general sheared** inner coframe and
the appended round tail. The coframe is described by its complex components `α = E⁺`, `β = E⁻`
(so `det E = |α|² - |β|² > 0`). On `[0, T]` it is `C²` with `E'E⁻¹` symmetric
(`Im(ᾱα' - β̄β') = 0`) and `E''E⁻¹` symmetric of trace `-2j` (`ᾱα'' - β̄β'' = -j det E`,
`eq:twist`, `eq:focus`); beyond the break it is the appended tail `E = (s + u) Id`, `j = 0`
(`eq:tail`). The shear component `β` is only continuous at the break: `β'(T⁻)` is arbitrary,
which is the atom `[E'](T) = S E(T)`, `S⁻ = -β'(T⁻)/(T + u)`, of `lem:transport`. -/
structure ShearRay where
  T : ℝ
  hT : 0 < T
  u : ℝ
  hTu : 0 < T + u
  α : ℝ → ℂ
  α₁ : ℝ → ℂ
  α₂ : ℝ → ℂ
  β : ℝ → ℂ
  β₁ : ℝ → ℂ
  β₂ : ℝ → ℂ
  j : ℝ → ℝ
  hα : ∀ s, 0 ≤ s → HasDerivAt α (α₁ s) s
  hα₁c : ContinuousOn α₁ (Ici 0)
  hα₂ : ∀ s ∈ Ioo 0 T, HasDerivAt α₁ (α₂ s) s
  hβ : ∀ s ∈ Ico 0 T, HasDerivAt β (β₁ s) s
  hβc : ContinuousOn β (Icc 0 T)
  hβ₁c : ContinuousOn β₁ (Icc 0 T)
  hβ₂ : ∀ s ∈ Ioo 0 T, HasDerivAt β₁ (β₂ s) s
  /-- the appended tail `E = (s + u) Id` (`eq:tail`) -/
  hαtail : ∀ s, T ≤ s → α s = ((s + u : ℝ) : ℂ)
  hβtail : ∀ s, T ≤ s → β s = 0
  hβ₁tail : ∀ s, T < s → β₁ s = 0
  /-- `det E > 0` -/
  hdet : ∀ s, 0 ≤ s → Complex.normSq (β s) < Complex.normSq (α s)
  /-- `E'E⁻¹` is symmetric (`eq:parallel`) -/
  hcof : ∀ s ∈ Ioo 0 T, ((starRingEnd ℂ) (α s) * α₁ s - (starRingEnd ℂ) (β s) * β₁ s).im = 0
  /-- `E''E⁻¹` is symmetric of trace `-2j` (`eq:twist`) -/
  htwist : ∀ s ∈ Ioo 0 T, (starRingEnd ℂ) (α s) * α₂ s - (starRingEnd ℂ) (β s) * β₂ s =
    ((-(j s * (Complex.normSq (α s) - Complex.normSq (β s))) : ℝ) : ℂ)
  hjc : ContinuousOn j (Icc 0 T)
  /-- null energy `j ≥ 0` (`eq:cone`) -/
  hj0 : ∀ s, 0 ≤ j s
  hjtail : ∀ s, T < s → j s = 0

namespace ShearRay

variable (X : ShearRay) {a : ℝ}

lemma continuousOn_α : ContinuousOn X.α (Ici 0) := fun s hs =>
  (X.hα s hs).continuousAt.continuousWithinAt

/-- `α' = 1` on the tail, including at the break: `α` is `C¹` across it. -/
lemma α₁_tail {s : ℝ} (hs : X.T ≤ s) : X.α₁ s = 1 := by
  have hs0 : 0 ≤ s := le_trans X.hT.le hs
  have h1 : HasDerivWithinAt X.α 1 (Ici s) s :=
    (hasDerivAt_tail_lin X.u s).hasDerivWithinAt.congr
      (fun t ht => X.hαtail t (le_trans hs ht)) (X.hαtail s hs)
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _ (X.hα s hs0).hasDerivWithinAt h1

lemma hasDerivAt_α₁_tail {s : ℝ} (hs : X.T < s) : HasDerivAt X.α₁ 0 s := by
  refine (hasDerivAt_const s (1:ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact X.α₁_tail ht.le

lemma continuousOn_β : ContinuousOn X.β (Ici 0) := by
  have h2 : ContinuousOn X.β (Ici X.T) :=
    continuousOn_const.congr fun s hs => X.hβtail s hs
  have := X.hβc.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  rwa [Icc_union_Ici_eq_Ici X.hT.le] at this

lemma hasDerivAt_β_tail {s : ℝ} (hs : X.T < s) : HasDerivAt X.β (X.β₁ s) s := by
  rw [X.hβ₁tail s hs]
  refine (hasDerivAt_const s (0:ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact X.hβtail t ht.le

lemma hasDerivAt_β₁_tail {s : ℝ} (hs : X.T < s) : HasDerivAt X.β₁ 0 s := by
  refine (hasDerivAt_const s (0:ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact X.hβ₁tail t ht

/-- `β` is differentiable off the break. -/
lemma hasDerivAt_β' {s : ℝ} (hs : 0 ≤ s) (hsT : s ≠ X.T) : HasDerivAt X.β (X.β₁ s) s := by
  rcases lt_or_gt_of_ne hsT with h | h
  · exact X.hβ s ⟨hs, h⟩
  · exact X.hasDerivAt_β_tail h

lemma β_T : X.β X.T = 0 := X.hβtail X.T le_rfl

lemma α_T : X.α X.T = ((X.T + X.u : ℝ) : ℂ) := X.hαtail X.T le_rfl

/-! ### The determinant `det E = r²` -/

/-- `det E = |α|² - |β|² = r²`. -/
def ρ (s : ℝ) : ℝ := Complex.normSq (X.α s) - Complex.normSq (X.β s)

lemma ρ_pos {s : ℝ} (hs : 0 ≤ s) : 0 < X.ρ s := by
  have := X.hdet s hs; unfold ρ; linarith

lemma α_ne {s : ℝ} (hs : 0 ≤ s) : X.α s ≠ 0 := fun h => by
  have := X.hdet s hs
  rw [h, map_zero] at this
  linarith [Complex.normSq_nonneg (X.β s)]

lemma ρ_tail {s : ℝ} (hs : X.T ≤ s) : X.ρ s = (s + X.u) ^ 2 := by
  unfold ρ; rw [X.hαtail s hs, X.hβtail s hs, Complex.normSq_ofReal, map_zero]; ring

lemma continuousOn_ρ : ContinuousOn X.ρ (Ici 0) :=
  (Complex.continuous_normSq.comp_continuousOn X.continuousOn_α).sub
    (Complex.continuous_normSq.comp_continuousOn X.continuousOn_β)

/-! ### Bounds -/

lemma exists_bound_α (ha : 0 < a) : ∃ K, 0 ≤ K ∧ ∀ s, 0 ≤ s → ‖X.α s‖ ≤ K * (s + a) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (X.continuousOn_α.mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, X.hT.le⟩)
  refine ⟨(M + |X.u|) / a + 1, by positivity, fun s hs => ?_⟩
  have hsa : 0 < s + a := by linarith
  have key : M + |X.u| + s ≤ ((M + |X.u|) / a + 1) * (s + a) := by
    have : (M + |X.u|) ≤ (M + |X.u|) / a * (s + a) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      nlinarith [abs_nonneg X.u]
    nlinarith
  rcases le_or_gt s X.T with h | h
  · have := hM s ⟨hs, h⟩
    nlinarith [abs_nonneg X.u]
  · rw [X.hαtail s h.le, Complex.norm_real, Real.norm_eq_abs]
    have : |s + X.u| ≤ s + |X.u| := by
      rw [abs_le]; constructor <;> linarith [abs_nonneg X.u, neg_abs_le X.u, le_abs_self X.u]
    nlinarith

lemma exists_bound_β : ∃ M, 0 ≤ M ∧ ∀ s, 0 ≤ s → ‖X.β s‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn X.hβc
  refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
  rcases le_or_gt s X.T with h | h
  · exact le_trans (hM s ⟨hs, h⟩) (le_max_left _ _)
  · rw [X.hβtail s h.le, norm_zero]; exact le_max_right _ _

lemma integrableOn_kα (ha : 0 < a) : IntegrableOn (fun t => (kz a t : ℂ) * X.α t) (Ioi 0) := by
  obtain ⟨K, hK0, hK⟩ := X.exists_bound_α ha
  refine integrableOn_of_norm_le ha (B := a * K)
    (((continuousOn_kx ha X.continuousOn_α).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) fun s hs => ?_
  have hs0 : (0:ℝ) ≤ s := le_of_lt hs
  have hsa : 0 < s + a := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold kz; positivity)]
  have e : a * K * (1 / (s + a) ^ 2) = kz a s * (K * (s + a)) := by unfold kz; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (hK s hs0) (by unfold kz; positivity)

lemma kβ_tail {t : ℝ} (ht : X.T ≤ t) : (kz a t : ℂ) * X.β t = 0 := by
  rw [X.hβtail t ht, mul_zero]

lemma integrableOn_kβ (ha : 0 < a) : IntegrableOn (fun t => (kz a t : ℂ) * X.β t) (Ioi 0) :=
  integrableOn_Ioi_of_Icc X.hT.le ((continuousOn_kx ha X.continuousOn_β).mono Icc_subset_Ici_self)
    fun _ ht => X.kβ_tail ht.le

/-! ### The moment `𝒯 = ∫ k_a E` and the primitives -/

/-- `𝒯⁺ = ∫ k_a α`. -/
def Tα (a : ℝ) : ℂ := Tmom a X.α
/-- `𝒯⁻ = ∫ k_a β`. -/
def Tβ (a : ℝ) : ℂ := Tmom a X.β

/-- `q_α = I_α - (f/g) α`; under the fit `𝒯⁺ - 1 = ζ` this is `v̂/g`. -/
def qα (a s : ℝ) : ℂ := qf a X.α s
/-- `q_β = I_β - (f/g) β`. -/
def qβ (a s : ℝ) : ℂ := qf a X.β s
/-- `Ψ_α = (s + a) α' - α`. -/
def Ψα (a s : ℝ) : ℂ := Ψf a X.α X.α₁ s
/-- `Ψ_β = (s + a) β' - β`. -/
def Ψβ (a s : ℝ) : ℂ := Ψf a X.β X.β₁ s

lemma tendsto_Imom_α (ha : 0 < a) : Tendsto (Imom a X.α) atTop (𝓝 (X.Tα a)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (X.integrableOn_kα ha) tendsto_id

lemma Imom_β_tail (ha : 0 < a) {s : ℝ} (hs : X.T ≤ s) : Imom a X.β s = X.Tβ a := by
  have hT := X.hT
  have hint := X.integrableOn_kβ ha
  have h1 : ∫ t in X.T..s, (kz a t : ℂ) * X.β t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℂ)) fun t ht => by
      rw [uIcc_of_le hs] at ht; exact X.kβ_tail ht.1]
    simp
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn hint le_rfl hT.le)
    (intervalIntegrable_of_integrableOn hint hT.le hs)
  have h3 := intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hT.le))
  have h4 : ∫ t in Ioi X.T, (kz a t : ℂ) * X.β t = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℂ))
      fun t ht => X.kβ_tail (le_of_lt ht)]
    simp
  unfold Imom Tβ Tmom
  rw [← h2, h1, add_zero, ← h3, h4, add_zero]

lemma Ψα_tail {s : ℝ} (hs : X.T ≤ s) : X.Ψα a s = ((a - X.u : ℝ) : ℂ) := by
  unfold Ψα Ψf; rw [X.α₁_tail hs, X.hαtail s hs]; push_cast; ring

lemma Ψβ_tail {s : ℝ} (hs : X.T < s) : X.Ψβ a s = 0 := by
  unfold Ψβ Ψf; rw [X.hβ₁tail s hs, X.hβtail s hs.le]; simp

lemma continuousOn_Ψα : ContinuousOn (X.Ψα a) (Ici 0) :=
  ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.add continuousOn_const)).mul
    X.hα₁c).sub X.continuousOn_α

lemma continuousOn_Ψβ : ContinuousOn (X.Ψβ a) (Icc 0 X.T) :=
  ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.add continuousOn_const)).mul
    X.hβ₁c).sub X.hβc

lemma exists_bound_Ψα : ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s → ‖X.Ψα a s‖ ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((X.continuousOn_Ψα (a := a)).mono (Icc_subset_Ici_self : Icc 0 X.T ⊆ Ici 0))
  refine ⟨max (max M |a - X.u|) 0, le_max_right _ _, fun s hs => ?_⟩
  rcases le_or_gt s X.T with h | h
  · exact le_trans (hM s ⟨hs, h⟩) (le_trans (le_max_left _ _) (le_max_left _ _))
  · rw [X.Ψα_tail h.le, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (le_max_right _ _) (le_max_left _ _)

lemma exists_bound_Ψβ : ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s → ‖X.Ψβ a s‖ ≤ B := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (X.continuousOn_Ψβ (a := a))
  refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
  rcases le_or_gt s X.T with h | h
  · exact le_trans (hM s ⟨hs, h⟩) (le_max_left _ _)
  · rw [X.Ψβ_tail h, norm_zero]; exact le_max_right _ _

lemma hasDerivAt_qα (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (X.qα a) (-((κ a s : ℂ) * X.Ψα a s)) s :=
  hasDerivAt_qf ha X.continuousOn_α hs (X.hα s hs.le)

lemma hasDerivAt_qβ (ha : 0 < a) {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) :
    HasDerivAt (X.qβ a) (-((κ a s : ℂ) * X.Ψβ a s)) s :=
  hasDerivAt_qf ha X.continuousOn_β hs (X.hasDerivAt_β' hs.le hsT)

lemma continuousOn_qα (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) : ContinuousOn (X.qα a) (Icc 0 S) :=
  continuousOn_qf ha X.continuousOn_α hS

lemma continuousOn_qβ (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) : ContinuousOn (X.qβ a) (Icc 0 S) :=
  continuousOn_qf ha X.continuousOn_β hS

lemma qα_zero : X.qα a 0 = 0 := qf_zero
lemma qβ_zero : X.qβ a 0 = 0 := qf_zero

/-- `(f/g) α = s(s+u)/(s+a)² → 1` on the tail. -/
lemma tendsto_fg_α : Tendsto (fun s => (fg a s : ℂ) * X.α s) atTop (𝓝 1) := by
  have h := (Complex.continuous_ofReal.tendsto 1).comp (PerRayDerivations.tendsto_ratio_sq X.u a)
  rw [Complex.ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop X.T] with s hs
  rw [X.hαtail s hs]
  simp only [Function.comp_apply, fg]
  push_cast
  ring

lemma tendsto_qα (ha : 0 < a) : Tendsto (X.qα a) atTop (𝓝 (X.Tα a - 1)) :=
  (X.tendsto_Imom_α ha).sub X.tendsto_fg_α

lemma qβ_tail (ha : 0 < a) {s : ℝ} (hs : X.T ≤ s) : X.qβ a s = X.Tβ a := by
  unfold qβ qf; rw [X.Imom_β_tail ha hs, X.hβtail s hs, mul_zero, sub_zero]

/-- The quadratic vanishing `|q_α| ≤ C s²` at the vertex. -/
lemma exists_bound_qα (ha : 0 < a) : ∃ C, 0 ≤ C ∧ ∀ s, 0 ≤ s → ‖X.qα a s‖ ≤ C * s ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψα (a := a)
  refine ⟨B / a ^ 3, by positivity, fun s hs => ?_⟩
  rcases hs.lt_or_eq with hs' | hs'
  · have hcont : ContinuousOn (fun t => -((κ a t : ℂ) * X.Ψα a t)) (Icc 0 s) :=
      ((((Complex.continuous_ofReal.comp_continuousOn (continuousOn_κ ha))).mul
        (X.continuousOn_Ψα (a := a))).neg).mono Icc_subset_Ici_self
    have hFTC := integral_eq_sub_of_hasDerivAt_of_le hs (X.continuousOn_qα ha hs)
      (fun t ht => X.hasDerivAt_qα ha ht.1) (hcont.intervalIntegrable_of_Icc hs)
    rw [X.qα_zero, sub_zero] at hFTC
    rw [← hFTC]
    have hb : ∀ t ∈ Set.uIoc (0:ℝ) s, ‖-((κ a t : ℂ) * X.Ψα a t)‖ ≤ B / a ^ 3 * s := by
      intro t ht
      rw [uIoc_of_le hs] at ht
      have ht0 : 0 < t := ht.1
      have hta : 0 < t + a := by linarith
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (κ_nonneg ha ht0.le)]
      have h1 : κ a t ≤ s / a ^ 3 :=
        div_le_div₀ hs ht.2 (by positivity) (pow_le_pow_left₀ ha.le (by linarith) 3)
      calc κ a t * ‖X.Ψα a t‖ ≤ s / a ^ 3 * B :=
            mul_le_mul h1 (hB t ht0.le) (norm_nonneg _) (by positivity)
        _ = B / a ^ 3 * s := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hs'] at this
    calc _ ≤ B / a ^ 3 * s * s := this
      _ = B / a ^ 3 * s ^ 2 := by ring
  · subst hs'; simp [X.qα_zero]

/-! ### The radial polynomial `𝒫(E)`: Propositions `prop:green` and `prop:first` -/

/-- The radial integrand of one component, `-f |x'|² + (f''/2)|x|²` at zero impact
(`f''/2 = -k_a`). Summed with signs, `radX α - radX β = -f det E' + (f''/2) det E`. -/
def radX (a : ℝ) (x x₁ : ℝ → ℂ) (s : ℝ) : ℝ :=
  -(s / (s + a) * Complex.normSq (x₁ s)) - kz a s * Complex.normSq (x s)

/-- **The exact derivative behind `prop:green`, componentwise.**
`(f/g²)|Ψ_x|² + (-f|x'|² + (f''/2)|x|²) = (-(f/g)|x|²)'`. -/
lemma hasDerivAt_gB (ha : 0 < a) {x x₁ : ℝ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hd : HasDerivAt x (x₁ s) s) :
    HasDerivAt (fun t => -(fg a t * Complex.normSq (x t)))
      (radX a x x₁ s + κ a s * Complex.normSq (Ψf a x x₁ s)) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h := ((hasDerivAt_fg ha hs).mul (Picone.hasDerivAt_normSq hd)).neg
  convert h using 1
  unfold radX kz κ Ψf fg
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

lemma continuousOn_radX (ha : 0 < a) {x x₁ : ℝ → ℂ} {S : Set ℝ} (hS : S ⊆ Ici 0)
    (hx : ContinuousOn x S) (hx₁ : ContinuousOn x₁ S) : ContinuousOn (radX a x x₁) S := by
  have h1 : ContinuousOn (fun s : ℝ => s / (s + a)) S := fun s hs => by
    have : (0:ℝ) < s + a := by have : (0:ℝ) ≤ s := hS hs; linarith
    exact (continuousAt_id.div (continuousAt_id.add continuousAt_const)
      this.ne').continuousWithinAt
  exact ((h1.mul (Complex.continuous_normSq.comp_continuousOn hx₁)).neg).sub
    (((continuousOn_kz ha).mono hS).mul (Complex.continuous_normSq.comp_continuousOn hx))

/-- `(f/g²)|Ψ_α|²`, the integrand of `𝒬(v̂)` under the fit. -/
def QA (a s : ℝ) : ℝ := κ a s * Complex.normSq (X.Ψα a s)
/-- `(f/g²)|Ψ_β|²`. -/
def QB (a s : ℝ) : ℝ := κ a s * Complex.normSq (X.Ψβ a s)

lemma continuousOn_QA (ha : 0 < a) : ContinuousOn (X.QA a) (Ici 0) :=
  (continuousOn_κ ha).mul (Complex.continuous_normSq.comp_continuousOn X.continuousOn_Ψα)

lemma continuousOn_QB (ha : 0 < a) : ContinuousOn (X.QB a) (Icc 0 X.T) :=
  ((continuousOn_κ ha).mono Icc_subset_Ici_self).mul
    (Complex.continuous_normSq.comp_continuousOn X.continuousOn_Ψβ)

lemma QB_tail {s : ℝ} (hs : X.T < s) : X.QB a s = 0 := by
  unfold QB; rw [X.Ψβ_tail hs]; simp

lemma integrableOn_QA (ha : 0 < a) : IntegrableOn (X.QA a) (Ioi 0) := by
  obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψα (a := a)
  refine integrableOn_of_norm_le ha (B := B ^ 2)
    (((X.continuousOn_QA ha).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    fun s hs => ?_
  have hs0 : (0:ℝ) ≤ s := le_of_lt hs
  unfold QA
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (κ_nonneg ha hs0) (Complex.normSq_nonneg _)),
    Complex.normSq_eq_norm_sq]
  have h2 : ‖X.Ψα a s‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB s hs0) 2
  calc κ a s * ‖X.Ψα a s‖ ^ 2 ≤ 1 / (s + a) ^ 2 * B ^ 2 :=
        mul_le_mul (κ_le ha hs0) h2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma integrableOn_QB (ha : 0 < a) : IntegrableOn (X.QB a) (Ioi 0) :=
  integrableOn_Ioi_of_Icc X.hT.le (X.continuousOn_QB ha) fun _ hs => X.QB_tail hs

/-- The truncated sums of `𝒫(E)` (`eq:polynomial` at zero impact):
`S + 2u - 2a + ∫_0^S (-f det E' + (f''/2) det E)`. -/
def PpSeq (a S : ℝ) : ℝ :=
  S + 2 * X.u - 2 * a + ∫ s in (0:ℝ)..S, (radX a X.α X.α₁ s - radX a X.β X.β₁ s)

/-- The radial polynomial `𝒫(E)`, as the limit of `PpSeq`. -/
def Ppoly (a : ℝ) : ℝ := limUnder atTop (X.PpSeq a)

lemma radXβ_tail {s : ℝ} (hs : X.T < s) : radX a X.β X.β₁ s = 0 := by
  unfold radX; rw [X.hβ₁tail s hs, X.hβtail s hs.le]; simp

lemma integrableOn_radXβ (ha : 0 < a) : IntegrableOn (radX a X.β X.β₁) (Ioi 0) :=
  integrableOn_Ioi_of_Icc X.hT.le (continuousOn_radX ha Icc_subset_Ici_self X.hβc X.hβ₁c)
    fun _ hs => X.radXβ_tail hs

lemma intervalIntegrable_radXα (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (radX a X.α X.α₁) volume x y :=
  ((continuousOn_radX ha (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hx))
    (X.continuousOn_α.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hx)))
    (X.hα₁c.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hx))))).intervalIntegrable_of_Icc hxy

/-- `∫_0^S radX α = -(f/g)(S)|α(S)|² - ∫_0^S (f/g²)|Ψ_α|²`. -/
lemma integral_radXα (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) :
    ∫ s in (0:ℝ)..S, radX a X.α X.α₁ s =
      -(fg a S * Complex.normSq (X.α S)) - ∫ s in (0:ℝ)..S, X.QA a s := by
  have hQ := intervalIntegrable_of_integrableOn (X.integrableOn_QA ha) le_rfl hS
  have hR := X.intervalIntegrable_radXα ha le_rfl hS
  have hc : ContinuousOn (fun t => -(fg a t * Complex.normSq (X.α t))) (Icc 0 S) :=
    ((((continuousOn_fg ha).mono Icc_subset_Ici_self).mul
      (Complex.continuous_normSq.comp_continuousOn (X.continuousOn_α.mono Icc_subset_Ici_self))).neg)
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun s => radX a X.α X.α₁ s + X.QA a s) hS hc
    (fun s hs => hasDerivAt_gB ha hs.1.le (X.hα s hs.1.le)) (hR.add hQ)
  rw [intervalIntegral.integral_add hR hQ] at hFTC
  have h0 : fg a 0 = 0 := by simp [fg]
  rw [h0, zero_mul, neg_zero, sub_zero] at hFTC
  unfold QA Ψα at *
  linarith

/-- `∫_0^S radX β = -∫_0^S (f/g²)|Ψ_β|²` for `S ≥ T`: the boundary term vanishes at both ends,
and the integration passes through the break where `β'` jumps. -/
lemma integral_radXβ (ha : 0 < a) {S : ℝ} (hS : X.T ≤ S) :
    ∫ s in (0:ℝ)..S, radX a X.β X.β₁ s = -∫ s in (0:ℝ)..S, X.QB a s := by
  have hS0 : 0 ≤ S := le_trans X.hT.le hS
  have hQ := intervalIntegrable_of_integrableOn (X.integrableOn_QB ha) le_rfl hS0
  have hR := intervalIntegrable_of_integrableOn (X.integrableOn_radXβ ha) le_rfl hS0
  have hc : ContinuousOn (fun t => -(fg a t * Complex.normSq (X.β t))) (Icc 0 S) :=
    ((((continuousOn_fg ha).mono Icc_subset_Ici_self).mul
      (Complex.continuous_normSq.comp_continuousOn (X.continuousOn_β.mono Icc_subset_Ici_self))).neg)
  have hFTC := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le _
    (fun s => radX a X.β X.β₁ s + X.QB a s) hS0
    (Set.countable_singleton X.T) hc
    (fun s hs => hasDerivAt_gB ha hs.1.1.le (X.hasDerivAt_β' hs.1.1.le hs.2)) (hR.add hQ)
  rw [intervalIntegral.integral_add hR hQ, X.hβtail S hS] at hFTC
  simp only [map_zero, mul_zero, neg_zero, fg, zero_div, zero_mul, sub_zero] at hFTC
  linarith

/-- `S + 2u - 2a - (f/g)(S)(S + u)² → 0`. -/
lemma tendsto_ends (a u : ℝ) (ha : 0 < a) :
    Tendsto (fun S : ℝ => S + 2 * u - 2 * a - S / (S + a) ^ 2 * (S + u) ^ 2) atTop (𝓝 0) := by
  have hsa_top : Tendsto (fun S : ℝ => S + a) atTop atTop := tendsto_atTop_add_const_right _ a tendsto_id
  have hA : Tendsto (fun S : ℝ => 2 * a * (u - a) / (S + a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsa_top
  have h2 : Tendsto (fun S : ℝ => S / (S + a)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
    have := ((hinv.const_mul a).const_add 1).inv₀ (by norm_num)
    simp only [mul_zero, add_zero, inv_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    field_simp
  have hB : Tendsto (fun S : ℝ => S / (S + a) * (1 / (S + a))) atTop (𝓝 (1 * 0)) := by
    refine h2.mul ?_
    have := tendsto_inv_atTop_zero.comp hsa_top
    simp only [one_div]
    exact this
  have hmain := hA.sub (hB.const_mul ((u - a) ^ 2))
  simp only [mul_zero, sub_zero] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  have hSa : S + a ≠ 0 := by linarith
  field_simp
  ring

/-- **`prop:green`, radial part, for a general sheared one-break coframe.**
`𝒫(E) = -∫ (f/g²)(|Ψ_α|² - |Ψ_β|²)`, i.e. the truncated sums converge to
`-∫ (f/g²) det(gE' - g'E)`. -/
theorem tendsto_PpSeq_green (ha : 0 < a) :
    Tendsto (X.PpSeq a) atTop
      (𝓝 (-(∫ s in Ioi (0:ℝ), X.QA a s) + ∫ s in Ioi (0:ℝ), X.QB a s)) := by
  have hA := intervalIntegral_tendsto_integral_Ioi 0 (X.integrableOn_QA ha) tendsto_id
  have hB := intervalIntegral_tendsto_integral_Ioi 0 (X.integrableOn_QB ha) tendsto_id
  have hmain := ((tendsto_ends a X.u ha).sub hA).add hB
  simp only [zero_sub] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop X.T] with S hS
  have hS0 : 0 ≤ S := le_trans X.hT.le hS
  have hRa := X.intervalIntegrable_radXα ha le_rfl hS0
  have hRb := intervalIntegrable_of_integrableOn (X.integrableOn_radXβ ha) le_rfl hS0
  unfold PpSeq
  simp only [id]
  rw [intervalIntegral.integral_sub hRa hRb, X.integral_radXα ha hS0, X.integral_radXβ ha hS,
    X.hαtail S hS, Complex.normSq_ofReal]
  unfold fg
  ring

theorem Ppoly_green (ha : 0 < a) :
    X.Ppoly a = -(∫ s in Ioi (0:ℝ), X.QA a s) + ∫ s in Ioi (0:ℝ), X.QB a s := by
  rw [Ppoly, (X.tendsto_PpSeq_green ha).limUnder_eq]

/-! ### `prop:first`: the boundary expression `B = [f (det E)' - f' det E]/2` -/

/-- `ρ'/2 = Re(ᾱα' - β̄β')`. -/
def P (s : ℝ) : ℝ := ((starRingEnd ℂ) (X.α s) * X.α₁ s - (starRingEnd ℂ) (X.β s) * X.β₁ s).re

/-- `B = f ρ'/2 - f' ρ/2` at zero impact. -/
def Bf (a s : ℝ) : ℝ := s / (s + a) * X.P s - a / (s + a) ^ 2 * X.ρ s / 2

/-- **The radial integration by parts of `prop:first` for a general coframe.** If at `s` the
components have second derivatives `A₂`, `B₂` with `Re(ᾱA₂ - β̄B₂) = -j det E` (`eq:twist`), then
`B' = -(-f det E' + (f''/2) det E) - f j det E`. -/
lemma hasDerivAt_Bgen (ha : 0 < a) {α α₁ β β₁ : ℝ → ℂ} {A₂ B₂ : ℂ} {jj s : ℝ} (hs : 0 ≤ s)
    (h1 : HasDerivAt α (α₁ s) s) (h2 : HasDerivAt α₁ A₂ s) (h3 : HasDerivAt β (β₁ s) s)
    (h4 : HasDerivAt β₁ B₂ s)
    (htw : ((starRingEnd ℂ) (α s) * A₂ - (starRingEnd ℂ) (β s) * B₂).re =
      -(jj * (Complex.normSq (α s) - Complex.normSq (β s)))) :
    HasDerivAt (fun t => t / (t + a) * ((starRingEnd ℂ) (α t) * α₁ t -
        (starRingEnd ℂ) (β t) * β₁ t).re -
        a / (t + a) ^ 2 * (Complex.normSq (α t) - Complex.normSq (β t)) / 2)
      (-(radX a α α₁ s - radX a β β₁ s) -
        s / (s + a) * jj * (Complex.normSq (α s) - Complex.normSq (β s))) s := by
  have hsa : s + a ≠ 0 := by linarith
  have hP : HasDerivAt (fun t => ((starRingEnd ℂ) (α t) * α₁ t -
      (starRingEnd ℂ) (β t) * β₁ t).re)
      (Complex.normSq (α₁ s) - Complex.normSq (β₁ s) -
        jj * (Complex.normSq (α s) - Complex.normSq (β s))) s := by
    have h := hasDerivAt_re (((hasDerivAt_conj h1).mul h2).sub ((hasDerivAt_conj h3).mul h4))
    convert h using 1
    have e : (starRingEnd ℂ) (α₁ s) * α₁ s + (starRingEnd ℂ) (α s) * A₂ -
        ((starRingEnd ℂ) (β₁ s) * β₁ s + (starRingEnd ℂ) (β s) * B₂) =
        ((starRingEnd ℂ) (α₁ s) * α₁ s - (starRingEnd ℂ) (β₁ s) * β₁ s) +
          ((starRingEnd ℂ) (α s) * A₂ - (starRingEnd ℂ) (β s) * B₂) := by ring
    rw [e, Complex.add_re, htw, Complex.sub_re, re_conj_mul_self, re_conj_mul_self]
    ring
  have hρ : HasDerivAt (fun t => Complex.normSq (α t) - Complex.normSq (β t))
      (2 * ((starRingEnd ℂ) (α s) * α₁ s).re - 2 * ((starRingEnd ℂ) (β s) * β₁ s).re) s :=
    (Picone.hasDerivAt_normSq h1).sub (Picone.hasDerivAt_normSq h3)
  have hF : HasDerivAt (fun t : ℝ => t / (t + a)) (a / (s + a) ^ 2) s := by
    have := (hasDerivAt_id' s).div ((hasDerivAt_id' s).add_const a) hsa
    convert this using 1; field_simp; ring
  have hF1 : HasDerivAt (fun t : ℝ => a / (t + a) ^ 2) (-2 * a / (s + a) ^ 3) s := by
    have h3 : HasDerivAt (fun t => (t + a) ^ 2) (2 * (s + a)) s := by
      have := ((hasDerivAt_id' s).add_const a).fun_pow 2
      convert this using 1; ring
    have := (hasDerivAt_const s a).div h3 (pow_ne_zero 2 hsa)
    convert this using 1; field_simp; ring
  have h := (hF.mul hP).sub ((hF1.mul hρ).div_const 2)
  convert h using 1
  unfold radX kz
  rw [Complex.sub_re]
  field_simp
  ring

lemma P_tail {s : ℝ} (hs : X.T ≤ s) : X.P s = s + X.u := by
  unfold P; rw [X.hαtail s hs, X.hβtail s hs, X.α₁_tail hs]; simp

lemma Bf_tail {s : ℝ} (hs : X.T ≤ s) :
    X.Bf a s = s / (s + a) * (s + X.u) - a / (s + a) ^ 2 * (s + X.u) ^ 2 / 2 := by
  unfold Bf; rw [X.P_tail hs, X.ρ_tail hs]

lemma Bf_zero (ha : 0 < a) : X.Bf a 0 = -(X.ρ 0 / (2 * a)) := by
  unfold Bf; field_simp; ring

/-- `conj β · β'` is continuous on `[0, ∞)`: it is continuous on `[0, T]` and zero beyond. -/
lemma continuousOn_ββ₁ : ContinuousOn (fun s => (starRingEnd ℂ) (X.β s) * X.β₁ s) (Ici 0) := by
  have h1 : ContinuousOn (fun s => (starRingEnd ℂ) (X.β s) * X.β₁ s) (Icc 0 X.T) :=
    (Complex.continuous_conj.comp_continuousOn X.hβc).mul X.hβ₁c
  have h2 : ContinuousOn (fun s => (starRingEnd ℂ) (X.β s) * X.β₁ s) (Ici X.T) :=
    continuousOn_const.congr fun s hs => by
      show (starRingEnd ℂ) (X.β s) * X.β₁ s = 0
      rw [X.hβtail s hs, map_zero, zero_mul]
  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
  rwa [Icc_union_Ici_eq_Ici X.hT.le] at this

lemma continuousOn_P : ContinuousOn X.P (Ici 0) :=
  Complex.continuous_re.comp_continuousOn
    (((Complex.continuous_conj.comp_continuousOn X.continuousOn_α).mul X.hα₁c).sub
      X.continuousOn_ββ₁)

lemma continuousOn_Bf (ha : 0 < a) : ContinuousOn (X.Bf a) (Ici 0) := by
  have h1 : ContinuousOn (fun s : ℝ => s / (s + a)) (Ici 0) := fun s hs => by
    have : (0:ℝ) < s + a := by have : (0:ℝ) ≤ s := hs; linarith
    exact (continuousAt_id.div (continuousAt_id.add continuousAt_const)
      this.ne').continuousWithinAt
  have h2 : ContinuousOn (fun s : ℝ => a / (s + a) ^ 2) (Ici 0) := fun s hs => by
    have : (0:ℝ) < s + a := by have : (0:ℝ) ≤ s := hs; linarith
    exact (continuousAt_const.div (by fun_prop : ContinuousAt (fun t : ℝ => (t + a) ^ 2) s)
      (pow_pos this 2).ne').continuousWithinAt
  exact (h1.mul X.continuousOn_P).sub ((h2.mul X.continuousOn_ρ).div_const 2)

/-- The integrand `f j det E` of `∫ f j r²`. -/
def frjI (a s : ℝ) : ℝ := s / (s + a) * X.j s * X.ρ s

lemma integrableOn_frjI (ha : 0 < a) : IntegrableOn (X.frjI a) (Ioi 0) := by
  refine integrableOn_Ioi_of_Icc X.hT.le ?_ fun s hs => by simp [frjI, X.hjtail s hs]
  have h1 : ContinuousOn (fun s : ℝ => s / (s + a)) (Icc 0 X.T) := fun s hs => by
    have : (0:ℝ) < s + a := by linarith [hs.1]
    exact (continuousAt_id.div (continuousAt_id.add continuousAt_const)
      this.ne').continuousWithinAt
  exact (h1.mul X.hjc).mul (X.continuousOn_ρ.mono Icc_subset_Ici_self)

lemma hasDerivAt_Bf (ha : 0 < a) {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) :
    HasDerivAt (X.Bf a) (-(radX a X.α X.α₁ s - radX a X.β X.β₁ s) - X.frjI a s) s := by
  rcases lt_or_gt_of_ne hsT with h | h
  · have hm : s ∈ Ioo 0 X.T := ⟨hs, h⟩
    have htw : ((starRingEnd ℂ) (X.α s) * X.α₂ s - (starRingEnd ℂ) (X.β s) * X.β₂ s).re =
        -(X.j s * (Complex.normSq (X.α s) - Complex.normSq (X.β s))) := by
      rw [X.htwist s hm, Complex.ofReal_re]
    have := hasDerivAt_Bgen ha hs.le (X.hα s hs.le) (X.hα₂ s hm) (X.hβ s ⟨hs.le, h⟩)
      (X.hβ₂ s hm) htw
    unfold Bf P frjI ρ
    convert this using 1
  · have htw : ((starRingEnd ℂ) (X.α s) * 0 - (starRingEnd ℂ) (X.β s) * 0).re =
        -(X.j s * (Complex.normSq (X.α s) - Complex.normSq (X.β s))) := by
      rw [X.hjtail s h]; simp
    have := hasDerivAt_Bgen ha hs.le (X.hα s hs.le) (X.hasDerivAt_α₁_tail h)
      (X.hasDerivAt_β_tail h) (X.hasDerivAt_β₁_tail h) htw
    unfold Bf P frjI ρ
    convert this using 1

/-- `S + 2u - 2a - B(S) → u - a/2` along the tail. -/
lemma tendsto_ends_first (a u : ℝ) (ha : 0 < a) :
    Tendsto (fun S : ℝ => S + 2 * u - 2 * a -
      (S / (S + a) * (S + u) - a / (S + a) ^ 2 * (S + u) ^ 2 / 2)) atTop (𝓝 (u - a / 2)) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
  have h1 : Tendsto (fun S : ℝ => (S + u) / (S + a)) atTop (𝓝 1) := by
    have := ((hinv.const_mul u).const_add 1).div ((hinv.const_mul a).const_add 1) (by norm_num)
    simp only [mul_zero, add_zero, div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-a)] with S hS hSa
    have : S + a ≠ 0 := by linarith
    simp only [Pi.div_apply]
    field_simp
  have h2 : Tendsto (fun S : ℝ => S / (S + a)) atTop (𝓝 1) := by
    have := ((hinv.const_mul a).const_add 1).inv₀ (by norm_num)
    simp only [mul_zero, add_zero, inv_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with S hS
    field_simp
  have hmain := ((h2.const_mul (a - u)).add_const (2 * u - 2 * a)).add ((h1.pow 2).const_mul (a / 2))
  have e : (a - u) * 1 + (2 * u - 2 * a) + a / 2 * 1 ^ 2 = u - a / 2 := by ring
  rw [e] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with S hS
  have : S + a ≠ 0 := by linarith
  field_simp
  ring

/-- **`prop:first`, radial part, for a general sheared one-break coframe.**
`S + 2u - 2a + ∫_0^S(-f det E' + (f''/2) det E) → u - a/2 - r_i²/(2a) - ∫_0^∞ f j r²`. -/
theorem tendsto_PpSeq_first (ha : 0 < a) :
    Tendsto (X.PpSeq a) atTop (𝓝 (X.u - a / 2 - X.ρ 0 / (2 * a) -
      ∫ s in Ioi (0:ℝ), X.frjI a s)) := by
  have hJlim := intervalIntegral_tendsto_integral_Ioi 0 (X.integrableOn_frjI ha) tendsto_id
  have hmain := ((tendsto_ends_first a X.u ha).sub_const (X.ρ 0 / (2 * a))).sub hJlim
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop X.T] with S hS
  have hS0 : 0 ≤ S := le_trans X.hT.le hS
  have hRa := X.intervalIntegrable_radXα ha le_rfl hS0
  have hRb := intervalIntegrable_of_integrableOn (X.integrableOn_radXβ ha) le_rfl hS0
  have hJ := intervalIntegrable_of_integrableOn (X.integrableOn_frjI ha) le_rfl hS0
  have hFTC := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le _ _ hS0
    (Set.countable_singleton X.T) ((X.continuousOn_Bf ha).mono Icc_subset_Ici_self)
    (fun s hs => X.hasDerivAt_Bf ha hs.1.1 hs.2) ((hRa.sub hRb).neg.sub hJ)
  have e1 : ∫ x in (0:ℝ)..S, (-(radX a X.α X.α₁ x - radX a X.β X.β₁ x) - X.frjI a x) =
      -((∫ x in (0:ℝ)..S, radX a X.α X.α₁ x) - ∫ x in (0:ℝ)..S, radX a X.β X.β₁ x) -
        ∫ x in (0:ℝ)..S, X.frjI a x := by
    rw [intervalIntegral.integral_sub (f := fun x => -(radX a X.α X.α₁ x - radX a X.β X.β₁ x))
      (hRa.sub hRb).neg hJ, intervalIntegral.integral_neg,
      intervalIntegral.integral_sub hRa hRb]
  rw [e1, X.Bf_tail hS, X.Bf_zero ha] at hFTC
  have e2 : ∫ x in (0:ℝ)..S, (radX a X.α X.α₁ x - radX a X.β X.β₁ x) =
      (∫ x in (0:ℝ)..S, radX a X.α X.α₁ x) - ∫ x in (0:ℝ)..S, radX a X.β X.β₁ x :=
    intervalIntegral.integral_sub hRa hRb
  simp only [id]
  unfold PpSeq
  rw [e2]
  linarith

theorem Ppoly_first (ha : 0 < a) :
    X.Ppoly a = X.u - a / 2 - X.ρ 0 / (2 * a) - ∫ s in Ioi (0:ℝ), X.frjI a s := by
  rw [Ppoly, (X.tendsto_PpSeq_first ha).limUnder_eq]

/-! ### Shear geometry: `r`, `μ = β/α`, `ϖ`, `σ` and the focusing identity -/

/-- The areal radius `r = √det E`. -/
def r (s : ℝ) : ℝ := Real.sqrt (X.ρ s)
/-- `r' = ρ'/(2r) = P/r`. -/
def r₁ (s : ℝ) : ℝ := X.P s / X.r s
/-- `P' = det E' - j det E` (by `eq:twist`). -/
def P₁ (s : ℝ) : ℝ := Complex.normSq (X.α₁ s) - Complex.normSq (X.β₁ s) - X.j s * X.ρ s
/-- `r''`, by the quotient rule. -/
def r₂ (s : ℝ) : ℝ := (X.P₁ s * X.r s - X.P s * X.r₁ s) / X.r s ^ 2
/-- The shear ratio `μ = β/α`. -/
def μ (s : ℝ) : ℂ := X.β s / X.α s
/-- `μ' = (β'α - βα')/α²`. -/
def μ₁ (s : ℝ) : ℂ := (X.β₁ s * X.α s - X.β s * X.α₁ s) / X.α s ^ 2
/-- `ϖ = 1 - |μ|²`. -/
def ϖ (s : ℝ) : ℝ := 1 - Complex.normSq (X.μ s)
/-- `ω = Im(μ̄μ')/ϖ`, the connection of `𝔇 = ∂_s - iω`. -/
def ωs (s : ℝ) : ℝ := ((starRingEnd ℂ) (X.μ s) * X.μ₁ s).im / X.ϖ s
/-- `σ² = |μ'|²/ϖ²` (`eq:slots`). -/
def σ2 (s : ℝ) : ℝ := Complex.normSq (X.μ₁ s) / X.ϖ s ^ 2

lemma r_pos {s : ℝ} (hs : 0 ≤ s) : 0 < X.r s := Real.sqrt_pos.2 (X.ρ_pos hs)

lemma r_sq {s : ℝ} (hs : 0 ≤ s) : X.r s ^ 2 = X.ρ s := Real.sq_sqrt (X.ρ_pos hs).le

lemma r_tail {s : ℝ} (hs : X.T ≤ s) : X.r s = s + X.u := by
  unfold r; rw [X.ρ_tail hs, Real.sqrt_sq (by linarith [X.hTu])]

lemma r₁_tail {s : ℝ} (hs : X.T ≤ s) : X.r₁ s = 1 := by
  unfold r₁; rw [X.P_tail hs, X.r_tail hs, div_self (by linarith [X.hTu])]

lemma continuousOn_r : ContinuousOn X.r (Ici 0) :=
  Real.continuous_sqrt.comp_continuousOn X.continuousOn_ρ

lemma continuousOn_r₁ : ContinuousOn X.r₁ (Ici 0) :=
  X.continuousOn_P.div X.continuousOn_r fun _ hs => (X.r_pos hs).ne'

lemma ϖ_eq {s : ℝ} (hs : 0 ≤ s) : X.ϖ s = X.ρ s / Complex.normSq (X.α s) := by
  have hα : 0 < Complex.normSq (X.α s) := Complex.normSq_pos.2 (X.α_ne hs)
  unfold ϖ μ ρ
  rw [Complex.normSq_div]
  field_simp

lemma ϖ_pos {s : ℝ} (hs : 0 ≤ s) : 0 < X.ϖ s := by
  rw [X.ϖ_eq hs]
  exact div_pos (X.ρ_pos hs) (Complex.normSq_pos.2 (X.α_ne hs))

lemma ϖ_le_one (s : ℝ) : X.ϖ s ≤ 1 := by
  unfold ϖ; linarith [Complex.normSq_nonneg (X.μ s)]

lemma ρ_eq_ϖ {s : ℝ} (hs : 0 ≤ s) : X.ρ s = X.ϖ s * Complex.normSq (X.α s) := by
  have hα : 0 < Complex.normSq (X.α s) := Complex.normSq_pos.2 (X.α_ne hs)
  rw [X.ϖ_eq hs]; field_simp

lemma μ_tail {s : ℝ} (hs : X.T ≤ s) : X.μ s = 0 := by
  unfold μ; rw [X.hβtail s hs, zero_div]

lemma μ₁_tail {s : ℝ} (hs : X.T < s) : X.μ₁ s = 0 := by
  unfold μ₁; rw [X.hβ₁tail s hs, X.hβtail s hs.le]; simp

lemma ϖ_tail {s : ℝ} (hs : X.T ≤ s) : X.ϖ s = 1 := by
  unfold ϖ; rw [X.μ_tail hs, map_zero, sub_zero]

lemma continuousOn_μ : ContinuousOn X.μ (Ici 0) :=
  X.continuousOn_β.div X.continuousOn_α fun _ hs => X.α_ne hs

lemma continuousOn_ϖ : ContinuousOn X.ϖ (Ici 0) :=
  continuousOn_const.sub (Complex.continuous_normSq.comp_continuousOn X.continuousOn_μ)

lemma continuousOn_μ₁ : ContinuousOn X.μ₁ (Icc 0 X.T) :=
  ((X.hβ₁c.mul (X.continuousOn_α.mono Icc_subset_Ici_self)).sub
    (X.hβc.mul (X.hα₁c.mono Icc_subset_Ici_self))).div
    ((X.continuousOn_α.mono Icc_subset_Ici_self).pow 2)
    fun _ hs => pow_ne_zero 2 (X.α_ne hs.1)

lemma hasDerivAt_μ {s : ℝ} (hs : 0 ≤ s) (hsT : s ≠ X.T) : HasDerivAt X.μ (X.μ₁ s) s :=
  (X.hasDerivAt_β' hs hsT).div (X.hα s hs) (X.α_ne hs)

lemma normSq_μ_lt {s : ℝ} (hs : 0 ≤ s) : Complex.normSq (X.μ s) < 1 := by
  have := X.ϖ_pos hs; unfold ϖ at this; linarith

/-- The derivative of `P = Re(ᾱα' - β̄β')` wherever the twist holds. -/
lemma hasDerivAt_Pgen {α α₁ β β₁ : ℝ → ℂ} {A₂ B₂ : ℂ} {jj s : ℝ}
    (h1 : HasDerivAt α (α₁ s) s) (h2 : HasDerivAt α₁ A₂ s) (h3 : HasDerivAt β (β₁ s) s)
    (h4 : HasDerivAt β₁ B₂ s)
    (htw : ((starRingEnd ℂ) (α s) * A₂ - (starRingEnd ℂ) (β s) * B₂).re =
      -(jj * (Complex.normSq (α s) - Complex.normSq (β s)))) :
    HasDerivAt (fun t => ((starRingEnd ℂ) (α t) * α₁ t - (starRingEnd ℂ) (β t) * β₁ t).re)
      (Complex.normSq (α₁ s) - Complex.normSq (β₁ s) -
        jj * (Complex.normSq (α s) - Complex.normSq (β s))) s := by
  have h := hasDerivAt_re (((hasDerivAt_conj h1).mul h2).sub ((hasDerivAt_conj h3).mul h4))
  convert h using 1
  have e : (starRingEnd ℂ) (α₁ s) * α₁ s + (starRingEnd ℂ) (α s) * A₂ -
      ((starRingEnd ℂ) (β₁ s) * β₁ s + (starRingEnd ℂ) (β s) * B₂) =
      ((starRingEnd ℂ) (α₁ s) * α₁ s - (starRingEnd ℂ) (β₁ s) * β₁ s) +
        ((starRingEnd ℂ) (α s) * A₂ - (starRingEnd ℂ) (β s) * B₂) := by ring
  rw [e, Complex.add_re, htw, Complex.sub_re, re_conj_mul_self, re_conj_mul_self]
  ring

/-- The second derivatives on both smooth pieces: `(α'', β'')` inside, `(0, 0)` on the tail,
with the twist `Re(ᾱα'' - β̄β'') = -j det E` on each. -/
lemma second_off {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) :
    ∃ A₂ B₂ : ℂ, HasDerivAt X.α₁ A₂ s ∧ HasDerivAt X.β₁ B₂ s ∧
      (starRingEnd ℂ) (X.α s) * A₂ - (starRingEnd ℂ) (X.β s) * B₂ =
        ((-(X.j s * X.ρ s)) : ℝ) ∧
      ((starRingEnd ℂ) (X.α s) * X.α₁ s - (starRingEnd ℂ) (X.β s) * X.β₁ s).im = 0 := by
  rcases lt_or_gt_of_ne hsT with h | h
  · exact ⟨X.α₂ s, X.β₂ s, X.hα₂ s ⟨hs, h⟩, X.hβ₂ s ⟨hs, h⟩, X.htwist s ⟨hs, h⟩,
      X.hcof s ⟨hs, h⟩⟩
  · refine ⟨0, 0, X.hasDerivAt_α₁_tail h, X.hasDerivAt_β₁_tail h, ?_, ?_⟩
    · rw [X.hjtail s h]; simp
    · rw [X.hαtail s h.le, X.hβtail s h.le, X.α₁_tail h.le]; simp

lemma hasDerivAt_P {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) : HasDerivAt X.P (X.P₁ s) s := by
  obtain ⟨A₂, B₂, h2, h4, htw, -⟩ := X.second_off hs hsT
  have htw' : ((starRingEnd ℂ) (X.α s) * A₂ - (starRingEnd ℂ) (X.β s) * B₂).re =
      -(X.j s * (Complex.normSq (X.α s) - Complex.normSq (X.β s))) := by
    rw [htw, Complex.ofReal_re]; rfl
  exact hasDerivAt_Pgen (X.hα s hs.le) h2 (X.hasDerivAt_β' hs.le hsT) h4 htw'

lemma hasDerivAt_ρ {s : ℝ} (hs : 0 ≤ s) (hsT : s ≠ X.T) : HasDerivAt X.ρ (2 * X.P s) s := by
  have h1 := (Picone.hasDerivAt_normSq (X.hα s hs)).sub
    (Picone.hasDerivAt_normSq (X.hasDerivAt_β' hs hsT))
  have e : 2 * X.P s = 2 * ((starRingEnd ℂ) (X.α s) * X.α₁ s).re -
      2 * ((starRingEnd ℂ) (X.β s) * X.β₁ s).re := by
    unfold P; rw [Complex.sub_re]; ring
  rw [e]
  exact h1

lemma hasDerivAt_r {s : ℝ} (hs : 0 ≤ s) (hsT : s ≠ X.T) : HasDerivAt X.r (X.r₁ s) s := by
  have h := (X.hasDerivAt_ρ hs hsT).sqrt (X.ρ_pos hs).ne'
  unfold r₁ r
  convert h using 1
  field_simp

lemma hasDerivAt_r₁ {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) : HasDerivAt X.r₁ (X.r₂ s) s :=
  (X.hasDerivAt_P hs hsT).div (X.hasDerivAt_r hs.le hsT) (X.r_pos hs.le).ne'

/-- The polynomial identity behind `σ = |μ'|/ϖ`:
`|ᾱα' - β̄β'|² - (|α'|² - |β'|²)(|α|² - |β|²) = |β'α - βα'|²`. -/
lemma key_shear (α α₁ β β₁ : ℂ) :
    Complex.normSq ((starRingEnd ℂ) α * α₁ - (starRingEnd ℂ) β * β₁) -
      (Complex.normSq α₁ - Complex.normSq β₁) * (Complex.normSq α - Complex.normSq β) =
      Complex.normSq (β₁ * α - β * α₁) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **The focusing identity** `r'' = -(σ² + j) r` (`eq:focus`), with the shear `σ = |μ'|/ϖ` of
`eq:slots`, wherever `E'E⁻¹` is symmetric. -/
theorem focus_identity {s : ℝ} (hs : 0 ≤ s)
    (him : ((starRingEnd ℂ) (X.α s) * X.α₁ s - (starRingEnd ℂ) (X.β s) * X.β₁ s).im = 0) :
    X.r₂ s = (-X.σ2 s - X.j s) * X.r s := by
  have hr := X.r_pos hs
  have hr2 := X.r_sq hs
  have hα : 0 < Complex.normSq (X.α s) := Complex.normSq_pos.2 (X.α_ne hs)
  have hρ := X.ρ_pos hs
  set Z := (starRingEnd ℂ) (X.α s) * X.α₁ s - (starRingEnd ℂ) (X.β s) * X.β₁ s with hZ
  have hP2 : X.P s ^ 2 = Complex.normSq Z := by
    unfold P; rw [← hZ, Complex.normSq_apply, him]; ring
  have hkey := key_shear (X.α s) (X.α₁ s) (X.β s) (X.β₁ s)
  rw [← hZ] at hkey
  have hσ : X.σ2 s * X.ρ s ^ 2 = Complex.normSq (X.β₁ s * X.α s - X.β s * X.α₁ s) := by
    unfold σ2 μ₁
    rw [X.ϖ_eq hs, Complex.normSq_div, map_pow]
    field_simp
  have hmain : X.P₁ s * X.ρ s - X.P s ^ 2 + (X.σ2 s + X.j s) * X.ρ s ^ 2 = 0 := by
    unfold P₁; rw [hP2]; unfold ρ at *; linear_combination hσ - hkey
  unfold r₂ r₁
  rw [div_eq_iff (by positivity)]
  have e : X.P₁ s * X.r s - X.P s * (X.P s / X.r s) - (-X.σ2 s - X.j s) * X.r s * X.r s ^ 2 =
      (X.P₁ s * X.r s ^ 2 - X.P s ^ 2 + (X.σ2 s + X.j s) * (X.r s ^ 2) ^ 2) / X.r s := by
    field_simp; ring
  rw [← sub_eq_zero, e, hr2, hmain, zero_div]

lemma focus_off {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) :
    X.r₂ s = (-X.σ2 s - X.j s) * X.r s := by
  obtain ⟨-, -, -, -, -, him⟩ := X.second_off hs hsT
  exact X.focus_identity hs.le him

/-- **The first slot identity `A₀ = μ̄ B₀ - j ϖ α`** (`eq:slots`) on the inner branch. -/
theorem slots {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    X.α₂ s - (starRingEnd ℂ) (X.μ s) * X.β₂ s = -(((X.j s * X.ϖ s : ℝ)) : ℂ) * X.α s := by
  have hs0 : 0 ≤ s := hs.1.le
  have hα := X.α_ne hs0
  have hαc : (starRingEnd ℂ) (X.α s) ≠ 0 := (map_ne_zero _).2 hα
  have hβμ : X.β s = X.μ s * X.α s := by unfold μ; field_simp
  have htw := X.htwist s hs
  rw [hβμ, map_mul] at htw
  apply mul_left_cancel₀ hαc
  have hρ : ((X.ρ s : ℝ) : ℂ) = X.ϖ s * ((starRingEnd ℂ) (X.α s) * X.α s) := by
    rw [X.ρ_eq_ϖ hs0, ← Complex.normSq_eq_conj_mul_self]; push_cast; ring
  have hρ' : Complex.normSq (X.α s) - Complex.normSq (X.μ s * X.α s) = X.ρ s := by
    unfold ρ; rw [← hβμ]
  rw [hρ'] at htw
  calc (starRingEnd ℂ) (X.α s) * (X.α₂ s - (starRingEnd ℂ) (X.μ s) * X.β₂ s)
      = (starRingEnd ℂ) (X.α s) * X.α₂ s -
          (starRingEnd ℂ) (X.μ s) * (starRingEnd ℂ) (X.α s) * X.β₂ s := by ring
    _ = ((-(X.j s * X.ρ s) : ℝ) : ℂ) := htw
    _ = (starRingEnd ℂ) (X.α s) * (-(((X.j s * X.ϖ s : ℝ)) : ℂ) * X.α s) := by
        push_cast; rw [hρ]; ring

/-! ### `eq:moment` with the break atom, and the mean flux -/

/-- The harmonic ramp `H₀ = g l/L = s²/(s+a)` at zero impact (`eq:ramp`). -/
def H0 (a s : ℝ) : ℝ := s ^ 2 / (s + a)
/-- `H₀' = (s² + 2as)/(s+a)²`. -/
def H0d (a s : ℝ) : ℝ := (s ^ 2 + 2 * a * s) / (s + a) ^ 2

lemma hasDerivAt_H0 (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (H0 a) (H0d a s) s := by
  have hsa : s + a ≠ 0 := by linarith
  have := (hasDerivAt_pow 2 s).div ((hasDerivAt_id' s).add_const a) hsa
  unfold H0 H0d
  convert this using 1
  field_simp
  ring

/-- `H₀'' = 2a k_a`, i.e. `(gl)''/L = 𝒦/L` at zero impact. -/
lemma hasDerivAt_H0d (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (H0d a) (2 * a * kz a s) s := by
  have hsa : s + a ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * a * t) (2 * s + 2 * a) s := by
    have := (hasDerivAt_pow 2 s).add ((hasDerivAt_id' s).const_mul (2 * a))
    convert this using 1; simp
  have h3 : HasDerivAt (fun t => (t + a) ^ 2) (2 * (s + a)) s := by
    have := ((hasDerivAt_id' s).add_const a).fun_pow 2
    convert this using 1; ring
  have := h1.div h3 (pow_ne_zero 2 hsa)
  unfold H0d kz
  convert this using 1
  field_simp
  ring

lemma continuousOn_H0 (ha : 0 < a) : ContinuousOn (H0 a) (Ici 0) := fun _ hs =>
  (hasDerivAt_H0 ha hs).continuousAt.continuousWithinAt

lemma continuousOn_H0d (ha : 0 < a) : ContinuousOn (H0d a) (Ici 0) := fun _ hs =>
  (hasDerivAt_H0d ha hs).continuousAt.continuousWithinAt

/-- `∫_T^∞ k_a (s + u) = (u + a - H₀'(T)(T + u) + H₀(T))/(2a)`, from
`(H₀'(s + u) - H₀)' = H₀''(s + u)` and `H₀'(s + u) - H₀ → u + a`. -/
lemma integral_tail_kα (ha : 0 < a) :
    ∫ s in Ioi X.T, (kz a s : ℂ) * X.α s =
      (((X.u + a - H0d a X.T * (X.T + X.u) + H0 a X.T) / (2 * a) : ℝ) : ℂ) := by
  have hT := X.hT
  set Φ : ℝ → ℝ := fun s => (H0d a s * (s + X.u) - H0 a s) / (2 * a) with hΦ
  have hd : ∀ s ∈ Ioi X.T, HasDerivAt Φ (kz a s * (s + X.u)) s := fun s hs => by
    have hs0 : 0 ≤ s := le_trans hT.le (le_of_lt hs)
    have := ((((hasDerivAt_H0d ha hs0).mul ((hasDerivAt_id' s).add_const X.u)).sub
      (hasDerivAt_H0 ha hs0)).div_const (2 * a))
    convert this using 1
    field_simp
    ring
  have hlim : Tendsto Φ atTop (𝓝 ((X.u + a) / (2 * a))) := by
    have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero
    have h1 := ((((hinv.const_mul (2 * a * X.u)).const_add (X.u + a)).div
      (((hinv.const_mul a).const_add 1).pow 2) (by norm_num)).div_const (2 * a))
    simp only [mul_zero, add_zero, one_pow, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have : s + a ≠ 0 := by linarith
    simp only [hΦ, H0, H0d, Pi.div_apply]
    field_simp
    ring
  have hc : ContinuousWithinAt Φ (Ici X.T) X.T :=
    (((((continuousOn_H0d ha).mul (continuousOn_id.add continuousOn_const)).sub
      (continuousOn_H0 ha)).div_const (2 * a)) X.T hT.le).mono (Ici_subset_Ici.2 hT.le)
  have hint : IntegrableOn (fun s => kz a s * (s + X.u)) (Ioi X.T) := by
    have h0 : IntegrableOn (fun s => ‖(kz a s : ℂ) * X.α s‖) (Ioi 0) := (X.integrableOn_kα ha).norm
    have h := h0.mono_set (Ioi_subset_Ioi hT.le)
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hs0 : 0 < s := lt_trans hT hs
    have hsu : 0 < s + X.u := by linarith [X.hTu, (le_of_lt hs : X.T ≤ s)]
    have hk : 0 < kz a s := by unfold kz; have : 0 < s + a := by linarith
                               positivity
    show ‖(kz a s : ℂ) * X.α s‖ = kz a s * (s + X.u)
    rw [X.hαtail s (le_of_lt hs), norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsu, abs_of_pos hk]
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint hlim
  have e : ∫ s in Ioi X.T, (kz a s : ℂ) * X.α s =
      ((∫ s in Ioi X.T, kz a s * (s + X.u) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [X.hαtail s (le_of_lt hs)]; push_cast; ring
  rw [e, hFTC]
  congr 1
  simp only [hΦ]
  field_simp
  ring

lemma Tα_split (ha : 0 < a) :
    X.Tα a = (∫ s in (0:ℝ)..X.T, (kz a s : ℂ) * X.α s) + ∫ s in Ioi X.T, (kz a s : ℂ) * X.α s :=
  (intervalIntegral.integral_interval_add_Ioi (X.integrableOn_kα ha)
    ((X.integrableOn_kα ha).mono_set (Ioi_subset_Ioi X.hT.le))).symm

/-- **`eq:moment`, conformal component.** `∫_0^∞ H₀ α'' = (𝒯⁺ - 1)/L + c - A_∞⁺` with `L = 1/(2a)`,
`c = a` and `A_∞⁺ = u`. Since `α` is `C¹` at the break (`[E']⁺ = S⁺ E(T) = 0`) there is no atom,
and `α'' = 0` on the tail. -/
theorem moment_alpha (ha : 0 < a)
    (hint : IntervalIntegrable (fun s => (H0 a s : ℂ) * X.α₂ s) volume 0 X.T) :
    ∫ s in (0:ℝ)..X.T, (H0 a s : ℂ) * X.α₂ s = 2 * a * (X.Tα a - 1) + ((a - X.u : ℝ) : ℂ) := by
  have hT := X.hT
  have hk0 := intervalIntegrable_kx ha X.continuousOn_α hT.le
  have hk : IntervalIntegrable (fun s => ((2 * a * kz a s : ℝ) : ℂ) * X.α s) volume 0 X.T := by
    refine (hk0.const_mul ((2 * a : ℝ) : ℂ)).congr ?_
    intro s _; push_cast; ring
  have hc : ContinuousOn (fun s => (H0 a s : ℂ) * X.α₁ s - (H0d a s : ℂ) * X.α s) (Icc 0 X.T) :=
    (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_H0 ha)).mul X.hα₁c).sub
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_H0d ha)).mul
        X.continuousOn_α)).mono Icc_subset_Ici_self
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun s => (H0 a s : ℂ) * X.α₂ s - ((2 * a * kz a s : ℝ) : ℂ) * X.α s) hT.le hc
    (fun s hs => by
      have h := ((hasDerivAt_H0 ha hs.1.le).ofReal_comp.mul (X.hα₂ s hs)).sub
        ((hasDerivAt_H0d ha hs.1.le).ofReal_comp.mul (X.hα s hs.1.le))
      convert h using 1
      ring) (hint.sub hk)
  rw [intervalIntegral.integral_sub hint hk] at hFTC
  have hk2 : ∫ s in (0:ℝ)..X.T, ((2 * a * kz a s : ℝ) : ℂ) * X.α s =
      ((2 * a : ℝ) : ℂ) * ∫ s in (0:ℝ)..X.T, (kz a s : ℂ) * X.α s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    push_cast; ring
  have hsplit := X.Tα_split ha
  rw [X.integral_tail_kα ha] at hsplit
  rw [hk2, X.α₁_tail le_rfl, X.α_T] at hFTC
  have h00 : H0 a 0 = 0 := by simp [H0]
  have h0d : H0d a 0 = 0 := by simp [H0d]
  rw [h00, h0d] at hFTC
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hI : ∫ s in (0:ℝ)..X.T, (kz a s : ℂ) * X.α s = X.Tα a -
      (((X.u + a - H0d a X.T * (X.T + X.u) + H0 a X.T) / (2 * a) : ℝ) : ℂ) := by
    rw [hsplit]; ring
  rw [hI] at hFTC
  push_cast at hFTC ⊢
  field_simp at hFTC ⊢
  linear_combination hFTC

/-- **`eq:moment`, shear component, with the break atom.** The atom `H₀(T)[E'](T)` of `𝒥E` at the
break pairs with the continuous `H₀`: `∫_0^T H₀ β'' + H₀(T)[β'](T) = 𝒯⁻/L + (c Id - A_∞)⁻ = 2a 𝒯⁻`,
where `[β'](T) = 0 - β'(T⁻)`. The interior boundary terms at `T` cancel the atom identically. -/
theorem moment_beta (ha : 0 < a)
    (hint : IntervalIntegrable (fun s => (H0 a s : ℂ) * X.β₂ s) volume 0 X.T) :
    (∫ s in (0:ℝ)..X.T, (H0 a s : ℂ) * X.β₂ s) + (H0 a X.T : ℂ) * (0 - X.β₁ X.T) =
      2 * a * X.Tβ a := by
  have hT := X.hT
  have hk0 := intervalIntegrable_kx ha X.continuousOn_β hT.le
  have hk : IntervalIntegrable (fun s => ((2 * a * kz a s : ℝ) : ℂ) * X.β s) volume 0 X.T := by
    refine (hk0.const_mul ((2 * a : ℝ) : ℂ)).congr ?_
    intro s _; push_cast; ring
  have hc : ContinuousOn (fun s => (H0 a s : ℂ) * X.β₁ s - (H0d a s : ℂ) * X.β s) (Icc 0 X.T) :=
    (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_H0 ha)).mono
      Icc_subset_Ici_self).mul X.hβ₁c).sub
      (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_H0d ha)).mono
        Icc_subset_Ici_self).mul X.hβc)
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun s => (H0 a s : ℂ) * X.β₂ s - ((2 * a * kz a s : ℝ) : ℂ) * X.β s) hT.le hc
    (fun s hs => by
      have h := ((hasDerivAt_H0 ha hs.1.le).ofReal_comp.mul (X.hβ₂ s hs)).sub
        ((hasDerivAt_H0d ha hs.1.le).ofReal_comp.mul (X.hβ s ⟨hs.1.le, hs.2⟩))
      convert h using 1
      ring) (hint.sub hk)
  rw [intervalIntegral.integral_sub hint hk] at hFTC
  have hk2 : ∫ s in (0:ℝ)..X.T, ((2 * a * kz a s : ℝ) : ℂ) * X.β s =
      ((2 * a : ℝ) : ℂ) * ∫ s in (0:ℝ)..X.T, (kz a s : ℂ) * X.β s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    push_cast; ring
  have hI : ∫ s in (0:ℝ)..X.T, (kz a s : ℂ) * X.β s = X.Tβ a := X.Imom_β_tail ha le_rfl
  have h00 : H0 a 0 = 0 := by simp [H0]
  have h0d : H0d a 0 = 0 := by simp [H0d]
  rw [hk2, hI, X.β_T, h00, h0d] at hFTC
  push_cast at hFTC ⊢
  linear_combination hFTC

/-- **The mean flux** `lim (g²/f)(v̂/g)' = H⁺ + u - c = u - a` at zero impact (`v̂/g = q_α`,
`(g²/f)(v̂/g)' = -Ψ_α`). -/
theorem tendsto_mean_flux :
    Tendsto (fun s => -X.Ψα a s) atTop (𝓝 ((X.u - a : ℝ) : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop X.T] with s hs
  rw [X.Ψα_tail hs]; push_cast; ring

/-! ### The test fields and `eq:crossG` -/

/-- The fitted test field `v̂ = g q_α`: `v̂ = v + ζ H₀` with `ζ = 𝒯⁺ - 1`, `v = (-𝒜)⁻¹ A₀`. -/
def vhat (a s : ℝ) : ℂ := ((s + a : ℝ) : ℂ) * X.qα a s

/-- `w_m = (μ v̂/g)' = μ' q_α + μ q_α'`. -/
def wm (a s : ℝ) : ℂ := X.μ₁ s * X.qα a s + X.μ s * (-((κ a s : ℂ) * X.Ψα a s))

/-- `w_z = (z/g)' = -(f/g²)(Ψ_β + 2a 𝒯⁻)` for the Dirichlet solution `z = (-𝒜)⁻¹ B₀`
(`z/g = q_β - 𝒯⁻ l/L`, the quotient of the primitive `V = f E - g I_E + C g l`). -/
def wz (a s : ℝ) : ℂ := -((κ a s : ℂ) * (X.Ψβ a s + 2 * a * X.Tβ a))

/-- `(g²/f) Re((μv̂/g)'̄ (z/g)')`, the integrand of `Re 𝒬(μv̂, z)`. -/
def QMZ (a s : ℝ) : ℝ := Wg a s * ((starRingEnd ℂ) (X.wm a s) * X.wz a s).re
/-- `(g²/f)|(μv̂/g)'|²`, the integrand of `𝒬(μv̂)`. -/
def QM (a s : ℝ) : ℝ := Wg a s * Complex.normSq (X.wm a s)
/-- `j ϖ Re(v̂̄ α)`, the integrand of `Re ∫ j v̂̄ ϖ α`. -/
def jx (a s : ℝ) : ℝ := X.j s * X.ϖ s * ((starRingEnd ℂ) (X.vhat a s) * X.α s).re

/-- The flux potential `Re(q̄_α · (g²/f)(v̂/g)')`. -/
def Φ1 (a s : ℝ) : ℝ := -((starRingEnd ℂ) (X.qα a s) * X.Ψα a s).re
/-- The flux potential `Re((μq_α)̄ · (g²/f)(z/g)')`. -/
def Φ2 (a s : ℝ) : ℝ :=
  -((starRingEnd ℂ) (X.μ s * X.qα a s) * (X.Ψβ a s + 2 * a * X.Tβ a)).re

lemma hasDerivAt_Ψα_gen {A₂ : ℂ} {s : ℝ} (hs : 0 ≤ s) (h2 : HasDerivAt X.α₁ A₂ s) :
    HasDerivAt (X.Ψα a) (((s + a : ℝ) : ℂ) * A₂) s := by
  have h := ((hasDerivAt_tail_lin a s).mul h2).sub (X.hα s hs)
  show HasDerivAt (fun t => ((t + a : ℝ) : ℂ) * X.α₁ t - X.α t) _ s
  convert h using 1
  ring

lemma hasDerivAt_Ψβ_in {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    HasDerivAt (X.Ψβ a) (((s + a : ℝ) : ℂ) * X.β₂ s) s := by
  have h := ((hasDerivAt_tail_lin a s).mul (X.hβ₂ s hs)).sub (X.hβ s ⟨hs.1.le, hs.2⟩)
  show HasDerivAt (fun t => ((t + a : ℝ) : ℂ) * X.β₁ t - X.β t) _ s
  convert h using 1
  ring

lemma hasDerivAt_Φ1 (ha : 0 < a) {A₂ : ℂ} {s : ℝ} (hs : 0 < s) (h2 : HasDerivAt X.α₁ A₂ s) :
    HasDerivAt (X.Φ1 a) (X.QA a s - ((starRingEnd ℂ) (X.vhat a s) * A₂).re) s := by
  have h := (hasDerivAt_re ((hasDerivAt_conj (X.hasDerivAt_qα ha hs)).mul
    (X.hasDerivAt_Ψα_gen (a := a) hs.le h2))).neg
  show HasDerivAt (fun t => -((starRingEnd ℂ) (X.qα a t) * X.Ψα a t).re) _ s
  convert h using 1
  unfold QA vhat
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, map_neg, map_mul, Complex.conj_ofReal]
  ring

lemma QMZ_eq (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    X.QMZ a s = -((starRingEnd ℂ) (X.wm a s) * (X.Ψβ a s + 2 * a * X.Tβ a)).re := by
  have h := Wg_mul_κ ha hs
  unfold QMZ wz
  rw [show (starRingEnd ℂ) (X.wm a s) * -((κ a s : ℂ) * (X.Ψβ a s + 2 * a * X.Tβ a)) =
    -((κ a s : ℂ) * ((starRingEnd ℂ) (X.wm a s) * (X.Ψβ a s + 2 * a * X.Tβ a))) by ring,
    Complex.neg_re, Complex.re_ofReal_mul]
  calc Wg a s * -(κ a s * ((starRingEnd ℂ) (X.wm a s) * (X.Ψβ a s + 2 * a * X.Tβ a)).re)
      = -(Wg a s * κ a s) * ((starRingEnd ℂ) (X.wm a s) * (X.Ψβ a s + 2 * a * X.Tβ a)).re := by
        ring
    _ = _ := by rw [h]; ring

lemma hasDerivAt_μq (ha : 0 < a) {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) :
    HasDerivAt (fun t => X.μ t * X.qα a t) (X.wm a s) s :=
  (X.hasDerivAt_μ hs.le hsT).mul (X.hasDerivAt_qα ha hs)

lemma hasDerivAt_Φ2 (ha : 0 < a) {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    HasDerivAt (X.Φ2 a)
      (X.QMZ a s - ((starRingEnd ℂ) (X.μ s * X.vhat a s) * X.β₂ s).re) s := by
  have h := (hasDerivAt_re ((hasDerivAt_conj (X.hasDerivAt_μq ha hs.1 hs.2.ne)).mul
    ((X.hasDerivAt_Ψβ_in (a := a) hs).add_const (2 * a * X.Tβ a)))).neg
  show HasDerivAt (fun t => -((starRingEnd ℂ) (X.μ t * X.qα a t) *
    (X.Ψβ a t + 2 * a * X.Tβ a)).re) _ s
  convert h using 1
  rw [X.QMZ_eq ha hs.1]
  unfold vhat
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, map_mul,
    Complex.conj_ofReal]
  ring

/-- On the inner branch, `(Φ₁ - Φ₂)' = 𝒬-density(v̂) - Re 𝒬-density(μv̂, z) + j ϖ Re(v̂̄ α)`, by the
slot identity `α'' = μ̄ β'' - j ϖ α` (`eq:slots`). -/
lemma hasDerivAt_Φ12 (ha : 0 < a) {s : ℝ} (hs : s ∈ Ioo 0 X.T) :
    HasDerivAt (fun t => X.Φ1 a t - X.Φ2 a t) (X.QA a s - X.QMZ a s + X.jx a s) s := by
  have h := (X.hasDerivAt_Φ1 ha hs.1 (X.hα₂ s hs)).sub (X.hasDerivAt_Φ2 ha hs)
  convert h using 1
  have hsl := X.slots hs
  have hα2 : X.α₂ s = (starRingEnd ℂ) (X.μ s) * X.β₂ s - ((X.j s * X.ϖ s : ℝ) : ℂ) * X.α s := by
    linear_combination hsl
  rw [hα2]
  unfold jx
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, map_mul, Complex.sub_im]
  ring

/-! ### Bounds and integrability of the cross terms -/

lemma norm_μ_le {s : ℝ} (hs : 0 ≤ s) : ‖X.μ s‖ ≤ 1 := by
  have h := X.normSq_μ_lt hs
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (X.μ s)]

lemma exists_bound_μ₁ : ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 X.T, ‖X.μ₁ s‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn X.continuousOn_μ₁
  exact ⟨max M 0, le_max_right _ _, fun s hs => le_trans (hM s hs) (le_max_left _ _)⟩

lemma exists_bound_wm (ha : 0 < a) : ∃ K, 0 ≤ K ∧ ∀ s ∈ Ioc 0 X.T, ‖X.wm a s‖ ≤ K * s := by
  obtain ⟨M, hM0, hM⟩ := X.exists_bound_μ₁
  obtain ⟨C, hC0, hC⟩ := X.exists_bound_qα ha
  obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψα (a := a)
  refine ⟨M * C * X.T + B / a ^ 3, by have := X.hT; positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := hs.1
  unfold wm
  calc ‖X.μ₁ s * X.qα a s + X.μ s * -((κ a s : ℂ) * X.Ψα a s)‖
      ≤ ‖X.μ₁ s‖ * ‖X.qα a s‖ + ‖X.μ s‖ * (κ a s * ‖X.Ψα a s‖) := by
        refine le_trans (norm_add_le _ _) (le_of_eq ?_)
        rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (κ_nonneg ha hs0.le)]
    _ ≤ M * (C * s ^ 2) + 1 * (s / a ^ 3 * B) := by
        have e1 := hM s (Ioc_subset_Icc_self hs)
        have e2 := hC s hs0.le
        have e3 := X.norm_μ_le hs0.le
        have e4 := κ_le_s ha hs0.le
        have e5 := hB s hs0.le
        have e6 : 0 ≤ κ a s := κ_nonneg ha hs0.le
        have e7 : 0 ≤ s / a ^ 3 := div_nonneg hs0.le (by positivity)
        exact add_le_add (mul_le_mul e1 e2 (norm_nonneg _) hM0)
          (mul_le_mul e3 (mul_le_mul e4 e5 (norm_nonneg _) e7)
            (mul_nonneg e6 (norm_nonneg _)) zero_le_one)
    _ ≤ (M * C * X.T + B / a ^ 3) * s := by
        have : s ^ 2 ≤ X.T * s := by nlinarith [hs.2]
        have h1 : M * (C * s ^ 2) ≤ M * C * X.T * s := by
          have := mul_le_mul_of_nonneg_left this (mul_nonneg hM0 hC0)
          nlinarith
        have h2 : 1 * (s / a ^ 3 * B) = B / a ^ 3 * s := by ring
        nlinarith

lemma exists_bound_wz (ha : 0 < a) : ∃ K, 0 ≤ K ∧ ∀ s, 0 ≤ s → ‖X.wz a s‖ ≤ K * s := by
  obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψβ (a := a)
  refine ⟨(B + ‖2 * a * X.Tβ a‖) / a ^ 3, by positivity, fun s hs => ?_⟩
  unfold wz
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (κ_nonneg ha hs)]
  calc κ a s * ‖X.Ψβ a s + 2 * a * X.Tβ a‖ ≤ s / a ^ 3 * (B + ‖2 * a * X.Tβ a‖) :=
        mul_le_mul (κ_le_s ha hs) (le_trans (norm_add_le _ _) (by linarith [hB s hs]))
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma continuousOn_wm (ha : 0 < a) : ContinuousOn (X.wm a) (Icc 0 X.T) :=
  (X.continuousOn_μ₁.mul (X.continuousOn_qα ha X.hT.le)).add
    ((X.continuousOn_μ.mono Icc_subset_Ici_self).mul
      (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_κ ha)).mul
        X.continuousOn_Ψα).neg.mono Icc_subset_Ici_self))

lemma continuousOn_wz (ha : 0 < a) : ContinuousOn (X.wz a) (Icc 0 X.T) :=
  (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_κ ha)).mono Icc_subset_Ici_self).mul
    (X.continuousOn_Ψβ.add continuousOn_const)).neg

lemma wm_tail {s : ℝ} (hs : X.T < s) : X.wm a s = 0 := by
  unfold wm; rw [X.μ₁_tail hs, X.μ_tail hs.le]; simp

lemma integrableOn_QMZ (ha : 0 < a) : IntegrableOn (X.QMZ a) (Ioi 0) := by
  obtain ⟨K₁, hK₁, h1⟩ := X.exists_bound_wm ha
  obtain ⟨K₂, hK₂, h2⟩ := X.exists_bound_wz ha
  have hT := X.hT
  refine PerRayDerivations.integrableOn_Ioi_of_Ioc hT.le ?_
    (M := (X.T + a) ^ 3 * K₁ * K₂ * X.T) ?_ fun s hs => by simp [QMZ, X.wm_tail hs]
  · exact ((continuousOn_Wg ha).mono Ioc_subset_Ioi_self).mul
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn ((X.continuousOn_wm ha).mono
          Ioc_subset_Icc_self)).mul ((X.continuousOn_wz ha).mono Ioc_subset_Icc_self)))
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsa : 0 < s + a := by linarith
    unfold QMZ
    rw [Wg_eq ha hs0, abs_mul, abs_of_pos (by positivity)]
    have hre : |((starRingEnd ℂ) (X.wm a s) * X.wz a s).re| ≤ K₁ * s * (K₂ * s) := by
      refine le_trans (Complex.abs_re_le_norm _) ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (h1 s hs) (h2 s hs0.le) (norm_nonneg _) (by positivity)
    calc (s + a) ^ 3 / s * |((starRingEnd ℂ) (X.wm a s) * X.wz a s).re|
        ≤ (s + a) ^ 3 / s * (K₁ * s * (K₂ * s)) := mul_le_mul_of_nonneg_left hre (by positivity)
      _ = (s + a) ^ 3 * K₁ * K₂ * s := by field_simp
      _ ≤ (X.T + a) ^ 3 * K₁ * K₂ * X.T := by
          have : (s + a) ^ 3 ≤ (X.T + a) ^ 3 := pow_le_pow_left₀ hsa.le (by linarith [hs.2]) 3
          have h3 : (s + a) ^ 3 * K₁ * K₂ ≤ (X.T + a) ^ 3 * K₁ * K₂ := by
            have := mul_le_mul_of_nonneg_right this (mul_nonneg hK₁ hK₂)
            nlinarith
          exact mul_le_mul h3 hs.2 hs0.le (by positivity)

lemma integrableOn_QM (ha : 0 < a) : IntegrableOn (X.QM a) (Ioi 0) := by
  obtain ⟨K₁, hK₁, h1⟩ := X.exists_bound_wm ha
  have hT := X.hT
  refine PerRayDerivations.integrableOn_Ioi_of_Ioc hT.le ?_
    (M := (X.T + a) ^ 3 * K₁ ^ 2 * X.T) ?_ fun s hs => by simp [QM, X.wm_tail hs]
  · exact ((continuousOn_Wg ha).mono Ioc_subset_Ioi_self).mul
      (Complex.continuous_normSq.comp_continuousOn ((X.continuousOn_wm ha).mono
        Ioc_subset_Icc_self))
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsa : 0 < s + a := by linarith
    unfold QM
    rw [Wg_eq ha hs0, abs_mul, abs_of_pos (by positivity),
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    have h2 : ‖X.wm a s‖ ^ 2 ≤ (K₁ * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1 s hs) 2
    calc (s + a) ^ 3 / s * ‖X.wm a s‖ ^ 2 ≤ (s + a) ^ 3 / s * (K₁ * s) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (s + a) ^ 3 * K₁ ^ 2 * s := by field_simp
      _ ≤ (X.T + a) ^ 3 * K₁ ^ 2 * X.T := by
          have : (s + a) ^ 3 ≤ (X.T + a) ^ 3 := pow_le_pow_left₀ hsa.le (by linarith [hs.2]) 3
          have h3 : (s + a) ^ 3 * K₁ ^ 2 ≤ (X.T + a) ^ 3 * K₁ ^ 2 :=
            mul_le_mul_of_nonneg_right this (sq_nonneg _)
          exact mul_le_mul h3 hs.2 hs0.le (by positivity)

lemma continuousOn_vhat (ha : 0 < a) {S : ℝ} (hS : 0 ≤ S) : ContinuousOn (X.vhat a) (Icc 0 S) :=
  (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.add continuousOn_const)).mul
    (X.continuousOn_qα ha hS)

lemma continuousOn_jx (ha : 0 < a) : ContinuousOn (X.jx a) (Icc 0 X.T) :=
  (X.hjc.mul (X.continuousOn_ϖ.mono Icc_subset_Ici_self)).mul
    (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (X.continuousOn_vhat ha X.hT.le)).mul
        (X.continuousOn_α.mono Icc_subset_Ici_self)))

lemma integrableOn_jx (ha : 0 < a) : IntegrableOn (X.jx a) (Ioi 0) :=
  integrableOn_Ioi_of_Icc X.hT.le (X.continuousOn_jx ha) fun s hs => by
    simp [jx, X.hjtail s hs]

/-- **`eq:crossG` on one ray, for a general sheared coframe.** Testing `-𝒜 v̂ = A₀` against `v̂`
and `-𝒜 z = B₀` (with its break atom) against `μv̂`, the slot identity `A₀ = μ̄B₀ - jϖα` gives
`Re 𝒬(μv̂, z) - Re ∫ j v̂̄ ϖ α - 𝒬(v̂) = -(u - a) Re ζ`, the boundary flux of the mean flux
`H⁺ + u - c = u - a`. The atom of `B₀` is paired with `μ(T) = 0`, so the break leaves no trace. -/
theorem cross_core (ha : 0 < a) :
    (∫ s in Ioi (0:ℝ), X.QMZ a s) - (∫ s in Ioi (0:ℝ), X.jx a s) - ∫ s in Ioi (0:ℝ), X.QA a s =
      (a - X.u) * (X.Tα a - 1).re := by
  have hT := X.hT
  -- the inner branch `[0, T]`
  have hc12 : ContinuousOn (fun t => X.Φ1 a t - X.Φ2 a t) (Icc 0 X.T) := by
    refine (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_conj.comp_continuousOn (X.continuousOn_qα ha hT.le)).mul
        (X.continuousOn_Ψα.mono Icc_subset_Ici_self))).neg.sub
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn ((X.continuousOn_μ.mono Icc_subset_Ici_self).mul
          (X.continuousOn_qα ha hT.le))).mul (X.continuousOn_Ψβ.add continuousOn_const))).neg
  have iA := intervalIntegrable_of_integrableOn (X.integrableOn_QA ha) le_rfl hT.le
  have iM := intervalIntegrable_of_integrableOn (X.integrableOn_QMZ ha) le_rfl hT.le
  have iJ := intervalIntegrable_of_integrableOn (X.integrableOn_jx ha) le_rfl hT.le
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hT.le hc12
    (fun s hs => X.hasDerivAt_Φ12 ha hs) ((iA.sub iM).add iJ)
  rw [intervalIntegral.integral_add (iA.sub iM) iJ, intervalIntegral.integral_sub iA iM] at hFTC
  have hΦ1_0 : X.Φ1 a 0 = 0 := by simp [Φ1, X.qα_zero]
  have hΦ2_0 : X.Φ2 a 0 = 0 := by simp [Φ2, X.qα_zero]
  have hΦ2_T : X.Φ2 a X.T = 0 := by simp [Φ2, X.μ_tail le_rfl]
  have hΦ1_eq : ∀ s, X.T ≤ s → X.Φ1 a s = (X.u - a) * (X.qα a s).re := fun s hs => by
    unfold Φ1; rw [X.Ψα_tail hs]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hΦ1_0, hΦ2_0, hΦ2_T, hΦ1_eq X.T le_rfl] at hFTC
  -- the tail `[T, ∞)`
  have hcT : ContinuousWithinAt (X.Φ1 a) (Ici X.T) X.T := by
    have h1 : ContinuousOn (X.Φ1 a) (Icc 0 (X.T + 1)) :=
      (Complex.continuous_re.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn (X.continuousOn_qα ha (by linarith))).mul
          (X.continuousOn_Ψα.mono Icc_subset_Ici_self))).neg
    have h2 := (h1.mono (Icc_subset_Icc hT.le le_rfl)) X.T ⟨le_rfl, by linarith⟩
    exact (continuousWithinAt_Icc_iff_Ici (by linarith)).1 h2
  have hdT : ∀ s ∈ Ioi X.T, HasDerivAt (X.Φ1 a) (X.QA a s) s := fun s hs => by
    have h := X.hasDerivAt_Φ1 ha (lt_trans hT hs) (X.hasDerivAt_α₁_tail hs)
    simpa using h
  have hlim : Tendsto (X.Φ1 a) atTop (𝓝 ((X.u - a) * (X.Tα a - 1).re)) := by
    have h := ((Complex.continuous_re.tendsto _).comp (X.tendsto_qα ha)).const_mul (X.u - a)
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop X.T] with s hs
    rw [hΦ1_eq s hs]; rfl
  have htail := integral_Ioi_of_hasDerivAt_of_tendsto hcT hdT
    ((X.integrableOn_QA ha).mono_set (Ioi_subset_Ioi hT.le)) hlim
  -- assemble
  have sA := intervalIntegral.integral_interval_add_Ioi (X.integrableOn_QA ha)
    ((X.integrableOn_QA ha).mono_set (Ioi_subset_Ioi hT.le))
  have sM := intervalIntegral.integral_interval_add_Ioi (X.integrableOn_QMZ ha)
    ((X.integrableOn_QMZ ha).mono_set (Ioi_subset_Ioi hT.le))
  have sJ := intervalIntegral.integral_interval_add_Ioi (X.integrableOn_jx ha)
    ((X.integrableOn_jx ha).mono_set (Ioi_subset_Ioi hT.le))
  have zM : ∫ s in Ioi X.T, X.QMZ a s = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)) fun s hs => by
      simp [QMZ, X.wm_tail hs]]
    simp
  have zJ : ∫ s in Ioi X.T, X.jx a s = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)) fun s hs => by
      simp [jx, X.hjtail s hs]]
    simp
  rw [← sA, ← sM, ← sJ, zM, zJ, htail, hΦ1_eq X.T le_rfl]
  linarith

/-! ### The improper two-piece Picone identity (`eq:far`) for a sheared coframe -/

section PiconeShear

open NullPenrose.Picone NullPenrose.PerRayDerivations

/-- `v̂' = q_α + g q_α'`. -/
def vhat' (a s : ℝ) : ℂ := X.qα a s + ((s + a : ℝ) : ℂ) * (-((κ a s : ℂ) * X.Ψα a s))

/-- The Picone test field `Y₀ = √ϖ v̂`. -/
def Yc (a s : ℝ) : ℂ := ((Real.sqrt (X.ϖ s) : ℝ) : ℂ) * X.vhat a s

/-- `Y₀' = √ϖ v̂' + (ϖ'/(2√ϖ)) v̂` with `ϖ' = -2 Re(μ̄μ')`. -/
def Yc' (a s : ℝ) : ℂ := ((Real.sqrt (X.ϖ s) : ℝ) : ℂ) * X.vhat' a s +
  ((-2 * ((starRingEnd ℂ) (X.μ s) * X.μ₁ s).re / (2 * Real.sqrt (X.ϖ s)) : ℝ) : ℂ) * X.vhat a s

/-- The Picone bulk with the matter term. -/
def bulkJ (a s : ℝ) : ℝ := bulk a 0 (R0 a) X.r X.r₁ X.j X.ωs (X.Yc a) (X.Yc' a) s
/-- The non-matter Picone bulk `(h₀²/f)|𝔇(Y₀/h₀)|² + (3/4)(f'/f)²|Y₀|²/f`. -/
def bulkNM (a s : ℝ) : ℝ := bulk a 0 (R0 a) X.r X.r₁ (fun _ => 0) X.ωs (X.Yc a) (X.Yc' a) s
/-- The Picone flux `δ|Y₀|²/f`. -/
def pflux (a s : ℝ) : ℝ := flux a 0 (R0 a) X.r X.r₁ (X.Yc a) s
/-- `j|Y₀|²/f`. -/
def PJ (a s : ℝ) : ℝ := X.j s * Complex.normSq (X.Yc a s) / (s / (s + a))

lemma hasDerivAt_vhat (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (X.vhat a) (X.vhat' a s) s := by
  have h := (hasDerivAt_tail_lin a s).mul (X.hasDerivAt_qα ha hs)
  show HasDerivAt (fun t => ((t + a : ℝ) : ℂ) * X.qα a t) _ s
  convert h using 1
  unfold vhat'; ring

lemma hasDerivAt_Yc (ha : 0 < a) {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) :
    HasDerivAt (X.Yc a) (X.Yc' a s) s :=
  hasDerivAt_Y0 (X.hasDerivAt_μ hs.le hsT) (X.hasDerivAt_vhat ha hs) (X.normSq_μ_lt hs.le)

/-- **The Picone integrand for a sheared coframe.** With `Y₀ = √ϖ v̂`, `ω = Im(μ̄μ')/ϖ` and
`σ² = |μ'|²/ϖ²`, the Picone left side is the difference of the densities of `𝒬(v̂)` and `𝒬(μv̂)`
(`picone_integrand_identity`). -/
lemma lhs_eq (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    lhs a 0 (R0 a) X.σ2 X.ωs (X.Yc a) (X.Yc' a) s = X.QA a s - X.QM a s := by
  have hsa : s + a ≠ 0 := by linarith
  have hϖ := X.ϖ_pos hs.le
  have hid := picone_integrand_identity (X.vhat a s) (X.vhat' a s) (X.μ s) (X.μ₁ s)
    (1 / (s + a)) (Real.sqrt (X.ϖ s)) (Real.sqrt_pos.2 hϖ) (by rw [Real.sq_sqrt hϖ.le]; rfl)
  unfold lhs Yc Yc' ωs σ2
  rw [G1_R0, G_R0, F_R0 ha hs.le]
  set S := Real.sqrt (X.ϖ s) with hSdef
  have hS2 : S ^ 2 = X.ϖ s := Real.sq_sqrt hϖ.le
  rw [← hS2, ← hid]
  have e3 : X.vhat' a s - ((1 / (s + a) : ℝ) : ℂ) * X.vhat a s =
      ((s + a : ℝ) : ℂ) * (-((κ a s : ℂ) * X.Ψα a s)) := by
    have : (s : ℂ) + (a : ℂ) ≠ 0 := by exact_mod_cast hsa
    unfold vhat' vhat; push_cast; field_simp; ring
  have e4 : X.μ₁ s * X.vhat a s + X.μ s * X.vhat' a s -
      ((1 / (s + a) : ℝ) : ℂ) * (X.μ s * X.vhat a s) = ((s + a : ℝ) : ℂ) * X.wm a s := by
    have : (s : ℂ) + (a : ℂ) ≠ 0 := by exact_mod_cast hsa
    unfold vhat' vhat wm; push_cast; field_simp; ring
  rw [e3, e4]
  unfold QA QM
  rw [Wg_eq ha hs, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal]
  unfold κ
  field_simp

lemma hasDerivAt_pflux (ha : 0 < a) {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) :
    HasDerivAt (X.pflux a) (X.QA a s - X.QM a s - X.bulkJ a s) s := by
  have h := picone_total_at (a := a) (d := 0) (R := R0 a) (r := X.r) (r₁ := X.r₁)
    (r₂ := X.r₂) (σ2 := X.σ2) (j := X.j) (ω := X.ωs) (Y := X.Yc a) (Y' := X.Yc' a)
    ha le_rfl (dc_pos ha) (R0_ge hs.le) (R0_deriv a s) (X.hasDerivAt_r hs.le hsT)
    (X.hasDerivAt_r₁ hs hsT) (F_R0_pos ha hs) (X.r_pos hs.le) (X.focus_off hs hsT)
    (X.hasDerivAt_Yc ha hs hsT)
  rw [X.lhs_eq ha hs] at h
  exact h

lemma bulkJ_eq (ha : 0 < a) {s : ℝ} (hs : 0 < s) : X.bulkJ a s = X.bulkNM a s + X.PJ a s := by
  unfold bulkJ bulkNM bulk PJ
  rw [F_R0 ha hs.le]
  ring

lemma bulkJ_nonneg (ha : 0 < a) {s : ℝ} (hs : 0 < s) : 0 ≤ X.bulkJ a s :=
  bulk_nonneg (F_R0_pos ha hs) (X.hj0 s)

lemma bulkNM_nonneg (ha : 0 < a) {s : ℝ} (hs : 0 < s) : 0 ≤ X.bulkNM a s :=
  bulk_nonneg (F_R0_pos ha hs) le_rfl

lemma pflux_zero (ha : 0 < a) : X.pflux a 0 = 0 := by
  unfold pflux flux
  have : F a (R0 a) 0 = 0 := by
    unfold F R0 f; rw [zero_add, div_self ha.ne', sub_self]
  rw [this, div_zero, zero_mul]

lemma continuousOn_vhat_Ioi (ha : 0 < a) : ContinuousOn (X.vhat a) (Ioi 0) := fun _ hs =>
  (X.hasDerivAt_vhat ha hs).continuousAt.continuousWithinAt

lemma continuousOn_Yc (ha : 0 < a) : ContinuousOn (X.Yc a) (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn (X.continuousOn_ϖ.mono Ioi_subset_Ici_self))).mul
    (X.continuousOn_vhat_Ioi ha)

lemma pflux_eq (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    X.pflux a s = (X.r₁ s / X.r s + a / (s + a) ^ 2 / (2 * (s / (s + a))) - 1 / (s + a)) /
      (s / (s + a)) * Complex.normSq (X.Yc a s) := by
  unfold pflux flux δ
  rw [F1_R0, F_R0 ha hs, G1_R0, G_R0]

lemma continuousOn_pflux (ha : 0 < a) : ContinuousOn (X.pflux a) (Ioi 0) := by
  have hc : ContinuousOn (fun s => (X.r₁ s / X.r s + a / (s + a) ^ 2 / (2 * (s / (s + a))) -
      1 / (s + a)) / (s / (s + a)) * Complex.normSq (X.Yc a s)) (Ioi 0) := by
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have hsa : 0 < s + a := by linarith
    have hF : ContinuousAt (fun t : ℝ => t / (t + a)) s :=
      continuousAt_id.div (continuousAt_id.add continuousAt_const) hsa.ne'
    have hF1 : ContinuousAt (fun t : ℝ => a / (t + a) ^ 2) s :=
      continuousAt_const.div (by fun_prop) (pow_pos hsa 2).ne'
    have hG : ContinuousAt (fun t : ℝ => 1 / (t + a)) s :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) hsa.ne'
    have hr := (X.continuousOn_r.mono Ioi_subset_Ici_self) s hs
    have hr₁ := (X.continuousOn_r₁.mono Ioi_subset_Ici_self) s hs
    have hY := Complex.continuous_normSq.continuousAt.comp_continuousWithinAt
      ((X.continuousOn_Yc ha) s hs)
    have hFs : 0 < s / (s + a) := div_pos hs0 hsa
    exact ((((hr₁.div hr (X.r_pos hs0.le).ne').add
      ((hF1.div (hF.const_mul 2) (by positivity)).continuousWithinAt)).sub
      hG.continuousWithinAt).div hF.continuousWithinAt hFs.ne').mul hY
  exact hc.congr fun s hs => X.pflux_eq ha (le_of_lt hs)

/-- The flux vanishes at the vertex: `δ = O(1/s)`, `Y₀ = O(s²)`, `f ≍ s`. -/
lemma tendsto_pflux_zero (ha : 0 < a) : Tendsto (X.pflux a) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (X.continuousOn_r₁.mono (Icc_subset_Ici_self : Icc (0:ℝ) 1 ⊆ Ici 0))
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩
    (X.continuousOn_r.mono (Icc_subset_Ici_self : Icc (0:ℝ) 1 ⊆ Ici 0))
  set m := X.r x
  have hm0 : 0 < m := X.r_pos hx.1
  obtain ⟨C, hC0, hC⟩ := X.exists_bound_qα ha
  have hB₁0 : 0 ≤ B₁ := le_trans (norm_nonneg _) (hB₁ 0 ⟨le_rfl, zero_le_one⟩)
  set K := max (max (B₁ / m + 1 / 2 + 1 / a) ((1 + a) ^ 2 * C ^ 2)) (1 + a) with hK
  have hK1 : 1 + a ≤ K := le_max_right _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by linarith) hK1
  refine flux_tendsto_zero (δf := δ a 0 (R0 a) X.r X.r₁) (Ff := F a (R0 a))
    (P := fun s => Complex.normSq (X.Yc a s)) hKpos one_pos ?_
    (fun s => Complex.normSq_nonneg _) ?_ ?_
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsa : 0 < s + a := by linarith
    unfold δ
    rw [F1_R0, F_R0 ha hs0.le, G1_R0, G_R0]
    have e1 : |X.r₁ s / X.r s| ≤ B₁ / m := by
      rw [abs_div, abs_of_pos (X.r_pos hs0.le)]
      have h1 := hB₁ s ⟨hs0.le, hs.2.le⟩
      rw [Real.norm_eq_abs] at h1
      exact div_le_div₀ hB₁0 h1 hm0 (hmin ⟨hs0.le, hs.2.le⟩)
    have e2 : a / (s + a) ^ 2 / (2 * (s / (s + a))) ≤ 1 / (2 * s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : a * (s + a) ≤ (s + a) ^ 2 := by nlinarith
      field_simp
      nlinarith
    have e2' : 0 ≤ a / (s + a) ^ 2 / (2 * (s / (s + a))) := by positivity
    have e3 : 1 / (s + a) ≤ 1 / a := one_div_le_one_div_of_le ha (by linarith)
    calc |X.r₁ s / X.r s + a / (s + a) ^ 2 / (2 * (s / (s + a))) - 1 / (s + a)|
        ≤ |X.r₁ s / X.r s| + |a / (s + a) ^ 2 / (2 * (s / (s + a)))| + |1 / (s + a)| :=
          le_trans (abs_sub _ _) (add_le_add_left (abs_add_le _ _) _)
      _ ≤ B₁ / m + 1 / (2 * s) + 1 / a := by
          rw [abs_of_nonneg e2', abs_of_pos (by positivity : (0:ℝ) < 1 / (s + a))]
          linarith
      _ ≤ (B₁ / m + 1 / 2 + 1 / a) / s := by
          rw [le_div_iff₀ hs0]
          have : 1 / (2 * s) * s = 1 / 2 := by field_simp
          nlinarith [div_nonneg hB₁0 hm0.le, one_div_pos.2 ha, hs.2]
      _ ≤ K / s := div_le_div_of_nonneg_right
          (le_trans (le_max_left _ _) (le_max_left _ _)) hs0.le
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsa : 0 < s + a := by linarith
    have hϖ1 := X.ϖ_le_one s
    have hϖ0 := (X.ϖ_pos hs0.le).le
    simp only [Yc, vhat, Complex.normSq_mul, Complex.normSq_ofReal]
    rw [Real.mul_self_sqrt hϖ0, Complex.normSq_eq_norm_sq]
    have hq := hC s hs0.le
    have hq2 : ‖X.qα a s‖ ^ 2 ≤ (C * s ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    have hsa2 : (s + a) * (s + a) ≤ (1 + a) ^ 2 := by nlinarith [hs.2]
    calc X.ϖ s * ((s + a) * (s + a) * ‖X.qα a s‖ ^ 2)
        ≤ 1 * ((1 + a) ^ 2 * (C * s ^ 2) ^ 2) :=
          mul_le_mul hϖ1 (mul_le_mul hsa2 hq2 (sq_nonneg _) (by positivity))
            (by positivity) zero_le_one
      _ = (1 + a) ^ 2 * C ^ 2 * s ^ 4 := by ring
      _ ≤ K * s ^ 4 := mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_left _ _)) (by positivity)
  · intro s hs
    have hs0 : 0 < s := hs.1
    rw [F_R0 ha hs0.le]
    exact div_le_div_of_nonneg_left hs0.le (by linarith) (by linarith [hs.2])

/-- **`eq:far` at infinity.** On the tail `Y₀ = v̂`, `r = s + u`, and
`δ|Y₀|²/f → (c - u + a/2)|ζ|²` with `c = a`, `ζ = 𝒯⁺ - 1`. -/
lemma tendsto_pflux_atTop (ha : 0 < a) :
    Tendsto (X.pflux a) atTop
      (𝓝 ((a - X.u + a / 2) * Complex.normSq (X.Tα a - 1))) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero
  have h1 : Tendsto (fun s : ℝ => s / (s + X.u)) atTop (𝓝 1) := by
    have := ((hinv.const_mul X.u).const_add 1).inv₀ (by norm_num)
    simp only [mul_zero, add_zero, inv_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  have h2 : Tendsto (fun s : ℝ => (s + a) / s) atTop (𝓝 1) := by
    have := (hinv.const_mul a).const_add 1
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  have hq := (Complex.continuous_normSq.tendsto _).comp (X.tendsto_qα ha)
  have hmain := ((((h1.const_mul (a - X.u)).add_const (a / 2)).mul (h2.pow 2)).mul hq)
  simp only [mul_one, one_pow] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop X.T, eventually_gt_atTop 0] with s hs hs0
  have hsu : 0 < s + X.u := by linarith [X.hTu]
  have hsa : s + a ≠ 0 := by linarith
  rw [X.pflux_eq ha hs0.le, X.r₁_tail hs.le, X.r_tail hs.le]
  simp only [Function.comp_apply, Yc, vhat, X.ϖ_tail hs.le, Real.sqrt_one, Complex.ofReal_one,
    one_mul, Complex.normSq_mul, Complex.normSq_ofReal]
  field_simp
  ring

lemma continuousOn_QM_in (ha : 0 < a) : ContinuousOn (X.QM a) (Ioo 0 X.T) :=
  ((continuousOn_Wg ha).mono Ioo_subset_Ioi_self).mul
    (Complex.continuous_normSq.comp_continuousOn ((X.continuousOn_wm ha).mono Ioo_subset_Icc_self))

lemma QM_tail {s : ℝ} (hs : X.T < s) : X.QM a s = 0 := by simp [QM, X.wm_tail hs]

lemma integrableOn_QAM (ha : 0 < a) : IntegrableOn (fun s => X.QA a s - X.QM a s) (Ioi 0) :=
  (X.integrableOn_QA ha).sub (X.integrableOn_QM ha)

lemma continuousAt_QAM (ha : 0 < a) {s : ℝ} (hs : 0 < s) (hsT : s ≠ X.T) :
    ContinuousAt (fun s => X.QA a s - X.QM a s) s := by
  have hA := ((X.continuousOn_QA ha) s hs.le).continuousAt (Ici_mem_nhds hs)
  rcases lt_or_gt_of_ne hsT with h | h
  · exact hA.sub (((X.continuousOn_QM_in ha) s ⟨hs, h⟩).continuousAt (Ioo_mem_nhds hs h))
  · have h0 : ContinuousAt (fun _ : ℝ => (0:ℝ)) s := continuousAt_const
    refine hA.sub (h0.congr ?_)
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact (X.QM_tail ht).symm

lemma hasDerivAt_primQ (ha : 0 < a) {c s : ℝ} (hc : 0 ≤ c) (hcs : c ≤ s) (hs : 0 < s)
    (hsT : s ≠ X.T) :
    HasDerivAt (fun x => ∫ t in c..x, (X.QA a t - X.QM a t)) (X.QA a s - X.QM a s) s := by
  have hint : IntervalIntegrable (fun t => X.QA a t - X.QM a t) volume c s :=
    intervalIntegrable_of_integrableOn (X.integrableOn_QAM ha) hc hcs
  have hmeas : StronglyMeasurableAtFilter (fun t => X.QA a t - X.QM a t) (𝓝 s) := by
    rcases lt_or_gt_of_ne hsT with h | h
    · exact (((X.continuousOn_QA ha).mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)).sub
        (X.continuousOn_QM_in ha)).stronglyMeasurableAtFilter isOpen_Ioo s ⟨hs, h⟩
    · refine (((X.continuousOn_QA ha).mono
        ((Ioi_subset_Ioi X.hT.le).trans Ioi_subset_Ici_self)).congr
        (fun t ht => by simp only [X.QM_tail ht, sub_zero])).stronglyMeasurableAtFilter
          isOpen_Ioi s h
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas (X.continuousAt_QAM ha hs hsT)

/-- **The improper two-piece Picone identity for a sheared coframe** (`thm:squares`, "the
remaining endpoint"): `𝒬(v̂) - 𝒬(μv̂) = ∫_0^∞ (Picone bulk) + (c - u + a/2)|ζ|²`. The two pieces
`(0, T]` and `[T, ∞)` are glued at the break, where `r, r'` and `Y₀` are continuous although the
shear `β'` (hence `μ'`, `σ`, `Y₀'`) jumps; the vertex flux vanishes. -/
theorem picone_core (ha : 0 < a) :
    IntegrableOn (X.bulkJ a) (Ioi 0) ∧
      ∫ s in Ioi (0:ℝ), (X.QA a s - X.QM a s) =
        (∫ s in Ioi (0:ℝ), X.bulkJ a s) + (a - X.u + a / 2) * Complex.normSq (X.Tα a - 1) := by
  have hT := X.hT
  set Φ := (a - X.u + a / 2) * Complex.normSq (X.Tα a - 1) with hΦ
  -- the inner piece `[0, T]`
  set H : ℝ → ℝ := fun x => (∫ t in (0:ℝ)..x, (X.QA a t - X.QM a t)) - X.pflux a x with hHdef
  have hQc : IntegrableOn (fun t => X.QA a t - X.QM a t) (uIcc 0 X.T) := by
    rw [uIcc_of_le hT.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (X.integrableOn_QAM ha).mono_set Ioc_subset_Ioi_self
  have hprimc : ContinuousOn (fun x => ∫ t in (0:ℝ)..x, (X.QA a t - X.QM a t)) (Icc 0 X.T) := by
    have := intervalIntegral.continuousOn_primitive_interval hQc
    rwa [uIcc_of_le hT.le] at this
  have hfluxc : ContinuousOn (X.pflux a) (Icc 0 X.T) := by
    intro s hs
    rcases hs.1.lt_or_eq with hs0 | hs0
    · exact (((X.continuousOn_pflux ha) s hs0).continuousAt (Ioi_mem_nhds hs0)).continuousWithinAt
    · subst hs0
      have h1 : ContinuousWithinAt (X.pflux a) (Ioi 0) 0 := by
        rw [ContinuousWithinAt, X.pflux_zero ha]; exact X.tendsto_pflux_zero ha
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
  have hHc : ContinuousOn H (Icc 0 X.T) := hprimc.sub hfluxc
  have hHd : ∀ s ∈ Ioo 0 X.T, HasDerivAt H (X.bulkJ a s) s := fun s hs => by
    have := (X.hasDerivAt_primQ ha le_rfl hs.1.le hs.1 hs.2.ne).sub
      (X.hasDerivAt_pflux ha hs.1 hs.2.ne)
    convert this using 1; ring
  have hpos1 : ∀ s ∈ Ioo 0 X.T, 0 ≤ X.bulkJ a s := fun s hs => X.bulkJ_nonneg ha hs.1
  have hint1 : IntegrableOn (X.bulkJ a) (Ioc 0 X.T) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hHc hHd hpos1
  have hval1 := integral_eq_sub_of_hasDerivAt_of_le hT.le hHc hHd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hint1)
  have hH0 : H 0 = 0 := by simp [hHdef, X.pflux_zero ha]
  rw [hH0, sub_zero] at hval1
  -- the outer piece `[T, ∞)`
  set H₂ : ℝ → ℝ := fun x => (∫ t in X.T..x, (X.QA a t - X.QM a t)) - X.pflux a x with hH₂def
  have hprim2 : ContinuousWithinAt (fun x => ∫ t in X.T..x, (X.QA a t - X.QM a t)) (Ici X.T) X.T := by
    have hI : IntegrableOn (fun t => X.QA a t - X.QM a t) (uIcc X.T (X.T + 1)) := by
      rw [uIcc_of_le (by linarith), integrableOn_Icc_iff_integrableOn_Ioc]
      exact (X.integrableOn_QAM ha).mono_set fun t ht => lt_trans hT ht.1
    have h := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le (by linarith)] at h
    exact (continuousWithinAt_Icc_iff_Ici (by linarith)).1 (h X.T ⟨le_rfl, by linarith⟩)
  have hcont2 : ContinuousWithinAt H₂ (Ici X.T) X.T :=
    hprim2.sub (((X.continuousOn_pflux ha) X.T hT).continuousAt (Ioi_mem_nhds hT)).continuousWithinAt
  have hderiv2 : ∀ s ∈ Ioi X.T, HasDerivAt H₂ (X.bulkJ a s) s := fun s hs => by
    have := (X.hasDerivAt_primQ ha hT.le (le_of_lt hs) (lt_trans hT hs) (ne_of_gt hs)).sub
      (X.hasDerivAt_pflux ha (lt_trans hT hs) (ne_of_gt hs))
    convert this using 1; ring
  have hpos2 : ∀ s ∈ Ioi X.T, 0 ≤ X.bulkJ a s := fun s hs =>
    X.bulkJ_nonneg ha (lt_trans hT hs)
  have hlim2 : Tendsto H₂ atTop
      (𝓝 ((∫ s in Ioi X.T, (X.QA a s - X.QM a s)) - Φ)) :=
    (intervalIntegral_tendsto_integral_Ioi X.T
      ((X.integrableOn_QAM ha).mono_set (Ioi_subset_Ioi hT.le)) tendsto_id).sub
      (X.tendsto_pflux_atTop ha)
  have hint2 := integrableOn_Ioi_deriv_of_nonneg hcont2 hderiv2 hpos2 hlim2
  have hval2 := integral_Ioi_of_hasDerivAt_of_nonneg hcont2 hderiv2 hpos2 hlim2
  have hH₂T : H₂ X.T = -X.pflux a X.T := by simp [hH₂def]
  rw [hH₂T] at hval2
  have hintB : IntegrableOn (X.bulkJ a) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT.le]; exact hint1.union hint2
  refine ⟨hintB, ?_⟩
  have hsplitB := intervalIntegral.integral_interval_add_Ioi hintB hint2
  have hsplitQ := intervalIntegral.integral_interval_add_Ioi (X.integrableOn_QAM ha)
    ((X.integrableOn_QAM ha).mono_set (Ioi_subset_Ioi hT.le))
  rw [← hsplitB, ← hsplitQ, hval1, hval2]
  simp only [hHdef]
  ring

end PiconeShear

/-! ### The per-ray Dirichlet data of a sheared ray -/

section Dirichlet

open NullPenrose.CoframeTransport

lemma integrableOn_κΨβ (ha : 0 < a) :
    IntegrableOn (fun s => (κ a s : ℂ) * X.Ψβ a s) (Ioi 0) :=
  integrableOn_Ioi_of_Icc X.hT.le
    (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_κ ha)).mono
      Icc_subset_Ici_self).mul X.continuousOn_Ψβ)
    fun s hs => by rw [X.Ψβ_tail hs, mul_zero]

/-- `∫_0^∞ (f/g²) Ψ_β = -𝒯⁻`: integration of `q_β' = -(f/g²)Ψ_β` through the break. -/
lemma integral_κΨβ (ha : 0 < a) : ∫ s in Ioi (0:ℝ), (κ a s : ℂ) * X.Ψβ a s = -X.Tβ a := by
  have hT := X.hT
  have hint := X.integrableOn_κΨβ ha
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hT.le))
  have h0 : ∫ s in Ioi X.T, (κ a s : ℂ) * X.Ψβ a s = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℂ)) fun s hs => by
      simp only; rw [X.Ψβ_tail hs, mul_zero]]
    simp
  have hFTC := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (X.qβ a)
    (fun s => -((κ a s : ℂ) * X.Ψβ a s)) hT.le (Set.countable_singleton X.T)
    (X.continuousOn_qβ ha hT.le) (fun s hs => X.hasDerivAt_qβ ha hs.1.1 hs.2)
    (intervalIntegrable_of_integrableOn hint.neg le_rfl hT.le)
  rw [intervalIntegral.integral_neg, X.qβ_tail ha le_rfl, X.qβ_zero, sub_zero] at hFTC
  rw [← hsplit, h0, add_zero]
  linear_combination -hFTC

/-- `∫ (f/g²)|Ψ + c|² = ∫ (f/g²)|Ψ|² + 2 Re(c̄ ∫ (f/g²)Ψ) + |c|²/(2a)`. -/
lemma integral_κ_shift (ha : 0 < a) {Ψ : ℝ → ℂ} (c : ℂ)
    (h1 : IntegrableOn (fun s => κ a s * Complex.normSq (Ψ s)) (Ioi 0))
    (h2 : IntegrableOn (fun s => (κ a s : ℂ) * Ψ s) (Ioi 0)) :
    ∫ s in Ioi (0:ℝ), κ a s * Complex.normSq (Ψ s + c) =
      (∫ s in Ioi (0:ℝ), κ a s * Complex.normSq (Ψ s)) +
        2 * ((starRingEnd ℂ) c * ∫ s in Ioi (0:ℝ), (κ a s : ℂ) * Ψ s).re +
        Complex.normSq c / (2 * a) := by
  have hκ := integral_κ (a := a) ha
  have hpt : ∀ s, κ a s * Complex.normSq (Ψ s + c) = κ a s * Complex.normSq (Ψ s) +
      2 * ((starRingEnd ℂ) c * ((κ a s : ℂ) * Ψ s)).re + Complex.normSq c * κ a s := fun s => by
    rw [Complex.normSq_add]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hpt]
  have i2 : IntegrableOn (fun s => 2 * ((starRingEnd ℂ) c * ((κ a s : ℂ) * Ψ s)).re) (Ioi 0) :=
    ((h2.const_mul ((starRingEnd ℂ) c)).re).const_mul 2
  rw [integral_add (f := fun s => κ a s * Complex.normSq (Ψ s) +
      2 * ((starRingEnd ℂ) c * ((κ a s : ℂ) * Ψ s)).re)
      (g := fun s => Complex.normSq c * κ a s) (h1.add i2) (hκ.1.const_mul _),
    integral_add h1 i2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hκ.2]
  have e3 : ∫ s in Ioi (0:ℝ), ((starRingEnd ℂ) c * ((κ a s : ℂ) * Ψ s)).re =
      ((starRingEnd ℂ) c * ∫ s in Ioi (0:ℝ), (κ a s : ℂ) * Ψ s).re := by
    rw [← MeasureTheory.integral_const_mul]; exact integral_re (h2.const_mul _)
  rw [e3]
  field_simp

/-- The integrand `W|w_z|²` of `𝒬(z)`. -/
def QZ (a s : ℝ) : ℝ := Wg a s * Complex.normSq (X.wz a s)

lemma QZ_eq (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    X.QZ a s = κ a s * Complex.normSq (X.Ψβ a s + 2 * a * X.Tβ a) := by
  unfold QZ wz
  rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal, Wg_eq ha hs]
  unfold κ
  have : s + a ≠ 0 := by linarith
  field_simp

lemma integrableOn_QZ (ha : 0 < a) : IntegrableOn (X.QZ a) (Ioi 0) := by
  obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψβ (a := a)
  set c := ‖2 * a * X.Tβ a‖
  have hm : IntegrableOn (fun s => κ a s * Complex.normSq (X.Ψβ a s + 2 * a * X.Tβ a)) (Ioi 0) := by
    have h1 : IntegrableOn (fun s => κ a s * Complex.normSq (X.Ψβ a s + 2 * a * X.Tβ a))
        (Ioc 0 X.T) :=
      (((continuousOn_κ ha).mono Icc_subset_Ici_self).mul
        (Complex.continuous_normSq.comp_continuousOn
          (X.continuousOn_Ψβ.add continuousOn_const))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have h2' : IntegrableOn (fun s => κ a s * Complex.normSq (2 * a * X.Tβ a)) (Ioi X.T) :=
      ((integral_κ (a := a) ha).1.mono_set (Ioi_subset_Ioi X.hT.le)).mul_const _
    have h2 : IntegrableOn (fun s => κ a s * Complex.normSq (X.Ψβ a s + 2 * a * X.Tβ a))
        (Ioi X.T) :=
      h2'.congr_fun (fun s hs => by simp only; rw [X.Ψβ_tail hs, zero_add]) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi X.hT.le]
    exact h1.union h2
  exact hm.congr_fun (fun s hs => (X.QZ_eq ha hs).symm) measurableSet_Ioi

/-- The integrand `j|Y₀|²/f` is integrable: it is bounded on `(0, T]` and zero beyond. -/
lemma integrableOn_PJ (ha : 0 < a) : IntegrableOn (X.PJ a) (Ioi 0) := by
  obtain ⟨Bj, hBj⟩ := isCompact_Icc.exists_bound_of_continuousOn X.hjc
  obtain ⟨C, hC0, hC⟩ := X.exists_bound_qα ha
  have hT := X.hT
  refine PerRayDerivations.integrableOn_Ioi_of_Ioc hT.le ?_
    (M := max Bj 0 * ((X.T + a) ^ 3 * (C ^ 2 * X.T ^ 3))) ?_
    fun s hs => by simp [PJ, X.hjtail s hs]
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsa : 0 < s + a := by linarith
    exact ((((X.hjc s (Ioc_subset_Icc_self hs)).mono Ioc_subset_Icc_self).mul
      (Complex.continuous_normSq.continuousAt.comp_continuousWithinAt
        ((X.continuousOn_Yc ha).mono Ioc_subset_Ioi_self s hs))).div
      ((continuousAt_id.div (continuousAt_id.add continuousAt_const) hsa.ne').continuousWithinAt)
      (div_pos hs0 hsa).ne')
  · intro s hs
    have hs0 : 0 < s := hs.1
    have hsa : 0 < s + a := by linarith
    have hj0 := X.hj0 s
    have hjB : X.j s ≤ max Bj 0 := by
      have := hBj s (Ioc_subset_Icc_self hs)
      rw [Real.norm_eq_abs] at this
      exact le_trans (le_trans (le_abs_self _) this) (le_max_left _ _)
    have hϖ1 := X.ϖ_le_one s
    have hϖ0 := (X.ϖ_pos hs0.le).le
    have hq := hC s hs0.le
    have hq2 : ‖X.qα a s‖ ^ 2 ≤ (C * s ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    have e : X.PJ a s = X.j s * (X.ϖ s * ((s + a) ^ 3 * (‖X.qα a s‖ ^ 2 / s))) := by
      unfold PJ Yc vhat
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
        Real.mul_self_sqrt hϖ0, Complex.normSq_eq_norm_sq]
      field_simp
    rw [e, abs_of_nonneg (by positivity)]
    have h1 : ‖X.qα a s‖ ^ 2 / s ≤ C ^ 2 * X.T ^ 3 := by
      rw [div_le_iff₀ hs0]
      have : s ^ 3 ≤ X.T ^ 3 := pow_le_pow_left₀ hs0.le hs.2 3
      nlinarith [sq_nonneg C, pow_pos hs0 3]
    have h2 : (s + a) ^ 3 ≤ (X.T + a) ^ 3 := pow_le_pow_left₀ hsa.le (by linarith [hs.2]) 3
    calc X.j s * (X.ϖ s * ((s + a) ^ 3 * (‖X.qα a s‖ ^ 2 / s)))
        ≤ max Bj 0 * (1 * ((X.T + a) ^ 3 * (C ^ 2 * X.T ^ 3))) :=
          mul_le_mul hjB (mul_le_mul hϖ1 (mul_le_mul h2 h1 (by positivity) (by positivity))
            (by positivity) zero_le_one) (by positivity) (le_max_right _ _)
      _ = _ := by ring

/-- **The per-ray Dirichlet data of a general sheared ray** (`eq:green`, `eq:ramp`): weights
`f = s/(s+a)`, `g = s + a`, `L = 1/(2a)`; the Dirichlet quotients `v/g = q_α - (𝒯⁺ - 1) l/L` and
`z/g = q_β - 𝒯⁻ l/L` of the primitive `V = f E - g I_E + C g l` (`eq:primitive`, componentwise);
`v̂ = g q_α`, `η = ϖ = 1 - |μ|²`, `α = E⁺`. -/
def dir (a : ℝ) (ha : 0 < a) : RayDirichlet where
  F := fun s => s / (s + a)
  G := fun s => s + a
  W := fun s => (s + a) ^ 2 / (s / (s + a))
  Lc := 1 / (2 * a)
  vg := fun s => X.qα a s - (X.Tα a - 1) * (ramp a s : ℂ)
  wv := fun s => -((κ a s : ℂ) * (X.Ψα a s + 2 * a * (X.Tα a - 1)))
  wz := X.wz a
  wm := X.wm a
  j := X.j
  η := X.ϖ
  vhat := X.vhat a
  α := X.α
  hF := fun s hs => div_pos hs (by linarith)
  hG := fun s hs => by linarith
  hW := fun _ _ => rfl
  hLdef := by
    rw [← (PerRayDerivations.integral_kernel_zero ha).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have : (0:ℝ) < s := hs
    have : s + a ≠ 0 := by linarith
    field_simp
  hLpos := by positivity
  hv := fun s hs => by
    have h := (X.hasDerivAt_qα ha hs).sub
      ((hasDerivAt_ramp ha (le_of_lt hs)).ofReal_comp.const_mul (X.Tα a - 1))
    convert h using 1
    push_cast; ring
  hv0 := by
    have h1 : ContinuousOn (fun s => X.qα a s - (X.Tα a - 1) * (ramp a s : ℂ)) (Icc 0 1) :=
      (X.continuousOn_qα ha zero_le_one).sub (continuousOn_const.mul
        ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_ramp ha)).mono
          Icc_subset_Ici_self))
    exact (continuousWithinAt_Icc_iff_Ici zero_lt_one).1 (h1 0 ⟨le_rfl, zero_le_one⟩)
  hvz := by simp [X.qα_zero, ramp]
  hvinf := by
    have hr : Tendsto (fun s => (ramp a s : ℂ)) atTop (𝓝 1) := by
      have h := (Complex.continuous_ofReal.tendsto 1).comp (PerRayDerivations.tendsto_ratio_sq 0 a)
      rw [Complex.ofReal_one] at h
      refine h.congr' (Eventually.of_forall fun s => ?_)
      simp only [Function.comp_apply, ramp, add_zero]; ring_nf
    have h := (X.tendsto_qα ha).sub (hr.const_mul (X.Tα a - 1))
    rw [mul_one, sub_self] at h
    exact h
  hη := fun s hs => X.ϖ_pos (le_of_lt hs)
  hα := fun s hs => X.α_ne (le_of_lt hs)
  int_wv := by
    obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψα (a := a)
    refine integrableOn_of_norm_le ha (B := B + ‖2 * a * (X.Tα a - 1)‖)
      ((((Complex.continuous_ofReal.comp_continuousOn (continuousOn_κ ha)).mul
        (X.continuousOn_Ψα.add continuousOn_const)).neg.mono Ioi_subset_Ici_self).aestronglyMeasurable
        measurableSet_Ioi) fun s hs => ?_
    have hs0 : (0:ℝ) ≤ s := le_of_lt hs
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (κ_nonneg ha hs0)]
    calc κ a s * ‖X.Ψα a s + 2 * a * (X.Tα a - 1)‖
        ≤ 1 / (s + a) ^ 2 * (B + ‖2 * a * (X.Tα a - 1)‖) :=
          mul_le_mul (κ_le ha hs0) (le_trans (norm_add_le _ _) (by linarith [hB s hs0]))
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  int_Wv := by
    obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψα (a := a)
    set c := B + ‖2 * a * (X.Tα a - 1)‖
    have hm : IntegrableOn (fun s => κ a s * Complex.normSq (X.Ψα a s + 2 * a * (X.Tα a - 1)))
        (Ioi 0) := by
      refine integrableOn_of_norm_le ha (B := c ^ 2)
        ((((continuousOn_κ ha).mul (Complex.continuous_normSq.comp_continuousOn
          (X.continuousOn_Ψα.add continuousOn_const))).mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi) fun s hs => ?_
      have hs0 : (0:ℝ) ≤ s := le_of_lt hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (κ_nonneg ha hs0) (Complex.normSq_nonneg _)),
        Complex.normSq_eq_norm_sq]
      have h1 : ‖X.Ψα a s + 2 * a * (X.Tα a - 1)‖ ≤ c :=
        le_trans (norm_add_le _ _) (by linarith [hB s hs0])
      have h2 : ‖X.Ψα a s + 2 * a * (X.Tα a - 1)‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc κ a s * ‖X.Ψα a s + 2 * a * (X.Tα a - 1)‖ ^ 2 ≤ 1 / (s + a) ^ 2 * c ^ 2 :=
            mul_le_mul (κ_le ha hs0) h2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    refine hm.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hs0 : (0:ℝ) < s := hs
    show κ a s * Complex.normSq (X.Ψα a s + 2 * a * (X.Tα a - 1)) =
      (s + a) ^ 2 / (s / (s + a)) * Complex.normSq (-((κ a s : ℂ) * (X.Ψα a s + 2 * a * (X.Tα a - 1))))
    rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal]
    unfold κ
    have : s + a ≠ 0 := by linarith
    field_simp
  int_Wφv := by
    have hw : IntegrableOn (fun s => -((κ a s : ℂ) * (X.Ψα a s + 2 * a * (X.Tα a - 1)))) (Ioi 0) := by
      obtain ⟨B, hB0, hB⟩ := X.exists_bound_Ψα (a := a)
      refine integrableOn_of_norm_le ha (B := B + ‖2 * a * (X.Tα a - 1)‖)
        ((((Complex.continuous_ofReal.comp_continuousOn (continuousOn_κ ha)).mul
          (X.continuousOn_Ψα.add continuousOn_const)).neg.mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi) fun s hs => ?_
      have hs0 : (0:ℝ) ≤ s := le_of_lt hs
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (κ_nonneg ha hs0)]
      calc κ a s * ‖X.Ψα a s + 2 * a * (X.Tα a - 1)‖
          ≤ 1 / (s + a) ^ 2 * (B + ‖2 * a * (X.Tα a - 1)‖) :=
            mul_le_mul (κ_le ha hs0) (le_trans (norm_add_le _ _) (by linarith [hB s hs0]))
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h : IntegrableOn (fun s => ((2 * a : ℝ) : ℂ) *
        -((κ a s : ℂ) * (X.Ψα a s + 2 * a * (X.Tα a - 1)))) (Ioi 0) := hw.const_mul _
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have : (0:ℝ) < s := hs
    have : s + a ≠ 0 := by linarith
    simp only
    congr 1
    norm_cast
    field_simp
  int_Wφ := by
    have h : IntegrableOn (fun s : ℝ => 4 * a ^ 2 * (s / (s + a) ^ 3)) (Ioi 0) :=
      (PerRayDerivations.integral_kernel_zero ha).1.const_mul _
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have : (0:ℝ) < s := hs
    have : s + a ≠ 0 := by linarith
    field_simp
    ring
  int_Wz := X.integrableOn_QZ ha
  int_Wm := X.integrableOn_QM ha
  int_Wmz := X.integrableOn_QMZ ha
  int_J := X.integrableOn_PJ ha
  int_jx := X.integrableOn_jx ha
  int_frj := (X.integrableOn_frjI ha).congr_fun (fun s hs => by
    show s / (s + a) * X.j s * X.ρ s = s / (s + a) * X.j s * (Real.sqrt (X.ϖ s) * ‖X.α s‖) ^ 2
    rw [mul_pow, Real.sq_sqrt (X.ϖ_pos (le_of_lt hs)).le, ← Complex.normSq_eq_norm_sq,
      ← X.ρ_eq_ϖ (le_of_lt hs)]) measurableSet_Ioi

/-! ### The per-ray identities in terms of the Dirichlet data -/

lemma dir_Qvhat (ha : 0 < a) :
    (X.dir a ha).Qvhat (X.Tα a - 1) = ∫ s in Ioi (0:ℝ), X.QA a s := by
  unfold RayDirichlet.Qvhat RayDirichlet.φ
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0:ℝ) < s := hs
  have hsa : s + a ≠ 0 := by linarith
  have e : -((κ a s : ℂ) * (X.Ψα a s + 2 * a * (X.Tα a - 1))) +
      (X.Tα a - 1) * (((s / (s + a)) / ((s + a) ^ 2 * (1 / (2 * a))) : ℝ) : ℂ) =
      -((κ a s : ℂ) * X.Ψα a s) := by
    unfold κ; push_cast; field_simp; ring
  simp only [dir]
  rw [e, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal]
  unfold QA κ
  field_simp

lemma dir_Qz (ha : 0 < a) :
    (X.dir a ha).Qz = (∫ s in Ioi (0:ℝ), X.QB a s) - 2 * a * Complex.normSq (X.Tβ a) := by
  have h1 : (X.dir a ha).Qz =
      ∫ s in Ioi (0:ℝ), κ a s * Complex.normSq (X.Ψβ a s + 2 * a * X.Tβ a) :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => X.QZ_eq ha hs
  rw [h1, integral_κ_shift ha _ (X.integrableOn_QB ha) (X.integrableOn_κΨβ ha),
    X.integral_κΨβ ha]
  have hc : (2 * (a : ℂ) * X.Tβ a) = ((2 * a : ℝ) : ℂ) * X.Tβ a := by push_cast; ring
  have hre : ((starRingEnd ℂ) (((2 * a : ℝ) : ℂ) * X.Tβ a) * -X.Tβ a).re =
      -(2 * a * Complex.normSq (X.Tβ a)) := by
    rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, mul_neg,
      ← Complex.normSq_eq_conj_mul_self, Complex.neg_re, Complex.ofReal_re]
    ring
  have hQB : ∫ s in Ioi (0:ℝ), κ a s * Complex.normSq (X.Ψβ a s) =
      ∫ s in Ioi (0:ℝ), X.QB a s := rfl
  rw [hc, hQB, hre, Complex.normSq_mul, Complex.normSq_ofReal]
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  ring

lemma dir_Qv (ha : 0 < a) :
    (X.dir a ha).Qv = (∫ s in Ioi (0:ℝ), X.QA a s) - 2 * a * Complex.normSq (X.Tα a - 1) := by
  have h := (X.dir a ha).capacity (X.Tα a - 1)
  rw [X.dir_Qvhat ha] at h
  have hL : (X.dir a ha).Lc = 1 / (2 * a) := rfl
  rw [hL] at h
  have := ha
  field_simp at h ⊢
  linarith

/-- The moment matrix `M = L H + 𝒯 - Id = 𝒯 - Id` at zero impact (`eq:M`), from its complex
components `M⁺ = 𝒯⁺ - 1`, `M⁻ = 𝒯⁻`. -/
def Mmat (a : ℝ) : Matrix2x2.M2 := ofPM (X.Tα a - 1) (X.Tβ a)

/-- **`prop:green` on a sheared ray.** `𝒫(E) = 𝒬(z) - 𝒬(v) - det M/L` (the divergence terms
vanish at zero impact). -/
theorem green_ray (ha : 0 < a) :
    X.Ppoly a = (X.dir a ha).Qz - (X.dir a ha).Qv - (X.Mmat a).det / (X.dir a ha).Lc := by
  rw [X.Ppoly_green ha, X.dir_Qz ha, X.dir_Qv ha, Mmat, Matrix2x2.det_eq, plus_ofPM, minus_ofPM]
  have hL : (X.dir a ha).Lc = 1 / (2 * a) := rfl
  rw [hL]
  have := ha
  field_simp
  ring

lemma dir_frj (ha : 0 < a) : (X.dir a ha).frj = ∫ s in Ioi (0:ℝ), X.frjI a s := by
  unfold RayDirichlet.frj
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  show s / (s + a) * X.j s * (Real.sqrt (X.ϖ s) * ‖X.α s‖) ^ 2 = s / (s + a) * X.j s * X.ρ s
  rw [mul_pow, Real.sq_sqrt (X.ϖ_pos (le_of_lt hs)).le, ← Complex.normSq_eq_norm_sq,
    ← X.ρ_eq_ϖ (le_of_lt hs)]

/-- **`prop:first` on a sheared ray.** `𝒫(E) + ∫ f j r² = u - a/2 - r_i²/(2a)`. -/
theorem first_ray (ha : 0 < a) :
    X.Ppoly a + (X.dir a ha).frj = X.u - a / 2 - X.ρ 0 / (2 * a) := by
  rw [X.Ppoly_first ha, X.dir_frj ha]; ring

/-- **`eq:crossG` on a sheared ray.** `Re 𝒬(μv̂, z) - Re ∫ j v̂̄ ϖ α - 𝒬(v̂) = (a - u) Re ζ`. -/
theorem cross_ray (ha : 0 < a) :
    (X.dir a ha).ReQmuz - (X.dir a ha).jcross - (X.dir a ha).Qvhat (X.Tα a - 1) =
      (a - X.u) * (X.Tα a - 1).re := by
  rw [X.dir_Qvhat ha]
  exact X.cross_core ha

/-- The non-matter Picone bulk of the ray. -/
def PicBulk (a : ℝ) : ℝ := ∫ s in Ioi (0:ℝ), X.bulkNM a s

/-- **The integrated Picone identity on a sheared ray**, with far flux `(c - u + a/2)|ζ|²`. -/
theorem picone_ray (ha : 0 < a) :
    (X.dir a ha).Qvhat (X.Tα a - 1) - (X.dir a ha).Qmuvhat =
      X.PicBulk a + (X.dir a ha).PicJ + (a - X.u + a / 2) * Complex.normSq (X.Tα a - 1) := by
  obtain ⟨hint, hP⟩ := X.picone_core ha
  have hJ := X.integrableOn_PJ ha
  have hNM : IntegrableOn (X.bulkNM a) (Ioi 0) :=
    (hint.sub hJ).congr_fun (fun s hs => by
      simp only [Pi.sub_apply]; rw [X.bulkJ_eq ha hs]; ring) measurableSet_Ioi
  have hsplit : ∫ s in Ioi (0:ℝ), X.bulkJ a s = X.PicBulk a + ∫ s in Ioi (0:ℝ), X.PJ a s := by
    rw [PicBulk, ← integral_add hNM hJ]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => X.bulkJ_eq ha hs
  rw [integral_sub (X.integrableOn_QA ha) (X.integrableOn_QM ha), hsplit] at hP
  rw [X.dir_Qvhat ha]
  have e1 : (X.dir a ha).Qmuvhat = ∫ s in Ioi (0:ℝ), X.QM a s := rfl
  have e2 : (X.dir a ha).PicJ = ∫ s in Ioi (0:ℝ), X.PJ a s := rfl
  rw [e1, e2]
  linarith

lemma PicBulk_nonneg (ha : 0 < a) : 0 ≤ X.PicBulk a :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs => X.bulkNM_nonneg ha hs

end Dirichlet

end ShearRay

/-! ## 4. The sky: general sheared cones and the derivation of `SquaresHyp` -/

open NullPenrose.Matrix2x2 NullPenrose.Squares NullPenrose.SphereCalculus
  NullPenrose.CoframeTransport

/-- **A zero-impact one-break cone with general sheared inner coframes.** Each sky direction
carries a `ShearRay` (an arbitrary sheared and rotating `2 × 2` coframe on `[0, T]` with the focusing
and twist equations, a shear jump at the break, and the appended round tail beyond it); the
normalized connection `𝔴 = w`, the energy density `e ≥ 0` and the current `J_m` obey the dominant
energy cone `|J_m|² ≤ 4 j e` (`eq:cone`). The comparison is `b = 0` with length `a`, and the only
fitting hypotheses are the two equations of `eq:fit`: `⟨c⟩ = ⟨u⟩` (with `c(a, 0) = a`) and
`M⁺ = 𝒯⁺ - 1 = ζ`. The radial energy converges on every ray, and the sky averages are integrable. -/
structure ShearCone where
  a : ℝ
  ha : 0 < a
  ζ : ℂ
  ray : Sky → ShearRay
  p0 : Sky → ℝ
  w : Sky → ℝ → PerRayDerivations.V2
  e : Sky → ℝ → ℝ
  Jm : Sky → ℝ → PerRayDerivations.V2
  he : ∀ ω s, 0 ≤ e ω s
  hcone : ∀ ω s, ‖Jm ω s‖ ^ 2 ≤ 4 * (ray ω).j s * e ω s
  /-- `eq:fit`, first equation: `⟨c⟩ = ⟨u⟩` -/
  fit_mean : ∫ _ω, intercept a 0 ∂skyProb = ∫ ω, (ray ω).u ∂skyProb
  /-- `eq:fit`, second equation: `M⁺ = ζ` -/
  fit_plus : ∀ ω, (ray ω).Tα a - 1 = ζ
  int_u : Integrable (fun ω => (ray ω).u) skyProb
  int_ri : Integrable (fun ω => (ray ω).ρ 0) skyProb
  int_p0 : Integrable (fun ω => (ray ω).ρ 0 * p0 ω) skyProb
  /-- Finite energy on each generator, before angular averaging. -/
  int_radial : ∀ ω, IntegrableOn
    (fun s => ‖w ω s‖ ^ 2 + (ray ω).ρ s * e ω s) (Ioi 0)
  int_Cm : Integrable
    (fun ω => ∫ s in Ioi (0:ℝ), (‖w ω s‖ ^ 2 + (ray ω).ρ s * e ω s)) skyProb

namespace ShearCone

variable (C : ShearCone)

/-- `𝒞 = ∫ (|𝔴|² + r² e)` (`eq:first` at `X = 0`, so `V = 0`, `𝔴_* = 0`). -/
def Cm (ω : Sky) : ℝ := ∫ s in Ioi (0:ℝ), (‖C.w ω s‖ ^ 2 + (C.ray ω).ρ s * C.e ω s)

lemma Cm_nonneg (ω : Sky) : 0 ≤ C.Cm ω :=
  setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have h1 : ‖C.w ω s - 0‖ ^ 2 + (C.ray ω).r s ^ 2 * (C.e ω s -
        inner ℝ (C.Jm ω s) (0 : PerRayDerivations.V2) + (C.ray ω).j s *
          ‖(0 : PerRayDerivations.V2)‖ ^ 2) =
        ‖C.w ω s‖ ^ 2 + (C.ray ω).ρ s * C.e ω s := by
      rw [(C.ray ω).r_sq (le_of_lt hs)]; simp
    rw [← h1]
    exact C_integrand_nonneg ((C.ray ω).hj0 s) (C.he ω s) (C.hcone ω s)

/-- Finite radial energy rules out a uniformly non-decaying current, even with matter. -/
theorem no_uniform_current (ω : Sky) {c : ℝ} (hc : 0 < c) :
    ¬ (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), c ≤ ‖C.w ω s‖) := by
  intro h
  have hi : IntegrableOn (fun _ => c ^ 2) (Ioi (0 : ℝ)) := by
    refine (C.int_radial ω).mono' aestronglyMeasurable_const ?_
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with s hs hs0
    rw [Real.norm_of_nonneg (sq_nonneg c)]
    exact le_add_of_le_of_nonneg (pow_le_pow_left₀ hc.le hs 2)
      (mul_nonneg ((C.ray ω).ρ_pos (le_of_lt hs0)).le (C.he ω s))
  simp [integrableOn_const_iff, hc.ne'] at hi

/-- The radial equality case uses the positive area density and the matter cone.
No continuity of the matter fields is needed for this almost-everywhere conclusion. -/
theorem Cm_eq_zero_iff (ω : Sky) :
    C.Cm ω = 0 ↔ ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      C.w ω s = 0 ∧ C.e ω s = 0 ∧ C.Jm ω s = 0 := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s => ‖C.w ω s‖ ^ 2 + (C.ray ω).ρ s * C.e ω s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact add_nonneg (sq_nonneg _) (mul_nonneg ((C.ray ω).ρ_pos (le_of_lt hs)).le (C.he ω s))
  rw [Cm, integral_eq_zero_iff_of_nonneg_ae hn (C.int_radial ω)]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with s hs hs0
    change ‖C.w ω s‖ ^ 2 + (C.ray ω).ρ s * C.e ω s = 0 at hs
    have hr := (C.ray ω).ρ_pos (le_of_lt hs0)
    obtain ⟨hw, he⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mul_nonneg hr.le (C.he ω s))).mp hs
    have he0 := (mul_eq_zero.mp he).resolve_left hr.ne'
    have hj := C.hcone ω s
    rw [he0, mul_zero] at hj
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hw), he0,
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hj (sq_nonneg _)))⟩
  · intro h
    filter_upwards [h] with s hs
    simp [hs.1, hs.2.1]

/-- The initial radius `r_i = r(0)`. -/
def ri (ω : Sky) : ℝ := (C.ray ω).r 0

lemma ri_sq (ω : Sky) : C.ri ω ^ 2 = (C.ray ω).ρ 0 := (C.ray ω).r_sq le_rfl

/-- `a∘ = ⟨r_i²⟩^{1/2}`. -/
def aC : ℝ := Real.sqrt (∫ ω, C.ri ω ^ 2 ∂skyProb)

/-- **`eq:flat`**: `2𝓔_* = ⟨u + r_i² p₀ + ∫_0^∞ (|w|_h² + r² e)⟩`. -/
def Estar2 : ℝ := ∫ ω, ((C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) ∂skyProb

lemma aC_sq : C.aC ^ 2 = ∫ ω, C.ri ω ^ 2 ∂skyProb :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma mean_u : ∫ ω, (C.ray ω).u ∂skyProb = C.a := by
  rw [← C.fit_mean, intercept_zero]; simp

lemma int_ri2 : Integrable (fun ω => C.ri ω ^ 2) skyProb :=
  C.int_ri.congr (Eventually.of_forall fun ω => (C.ri_sq ω).symm)

lemma int_p0' : Integrable (fun ω => C.ri ω ^ 2 * C.p0 ω) skyProb :=
  C.int_p0.congr (Eventually.of_forall fun ω => by simp only; rw [C.ri_sq])

/-- The per-ray Dirichlet data. -/
def rayD (ω : Sky) : RayDirichlet := (C.ray ω).dir C.a C.ha

/-- The moment matrix `M = 𝒯 - Id` of each ray. -/
def M (ω : Sky) : M2 := (C.ray ω).Mmat C.a

lemma Qvhat_eq (ω : Sky) : (C.rayD ω).Qvhat C.ζ = (C.rayD ω).Qvhat ((C.ray ω).Tα C.a - 1) := by
  rw [C.fit_plus ω]

/-- The sky integrand of `eq:squares` on each ray, in terms of the measured quantities. -/
lemma integrand_ray (ω : Sky) :
    C.ri ω ^ 2 * C.p0 ω + C.Cm ω +
        ((C.rayD ω).QzMu + (C.ray ω).PicBulk C.a + (C.rayD ω).MatSq) +
        Complex.normSq (minus (C.M ω)) / (C.rayD ω).Lc =
      C.ri ω ^ 2 * C.p0 ω + C.Cm ω + ((C.ray ω).u - C.a / 2 - C.ri ω ^ 2 / (2 * C.a)) +
        2 * ((C.ray ω).u - C.a) * C.ζ.re - (3 * C.a / 2 - (C.ray ω).u) * Complex.normSq C.ζ := by
  have hexp := (C.rayD ω).expand
  have hmat := (C.rayD ω).matter
  have hcap := (C.rayD ω).capacity C.ζ
  have hpic := (C.ray ω).picone_ray C.ha
  have hcross := (C.ray ω).cross_ray C.ha
  have hgreen := (C.ray ω).green_ray C.ha
  have hfirst := (C.ray ω).first_ray C.ha
  have hfp := C.fit_plus ω
  rw [hfp] at hpic hcross
  have hdet : (C.M ω).det = Complex.normSq C.ζ - Complex.normSq (minus (C.M ω)) := by
    rw [M, ShearRay.Mmat, det_eq, plus_ofPM, minus_ofPM, hfp]
  have hL : (C.rayD ω).Lc = 1 / (2 * C.a) := rfl
  have hri := C.ri_sq ω
  have hrayD : C.rayD ω = (C.ray ω).dir C.a C.ha := rfl
  rw [← hrayD] at hpic hcross hgreen hfirst
  have hM : (C.ray ω).Mmat C.a = C.M ω := rfl
  rw [hM, hdet, hL] at hgreen
  rw [hL] at hcap ⊢
  rw [hri]
  have hN : ∀ x : ℝ, x / (1 / (2 * C.a)) = 2 * C.a * x := fun x => by
    have := C.ha; field_simp
  simp only [hN] at hcap hgreen ⊢
  rw [hexp, ← hmat]
  linarith

/-- **`prop:first` averaged over the sky** (`eq:first`, with `⟨r_i²⟩ = a∘²`). -/
lemma first_sky :
    C.Estar2 - (C.a ^ 2 + C.aC ^ 2) / (2 * C.a) =
      ∫ ω, (C.ri ω ^ 2 * C.p0 ω + C.Cm ω + (C.ray ω).Ppoly C.a + (C.rayD ω).frj) ∂skyProb := by
  have hpt : ∀ ω, C.ri ω ^ 2 * C.p0 ω + C.Cm ω + (C.ray ω).Ppoly C.a + (C.rayD ω).frj =
      ((C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) - C.a / 2 -
        C.ri ω ^ 2 / (2 * C.a) := fun ω => by
    have h := (C.ray ω).first_ray C.ha
    have hri := C.ri_sq ω
    have hrayD : C.rayD ω = (C.ray ω).dir C.a C.ha := rfl
    rw [hrayD, hri]
    linarith
  rw [integral_congr_ae (Eventually.of_forall hpt)]
  have i1 : Integrable (fun ω => (C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) skyProb :=
    (C.int_u.add C.int_p0').add C.int_Cm
  have i2 : Integrable (fun ω => C.ri ω ^ 2 / (2 * C.a)) skyProb := C.int_ri2.div_const _
  have i3 : Integrable (fun ω => (C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω - C.a / 2)
      skyProb := i1.sub (integrable_const (C.a / 2))
  have e1 := integral_sub i3 i2
  have e2 := integral_sub i1 (integrable_const (μ := skyProb) (C.a / 2))
  have e3 : ∫ ω, C.ri ω ^ 2 / (2 * C.a) ∂skyProb = C.aC ^ 2 / (2 * C.a) := by
    rw [MeasureTheory.integral_div, C.aC_sq]
  have e4 : ∫ _ω : Sky, C.a / 2 ∂skyProb = C.a / 2 := by simp
  rw [e1, e2, e3, e4]
  have hE : C.Estar2 = ∫ ω, ((C.ray ω).u + C.ri ω ^ 2 * C.p0 ω + C.Cm ω) ∂skyProb := rfl
  rw [hE]
  have := C.ha
  field_simp
  ring

/-- **Every field of `FittedCone` is derived** for a general sheared one-break cone: `first`
(`prop:first`), `green` (`prop:green`), `cross` (`eq:crossG`, with `⟨u⟩ = a`), `picone` (the
improper two-piece Picone identity), and the integrability of the sky integrand. -/
def toFittedCone : FittedCone where
  a := C.a
  ha := C.ha
  b := fun _ => 0
  hb := contDiff_const
  htan := fun x _ => by simp
  hsub := fun θ φ => by rw [(zero_field_sky θ φ).1]; exact SkyDivergence.dc_sq_pos C.ha
  ζ := C.ζ
  aC := C.aC
  Estar2 := C.Estar2
  u := fun ω => (C.ray ω).u
  ri := C.ri
  p0 := C.p0
  Cm := C.Cm
  Pp := fun ω => (C.ray ω).Ppoly C.a
  PicBulk := fun ω => (C.ray ω).PicBulk C.a
  M := C.M
  ray := C.rayD
  hLc := fun ω => by
    rw [(zero_field_sky ω.1 ω.2).1, Real.sqrt_zero, BochnerFit.Lker_zero C.ha]; rfl
  first := C.first_sky
  green := fun ω => by
    show (C.ray ω).Ppoly C.a = (C.rayD ω).Qz - (C.rayD ω).Qv - (C.M ω).det / (C.rayD ω).Lc +
      (intercept C.a (Real.sqrt (sqS (fun _ => 0) ω.1 ω.2)) - C.a -
        divS (fun _ => 0) ω.1 ω.2 + Lker C.a (Real.sqrt (sqS (fun _ => 0) ω.1 ω.2)) *
          detS (fun _ => 0) ω.1 ω.2)
    rw [(zero_field_sky ω.1 ω.2).1, (zero_field_sky ω.1 ω.2).2.1,
      (zero_field_sky ω.1 ω.2).2.2, Real.sqrt_zero, intercept_zero, (C.ray ω).green_ray C.ha]
    simp only [mul_zero, sub_self, add_zero]
    rfl
  fit_mean := by
    simp_rw [(zero_field_sky _ _).1, Real.sqrt_zero]
    exact C.fit_mean
  fit_plus := fun ω => by
    show plus ((C.ray ω).Mmat C.a) = C.ζ
    rw [ShearRay.Mmat, plus_ofPM, C.fit_plus ω]
  cross := by
    show ∫ ω, ((C.rayD ω).ReQmuz - (C.rayD ω).jcross - (C.rayD ω).Qvhat C.ζ) ∂skyProb = 0
    have hpt : ∀ ω, (C.rayD ω).ReQmuz - (C.rayD ω).jcross - (C.rayD ω).Qvhat C.ζ =
        (C.a - (C.ray ω).u) * C.ζ.re := fun ω => by
      rw [C.Qvhat_eq ω, ← C.fit_plus ω]
      exact (C.ray ω).cross_ray C.ha
    simp_rw [hpt]
    rw [MeasureTheory.integral_mul_const, integral_sub (integrable_const C.a) C.int_u, C.mean_u,
      MeasureTheory.integral_const]
    simp
  picone := fun ω => by
    have h := (C.ray ω).picone_ray C.ha
    rw [C.fit_plus ω] at h
    show (C.rayD ω).Qvhat C.ζ - (C.rayD ω).Qmuvhat = (C.ray ω).PicBulk C.a + (C.rayD ω).PicJ +
      (intercept C.a (Real.sqrt (sqS (fun _ => 0) ω.1 ω.2)) - (C.ray ω).u + C.a / 2) *
        Complex.normSq C.ζ
    rw [(zero_field_sky ω.1 ω.2).1, Real.sqrt_zero, intercept_zero]
    exact h
  int_integrand := by
    show Integrable (fun ω => C.ri ω ^ 2 * C.p0 ω + C.Cm ω +
      ((C.rayD ω).QzMu + (C.ray ω).PicBulk C.a + (C.rayD ω).MatSq) +
      Complex.normSq (minus (C.M ω)) / (C.rayD ω).Lc) skyProb
    simp_rw [C.integrand_ray]
    exact (((C.int_p0'.add C.int_Cm).add ((C.int_u.sub (integrable_const _)).sub
      (C.int_ri2.div_const _))).add
      (((C.int_u.sub (integrable_const _)).const_mul 2).mul_const _)).sub
      (((integrable_const _).sub C.int_u).mul_const _)
  int_cross := by
    show Integrable (fun ω => (C.rayD ω).ReQmuz - (C.rayD ω).jcross - (C.rayD ω).Qvhat C.ζ) skyProb
    have hpt : ∀ ω, (C.rayD ω).ReQmuz - (C.rayD ω).jcross - (C.rayD ω).Qvhat C.ζ =
        (C.a - (C.ray ω).u) * C.ζ.re := fun ω => by
      rw [C.Qvhat_eq ω, ← C.fit_plus ω]
      exact (C.ray ω).cross_ray C.ha
    simp_rw [hpt]
    exact ((integrable_const _).sub C.int_u).mul_const _
  int_u := C.int_u

/-- **`SquaresHyp` from the physical equations and the two fitting equations** for general sheared
one-break cones: no analytic field (`first`, `green`, `divergence`, `capacity`, `cross`, `expand`,
`picone`, `matter`) is postulated. -/
theorem squaresHyp :
    SquaresHyp skyProb C.toFittedCone.toRayData C.a C.aC C.ζ C.Estar2 :=
  C.toFittedCone.squaresHyp

/-- **`eq:squares`** for a general sheared cone. -/
theorem thm_squares :
    C.Estar2 - C.aC = (C.a - C.aC) ^ 2 / (2 * C.a) + C.a / 2 * Complex.normSq C.ζ +
      ∫ ω, C.toFittedCone.toRayData.integrand ω ∂skyProb :=
  Squares.thm_squares C.squaresHyp

/-- **`2𝓔_* ≥ a∘`** for a general sheared cone whenever `p₀ ≥ 0`. -/
theorem energy_ge (hp0 : ∀ ω, 0 ≤ C.p0 ω) : C.aC ≤ C.Estar2 :=
  C.toFittedCone.energy_ge hp0 C.Cm_nonneg (fun ω => (C.ray ω).PicBulk_nonneg C.ha)
    fun ω s _ => (C.ray ω).hj0 s

end ShearCone

/-! ## 5. A strict sheared vacuum witness

`E = diag((3s + 1)/2, (s + 3)/2)` on `[0, 1]` and `E = (s + 1) Id` beyond, i.e. `α = s + 1`,
`β = (min(s, 1) - 1)/2`: a vacuum (`j = e = 0`, `J_m = 0`) coframe whose shear `σ² = |μ'|²/ϖ²` is
positive up to the break and jumps to zero there (the left derivative `β'(1⁻) = 1/2` against
`β'(1⁺) = 0`). The comparison has `a = u = 1`. Its moment `𝒯⁻ = -1/8` is nonzero, so `z ≠ 0` with
`𝒬(z) = 3/32 > 0`; and `2𝓔_* = 1 > √3/2 = a∘`. -/

/-- `∫_0^1 s/(s + 1)³ ds = 1/8`. -/
lemma integral_κ_one : ∫ s in Ioc (0:ℝ) 1, κ 1 s = 1 / 8 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hF : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun t : ℝ => -1 / (t + 1) + 1 / (2 * ((t + 1) * (t + 1)))) (κ 1 s) s := fun s hs => by
    have hs0 : 0 ≤ s := by rw [uIcc_of_le zero_le_one] at hs; exact hs.1
    have hne : s + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 s := (hasDerivAt_id s).add_const 1
    have hA := (hasDerivAt_const s (-1:ℝ)).div h1 hne
    have hB := (hasDerivAt_const s (1:ℝ)).div ((h1.mul h1).const_mul 2)
      (mul_ne_zero two_ne_zero (mul_ne_zero hne hne))
    convert hA.add hB using 1
    unfold κ; simp only [Pi.mul_apply]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuousOn_κ one_pos).mono (by
      rw [uIcc_of_le zero_le_one]; exact Icc_subset_Ici_self)).intervalIntegrable]
  norm_num

/-- The witness ray: `α = s + 1`, `β = (min(s, 1) - 1)/2`, break at `T = 1`, tail `s + 1`. -/
def wRay : ShearRay where
  T := 1
  hT := one_pos
  u := 1
  hTu := by norm_num
  α := fun s => ((s + 1 : ℝ) : ℂ)
  α₁ := fun _ => 1
  α₂ := fun _ => 0
  β := fun s => (((min s 1 - 1) / 2 : ℝ) : ℂ)
  β₁ := fun s => if s ≤ 1 then ((1 / 2 : ℝ) : ℂ) else 0
  β₂ := fun _ => 0
  j := fun _ => 0
  hα := fun s _ => hasDerivAt_tail_lin 1 s
  hα₁c := continuousOn_const
  hα₂ := fun s _ => hasDerivAt_const s (1 : ℂ)
  hβ := fun s hs => by
    have hd : HasDerivAt (fun t : ℝ => (((t - 1) / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) s := by
      simpa using (((hasDerivAt_id s).sub_const (1:ℝ)).div_const 2).ofReal_comp
    rw [ite_eq_left hs.2.le]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs.2] with t ht
    rw [min_eq_left (le_of_lt ht)]
  hβc := (Complex.continuous_ofReal.comp
    (((continuous_id.min continuous_const).sub continuous_const).div_const 2)).continuousOn
  hβ₁c := continuousOn_const.congr fun _ hs => ite_eq_left hs.2
  hβ₂ := fun s hs => by
    refine (hasDerivAt_const s ((1 / 2 : ℝ) : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs.2] with t ht
    exact ite_eq_left (le_of_lt ht)
  hαtail := fun _ _ => rfl
  hβtail := fun s hs => by rw [min_eq_right hs]; simp
  hβ₁tail := fun _ hs => ite_eq_right (not_le.2 hs)
  hdet := fun s hs => by
    simp only [Complex.normSq_ofReal]
    have h1 : min s 1 ≤ 1 := min_le_right _ _
    have h2 : 0 ≤ min s 1 := le_min hs zero_le_one
    nlinarith
  hcof := fun s _ => by
    split_ifs <;> simp only [Complex.conj_ofReal, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
      Complex.zero_im, mul_zero, zero_mul, add_zero, sub_self]
  htwist := fun s _ => by simp
  hjc := continuousOn_const
  hj0 := fun _ => le_rfl
  hjtail := fun _ _ => rfl

lemma wRay_T : wRay.T = 1 := rfl
lemma wRay_α (s : ℝ) : wRay.α s = ((s + 1 : ℝ) : ℂ) := rfl
lemma wRay_α₁ (s : ℝ) : wRay.α₁ s = 1 := rfl
lemma wRay_β (s : ℝ) : wRay.β s = (((min s 1 - 1) / 2 : ℝ) : ℂ) := rfl
lemma wRay_β₁ (s : ℝ) : wRay.β₁ s = if s ≤ 1 then ((1 / 2 : ℝ) : ℂ) else 0 := rfl

lemma wRay_Ψβ {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) : wRay.Ψβ 1 s = 1 := by
  rw [ShearRay.Ψβ, Ψf, wRay_β₁, wRay_β, ite_eq_left hs.2, min_eq_left hs.2]
  push_cast; ring

lemma wRay_μ₁ {s : ℝ} (hs : s ≤ 1) : wRay.μ₁ s = 1 / ((s + 1 : ℝ) : ℂ) ^ 2 := by
  rw [ShearRay.μ₁, wRay_β₁, wRay_β, wRay_α, wRay_α₁, ite_eq_left hs, min_eq_left hs]
  congr 1
  push_cast; ring

/-- `𝒯⁻ = -1/8`: the sheared moment does not vanish. -/
lemma wRay_Tβ : wRay.Tβ 1 = ((-1 / 8 : ℝ) : ℂ) := by
  have h := wRay.integral_κΨβ one_pos
  have hsub : ∫ s in Ioi (0:ℝ), (κ 1 s : ℂ) * wRay.Ψβ 1 s =
      ∫ s in Ioc (0:ℝ) 1, (κ 1 s : ℂ) * wRay.Ψβ 1 s :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun s hs => by
        have h1 : (1:ℝ) < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
        rw [wRay.Ψβ_tail (a := 1) h1, mul_zero]
  have hcongr : ∫ s in Ioc (0:ℝ) 1, (κ 1 s : ℂ) * wRay.Ψβ 1 s =
      ∫ s in Ioc (0:ℝ) 1, ((κ 1 s : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs => by
      show (κ 1 s : ℂ) * wRay.Ψβ 1 s = ((κ 1 s : ℝ) : ℂ)
      rw [wRay_Ψβ hs, mul_one]
  rw [hsub, hcongr, integral_complex_ofReal, integral_κ_one] at h
  rw [← neg_neg (wRay.Tβ 1), ← h]
  push_cast; ring

/-- `∫ κ |Ψ_β|² = 1/8`. -/
lemma wRay_QB : ∫ s in Ioi (0:ℝ), wRay.QB 1 s = 1 / 8 := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun s hs => wRay.QB_tail (lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩)]
  rw [← integral_κ_one]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by
    simp only [ShearRay.QB]; rw [wRay_Ψβ hs]; simp

/-- `𝒬(z) = 3/32 > 0`. -/
lemma wRay_Qz : (wRay.dir 1 one_pos).Qz = 3 / 32 := by
  rw [wRay.dir_Qz one_pos, wRay_QB, wRay_Tβ, Complex.normSq_ofReal]
  norm_num

lemma wRay_ρ0 : wRay.ρ 0 = 3 / 4 := by
  simp only [ShearRay.ρ, wRay, Complex.normSq_ofReal]
  norm_num

/-- The witness cone: every direction carries `wRay`; vacuum, `a = 1`, `ζ = 𝒯⁺ - 1`. -/
def wCone : ShearCone where
  a := 1
  ha := one_pos
  ζ := wRay.Tα 1 - 1
  ray := fun _ => wRay
  p0 := fun _ => 0
  w := fun _ _ => 0
  e := fun _ _ => 0
  Jm := fun _ _ => 0
  he := fun _ _ => le_rfl
  hcone := fun _ _ => by simp
  fit_mean := by rw [intercept_zero]; rfl
  fit_plus := fun _ => rfl
  int_u := integrable_const _
  int_ri := integrable_const _
  int_p0 := integrable_const _
  int_radial := fun _ => by simp
  int_Cm := integrable_const _

lemma wCone_aC_sq : wCone.aC ^ 2 = 3 / 4 := by
  rw [wCone.aC_sq]
  have h : ∀ ω, wCone.ri ω ^ 2 = 3 / 4 := fun ω => by rw [wCone.ri_sq]; exact wRay_ρ0
  simp only [h, MeasureTheory.integral_const]
  simp

lemma wCone_Estar2 : wCone.Estar2 = 1 := by
  have hC : ∀ ω, wCone.Cm ω = 0 := fun ω => by simp [ShearCone.Cm, wCone]
  have h : ∀ ω, (wCone.ray ω).u + wCone.ri ω ^ 2 * wCone.p0 ω + wCone.Cm ω = 1 := fun ω => by
    rw [hC]; simp [wCone, wRay]
  simp only [ShearCone.Estar2, h, MeasureTheory.integral_const]
  simp

/-- **A strict sheared vacuum witness for the derived `SquaresHyp`.** There is a general sheared
cone (so `ShearCone.squaresHyp` and `ShearCone.thm_squares` apply) which is vacuum (`j = e = 0`,
`J_m = 0`), whose shear `σ² > 0` on `[0, T]` jumps to `0` past the break (`β'(T⁻) ≠ 0 = β'(T⁺)`),
whose sheared moment `M⁻ = 𝒯⁻ = -1/8` is nonzero so that `𝒬(z) = 3/32 > 0`, and with
`a∘² = 3/4` and `2𝓔_* = 1`: strictly `2𝓔_* > a∘`. -/
theorem exists_shearCone_strict : ∃ C : ShearCone,
    (∀ ω, (C.ray ω).β₁ (C.ray ω).T ≠ 0 ∧ (∀ s, (C.ray ω).T < s → (C.ray ω).σ2 s = 0) ∧
      ∀ s ∈ Icc 0 (C.ray ω).T, 0 < (C.ray ω).σ2 s) ∧
    (∀ ω, minus (C.M ω) = ((-1 / 8 : ℝ) : ℂ) ∧ (C.rayD ω).Qz = 3 / 32) ∧
    (∀ ω s, (C.ray ω).j s = 0 ∧ C.e ω s = 0 ∧ C.Jm ω s = 0) ∧
    C.aC ^ 2 = 3 / 4 ∧ C.Estar2 = 1 ∧ C.aC < C.Estar2 := by
  refine ⟨wCone, fun ω => ⟨?_, ?_, ?_⟩, fun ω => ⟨?_, wRay_Qz⟩, fun ω s => ⟨rfl, rfl, rfl⟩,
    wCone_aC_sq, wCone_Estar2, ?_⟩
  · show wRay.β₁ 1 ≠ 0
    simp [wRay]
  · intro s hs
    show wRay.σ2 s = 0
    unfold ShearRay.σ2; rw [wRay.μ₁_tail hs]; simp
  · intro s hs
    show 0 < wRay.σ2 s
    unfold ShearRay.σ2
    have hne : wRay.μ₁ s ≠ 0 := by
      rw [wRay_μ₁ hs.2]
      have : ((s + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [hs.1])
      exact one_div_ne_zero (pow_ne_zero 2 this)
    exact div_pos (Complex.normSq_pos.2 hne) (pow_pos (wRay.ϖ_pos hs.1) 2)
  · show minus (wRay.Mmat 1) = _
    rw [ShearRay.Mmat, minus_ofPM, wRay_Tβ]
  · have h0 : 0 ≤ wCone.aC := Real.sqrt_nonneg _
    rw [wCone_Estar2]
    nlinarith [wCone_aC_sq]

end

end NullPenrose.GeneralCoframeReduction
