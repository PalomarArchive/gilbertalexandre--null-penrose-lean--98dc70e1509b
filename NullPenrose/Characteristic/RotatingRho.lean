module

public import NullPenrose.NonzeroImpactRay

/-!
# `eq:rho` and `eq:nablaX` along a general rotating sheared generator

`ShearedComplete.DiagRay` derives the per-ray identity `rho` of `ShearedSkyCone` only for diagonal
coframes `E = diag(φ, s + u)`. Here it is derived for **every** generator of `NonzeroImpactRay`: a
one-break coframe `E = ofPM α β` on `[0, T]` with arbitrary complex `α`, `β` (so `E₁₂ ≠ 0` and a
shear eigenframe rotating along the generator are allowed), subject only to `eq:parallel`
(`E'E⁻¹` symmetric), `eq:twist` and the round tail.

In the adapted frame of `b = d e¹` put `X = (d k_a, 0)`, `Y = ∫_0^s E*X = d I_x`, the frame
components `ψ = E^{-*}Y` of `Y` (so `|V|_q = |ψ|`), and `A = E'E⁻¹`. Then

* `ψ' = X - Aᵀψ` (`hasDerivAt_ψ0`, `hasDerivAt_ψ1`), by differentiating `E*ψ = Y`;
* `(r²)'' = 2(det E' - j det E)` (`eq:twist`), `det E' = det A det E`, and
  `X·cof(E')Y = det E (X·cof(A)ψ)` (two-dimensional Plücker relations);
* hence, with `𝔴_* = r(X/2 - Aᵀψ)` (`eq:comparison` in frame components) and the primitive
  `Q = ρ Y·h⁻¹Y = ½(r²)'|ψ|²`, **`eq:rho`** in the form
  `|𝔴_*|² + j r²|V|²_q = ξ - Q'` off the break (`hasDerivAt_Qp`), where
  `ξ = ¼r²|X|² + X·cof(E')Y` is the quadratic part of `𝒫(E)` (`NonzeroImpactRay.xi`). The
  defect of the polynomial identity is `det E (a₀₁ - a₁₀)(ψ·AJψ)`, killed by `eq:parallel`.

Integrating across the break (where `Q` is continuous) gives
`Ξ = lim_{S→∞} ∫_0^S (|𝔴_*|² + j r²|V|²_q)` (`rho_general`), and
`H₁∧𝒯₂ + 𝒯₁∧H₂ = ∫_0^∞ cof(∇X):E` (`lin_eq_general`).
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)

/-- The three-term Plücker relation for vectors of `ℝ²`. -/
lemma plucker (a b c e : Fin 2 → ℝ) :
    wedge a b * wedge c e - wedge a c * wedge b e + wedge a e * wedge b c = 0 := by
  simp only [wedge]; ring

lemma wedge_smul_left (c : ℝ) (u v : Fin 2 → ℝ) : wedge (c • u) v = c * wedge u v := by
  simp only [wedge, Pi.smul_apply, smul_eq_mul]; ring

lemma wedge_self (u : Fin 2 → ℝ) : wedge u u = 0 := by simp only [wedge]; ring

namespace RotRay

variable (N : NonzeroImpactRay)

/-! ## The comparison quantities in frame components -/

/-- `Y = d I_x = ∫_0^s E*X`. -/
def Yv (s : ℝ) : Fin 2 → ℝ := N.d • Ix N.a N.R N.x s

/-- `det E = r²`. -/
def Dt (s : ℝ) : ℝ := wedge (N.x s) (N.y s)

/-- `ψ = E^{-*}Y`, first component. -/
def ψ0 (s : ℝ) : ℝ := wedge (Yv N s) (N.y s) / Dt N s
/-- `ψ = E^{-*}Y`, second component. -/
def ψ1 (s : ℝ) : ℝ := wedge (N.x s) (Yv N s) / Dt N s

/-- `A = E'E⁻¹`: the four entries. -/
def a00 (s : ℝ) : ℝ := wedge (N.x₁ s) (N.y s) / Dt N s
def a01 (s : ℝ) : ℝ := wedge (N.x s) (N.x₁ s) / Dt N s
def a10 (s : ℝ) : ℝ := wedge (N.y₁ s) (N.y s) / Dt N s
def a11 (s : ℝ) : ℝ := wedge (N.x s) (N.y₁ s) / Dt N s

/-- `Aᵀψ`. -/
def B0 (s : ℝ) : ℝ := a00 N s * ψ0 N s + a10 N s * ψ1 N s
def B1 (s : ℝ) : ℝ := a01 N s * ψ0 N s + a11 N s * ψ1 N s

/-- `|𝔴_*|² = r²|X/2 - Aᵀψ|²`. -/
def wstSq (s : ℝ) : ℝ := Dt N s * ((N.d * k N.a (N.R s) / 2 - B0 N s) ^ 2 + B1 N s ^ 2)

/-- `j r²|V|²_q = j det E |ψ|²`. -/
def jVr (s : ℝ) : ℝ := N.X.j s * Dt N s * (ψ0 N s ^ 2 + ψ1 N s ^ 2)

/-- The primitive `Q = ρ Y·h⁻¹Y = ½(r²)'|ψ|²`. -/
def Qp (s : ℝ) : ℝ := N.X.P s * (ψ0 N s ^ 2 + ψ1 N s ^ 2)

lemma Dt_eq (s : ℝ) : Dt N s = N.X.ρ s := N.wedge_x_y s

lemma Dt_pos {s : ℝ} (hs : 0 ≤ s) : 0 < Dt N s := by rw [Dt_eq]; exact N.X.ρ_pos hs

/-! ## Pointwise algebra -/

lemma x_apply (s : ℝ) (m : Fin 2) : N.x s m = ofPM (N.X.α s) (N.X.β s) 0 m := rfl
lemma y_apply (s : ℝ) (m : Fin 2) : N.y s m = ofPM (N.X.α s) (N.X.β s) 1 m := rfl
lemma x₁_apply (s : ℝ) (m : Fin 2) : N.x₁ s m = ofPM (N.X.α₁ s) (N.X.β₁ s) 0 m := rfl
lemma y₁_apply (s : ℝ) (m : Fin 2) : N.y₁ s m = ofPM (N.X.α₁ s) (N.X.β₁ s) 1 m := rfl

/-- `(det E)' = 2P`: `x'∧y + x∧y' = 2 Re(ᾱα' - β̄β')`. -/
lemma two_P (s : ℝ) : 2 * N.X.P s = wedge (N.x₁ s) (N.y s) + wedge (N.x s) (N.y₁ s) := by
  simp only [wedge, x_apply, y_apply, x₁_apply, y₁_apply, ShearRay.P, ofPM, Complex.sub_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- `x∧x' + y∧y' = -2 Im(ᾱα' - β̄β')`. -/
lemma par_eq (s : ℝ) : wedge (N.x s) (N.x₁ s) + wedge (N.y s) (N.y₁ s) =
    -2 * ((starRingEnd ℂ) (N.X.α s) * N.X.α₁ s - (starRingEnd ℂ) (N.X.β s) * N.X.β₁ s).im := by
  simp only [wedge, x_apply, y_apply, x₁_apply, y₁_apply, ofPM, Complex.sub_im,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- **`eq:parallel` in rows**: `x∧x' + y∧y' = 0` off the break. -/
lemma par {s : ℝ} (hs : 0 < s) (hsT : s ≠ N.X.T) :
    wedge (N.x s) (N.x₁ s) + wedge (N.y s) (N.y₁ s) = 0 := by
  rw [par_eq]
  rcases lt_or_gt_of_ne hsT with h | h
  · rw [N.X.hcof s ⟨hs, h⟩]; ring
  · rw [N.X.hαtail s h.le, N.X.hβtail s h.le, N.X.α₁_tail h.le]; simp

lemma P₁_eq (s : ℝ) : N.X.P₁ s = wedge (N.x₁ s) (N.y₁ s) - N.X.j s * Dt N s := by
  rw [Dt_eq, ShearRay.P₁]
  have := NonzeroImpactRay.wedge_ofPM (N.X.α₁ s) (N.X.β₁ s)
  rw [show N.x₁ s = fun j => ofPM (N.X.α₁ s) (N.X.β₁ s) 0 j from rfl,
    show N.y₁ s = fun j => ofPM (N.X.α₁ s) (N.X.β₁ s) 1 j from rfl, this]

/-! ## Derivatives off the break -/

section Deriv

variable {N} {s : ℝ} (hs : 0 < s) (hsT : s ≠ N.X.T)
include hs hsT

lemma hasDerivAt_x : HasDerivAt N.x (N.x₁ s) s := N.hasDerivAt_row (i := 0) hs.le hsT
lemma hasDerivAt_y : HasDerivAt N.y (N.y₁ s) s := N.hasDerivAt_row (i := 1) hs.le hsT

omit hsT in
lemma hasDerivAt_Yv : HasDerivAt (Yv N) (N.d • (k N.a (N.R s) • N.x s)) s :=
  (hasDerivAt_Ix N.hr N.continuousOn_x hs).const_smul N.d

lemma hasDerivAt_Dt : HasDerivAt (Dt N)
    (wedge (N.x₁ s) (N.y s) + wedge (N.x s) (N.y₁ s)) s :=
  NonzeroImpactRay.hasDerivAt_wedge (hasDerivAt_x hs hsT) (hasDerivAt_y hs hsT)

/-- `ψ₀' = d k_a - (Aᵀψ)₀`. -/
lemma hasDerivAt_ψ0 : HasDerivAt (ψ0 N) (N.d * k N.a (N.R s) - B0 N s) s := by
  have hD := Dt_pos N hs.le
  have hnum := NonzeroImpactRay.hasDerivAt_wedge (hasDerivAt_Yv (N := N) hs) (hasDerivAt_y hs hsT)
  have h := hnum.div (hasDerivAt_Dt hs hsT) hD.ne'
  refine h.congr_deriv ?_
  simp only [B0, a00, a10, ψ0, ψ1, wedge_smul_left]
  have hDd : Dt N s = wedge (N.x s) (N.y s) := rfl
  rw [hDd] at hD ⊢
  field_simp
  simp only [wedge, Yv, Pi.smul_apply, smul_eq_mul]
  ring_nf

/-- `ψ₁' = -(Aᵀψ)₁`. -/
lemma hasDerivAt_ψ1 : HasDerivAt (ψ1 N) (-B1 N s) s := by
  have hD := Dt_pos N hs.le
  have hnum := NonzeroImpactRay.hasDerivAt_wedge (hasDerivAt_x hs hsT) (hasDerivAt_Yv (N := N) hs)
  have h := hnum.div (hasDerivAt_Dt hs hsT) hD.ne'
  refine h.congr_deriv ?_
  simp only [B1, a01, a11, ψ0, ψ1]
  have hDd : Dt N s = wedge (N.x s) (N.y s) := rfl
  rw [hDd] at hD ⊢
  field_simp
  simp only [wedge, Yv, Pi.smul_apply, smul_eq_mul]
  ring_nf

omit hs hsT in
/-- `(r²)' = 2P = det E tr A`. -/
lemma e2 (hD : Dt N s ≠ 0) : 2 * N.X.P s = Dt N s * (a00 N s + a11 N s) := by
  rw [two_P]
  simp only [a00, a11]
  field_simp

omit hs hsT in
/-- `P' = det E' - j det E = det E (det A - j)`. -/
lemma e3 (hD : Dt N s ≠ 0) :
    N.X.P₁ s = Dt N s * (a00 N s * a11 N s - a01 N s * a10 N s) - N.X.j s * Dt N s := by
  rw [P₁_eq]
  simp only [a00, a11, a01, a10]
  have hDd : Dt N s = wedge (N.x s) (N.y s) := rfl
  rw [hDd] at hD ⊢
  field_simp
  simp only [wedge]
  ring

omit hs hsT in
/-- `ξ = ¼r²|X|² + X·cof(E')Y` with `X·cof(E')Y = det E (X·cof(A)ψ)`. -/
lemma e4 (hD : Dt N s ≠ 0) : N.xi s = N.d ^ 2 * k N.a (N.R s) ^ 2 * Dt N s / 4 +
    N.d * k N.a (N.R s) * Dt N s * (a11 N s * ψ0 N s - a10 N s * ψ1 N s) := by
  simp only [NonzeroImpactRay.xi, a11, a10, ψ0, ψ1]
  have hDd : Dt N s = wedge (N.x s) (N.y s) := rfl
  rw [hDd] at hD ⊢
  field_simp
  simp only [wedge, Yv, Pi.smul_apply, smul_eq_mul]
  ring

/-- `eq:parallel`: `det E (a₀₁ - a₁₀) = x∧x' + y∧y' = 0`. -/
lemma e5 : Dt N s * (a01 N s - a10 N s) = 0 := by
  have hD := (Dt_pos N hs.le).ne'
  have h : Dt N s * (a01 N s - a10 N s) = wedge (N.x s) (N.x₁ s) + wedge (N.y s) (N.y₁ s) := by
    simp only [a01, a10]
    field_simp
    simp only [wedge]
    ring
  rw [h, par N hs hsT]

/-- **`eq:rho` along a rotating sheared generator**: off the break,
`Q' = ξ - (|𝔴_*|² + j r²|V|²_q)`. -/
theorem hasDerivAt_Qp : HasDerivAt (Qp N) (N.xi s - (wstSq N s + jVr N s)) s := by
  have hD := (Dt_pos N hs.le).ne'
  have hP := N.X.hasDerivAt_P hs hsT
  have h0 := hasDerivAt_ψ0 hs hsT
  have h1 := hasDerivAt_ψ1 hs hsT
  have h := hP.fun_mul ((h0.fun_pow 2).fun_add (h1.fun_pow 2))
  refine h.congr_deriv ?_
  have q2 := e2 (N := N) (s := s) hD
  have q3 := e3 (N := N) (s := s) hD
  have q4 := e4 (N := N) (s := s) hD
  have q5 := e5 hs hsT
  simp only [wstSq, jVr, B0, B1, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
  linear_combination (ψ0 N s ^ 2 + ψ1 N s ^ 2) * q3 +
    (ψ0 N s * (N.d * k N.a (N.R s) - (a00 N s * ψ0 N s + a10 N s * ψ1 N s)) -
      ψ1 N s * (a01 N s * ψ0 N s + a11 N s * ψ1 N s)) * q2 - q4 +
    (-a00 N s * ψ0 N s * ψ1 N s + a01 N s * ψ0 N s ^ 2 - a10 N s * ψ1 N s ^ 2 +
      a11 N s * ψ0 N s * ψ1 N s) * q5

end Deriv

/-! ## Integration across the break -/

lemma contOn_Ici_of_Icc {φ : ℝ → ℝ} (h : ∀ X, 0 ≤ X → ContinuousOn φ (Icc 0 X)) :
    ContinuousOn φ (Ici 0) := fun s hs => by
  have hs' : (0:ℝ) ≤ s := hs
  have h1 := h (s + 1) (by linarith) s ⟨hs', by linarith⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

lemma continuousOn_Yv : ContinuousOn (Yv N) (Ici 0) := by
  have h : ContinuousOn (Ix N.a N.R N.x) (Ici 0) := by
    rw [continuousOn_pi]
    intro m
    exact contOn_Ici_of_Icc fun X hX =>
      (continuous_apply m).comp_continuousOn (cont_Ix N.hr N.continuousOn_x hX)
  show ContinuousOn (fun s => N.d • Ix N.a N.R N.x s) (Ici 0)
  exact h.const_smul N.d

lemma continuousOn_Dt : ContinuousOn (Dt N) (Ici 0) :=
  contOn_wedge N.continuousOn_x N.continuousOn_y

lemma continuousOn_ψ0 : ContinuousOn (ψ0 N) (Ici 0) :=
  (contOn_wedge (continuousOn_Yv N) N.continuousOn_y).div (continuousOn_Dt N)
    fun _ hs => (Dt_pos N hs).ne'

lemma continuousOn_ψ1 : ContinuousOn (ψ1 N) (Ici 0) :=
  (contOn_wedge N.continuousOn_x (continuousOn_Yv N)).div (continuousOn_Dt N)
    fun _ hs => (Dt_pos N hs).ne'

lemma continuousOn_Qp : ContinuousOn (Qp N) (Ici 0) :=
  N.X.continuousOn_P.mul (((continuousOn_ψ0 N).pow 2).add ((continuousOn_ψ1 N).pow 2))

lemma Qp_zero : Qp N 0 = 0 := by
  have hY : Yv N 0 = 0 := by simp [Yv, Ix_zero]
  simp [Qp, ψ0, ψ1, hY, wedge]

/-- The integrand `|𝔴_*|² + j r²|V|²_q` is continuous on `[0, T]`. -/
lemma continuousOn_rho_in : ContinuousOn (fun s => wstSq N s + jVr N s) (Icc 0 N.X.T) := by
  have hS : Icc 0 N.X.T ⊆ Ici 0 := Icc_subset_Ici_self
  have hx := N.continuousOn_x.mono hS
  have hy := N.continuousOn_y.mono hS
  have hx₁ : ContinuousOn N.x₁ (Icc 0 N.X.T) := N.continuousOn_row₁_in 0
  have hy₁ : ContinuousOn N.y₁ (Icc 0 N.X.T) := N.continuousOn_row₁_in 1
  have hD := (continuousOn_Dt N).mono hS
  have hne : ∀ s ∈ Icc 0 N.X.T, Dt N s ≠ 0 := fun s hs => (Dt_pos N hs.1).ne'
  have h0 := (continuousOn_ψ0 N).mono hS
  have h1 := (continuousOn_ψ1 N).mono hS
  have c00 : ContinuousOn (a00 N) (Icc 0 N.X.T) := (contOn_wedge hx₁ hy).div hD hne
  have c01 : ContinuousOn (a01 N) (Icc 0 N.X.T) := (contOn_wedge hx hx₁).div hD hne
  have c10 : ContinuousOn (a10 N) (Icc 0 N.X.T) := (contOn_wedge hy₁ hy).div hD hne
  have c11 : ContinuousOn (a11 N) (Icc 0 N.X.T) := (contOn_wedge hx hy₁).div hD hne
  have cB0 : ContinuousOn (B0 N) (Icc 0 N.X.T) := (c00.mul h0).add (c10.mul h1)
  have cB1 : ContinuousOn (B1 N) (Icc 0 N.X.T) := (c01.mul h0).add (c11.mul h1)
  have hk := (continuousOn_k N.hr).mono hS
  have cW : ContinuousOn (wstSq N) (Icc 0 N.X.T) :=
    hD.mul ((((continuousOn_const.mul hk).div_const 2).sub cB0).pow 2 |>.add (cB1.pow 2))
  have cJ : ContinuousOn (jVr N) (Icc 0 N.X.T) :=
    (N.X.hjc.mul hD).mul ((h0.pow 2).add (h1.pow 2))
  exact cW.add cJ

/-- The tail form of the integrand: `(s + u)²((d k_a/2 - Y₀/(s + u)²)² + (Y₁/(s + u)²)²)`. -/
def rhoT (s : ℝ) : ℝ := (s + N.X.u) ^ 2 * ((N.d * k N.a (N.R s) / 2 -
  Yv N s 0 / (s + N.X.u) ^ 2) ^ 2 + (Yv N s 1 / (s + N.X.u) ^ 2) ^ 2)

lemma tail_rows {s : ℝ} (hs : N.X.T ≤ s) :
    N.x s = ![s + N.X.u, 0] ∧ N.y s = ![0, s + N.X.u] := by
  have hx := N.row_tail' (i := 0) hs
  have hy := N.row_tail' (i := 1) hs
  constructor
  · show N.path.row 0 s = _
    rw [hx]; funext m; fin_cases m <;> simp [Matrix.one_apply]
  · show N.path.row 1 s = _
    rw [hy]; funext m; fin_cases m <;> simp [Matrix.one_apply]

lemma rho_tail {s : ℝ} (hs : N.X.T < s) : wstSq N s + jVr N s = rhoT N s := by
  obtain ⟨hx, hy⟩ := tail_rows N hs.le
  have hx₁ : N.x₁ s = ![1, 0] := by
    rw [show N.x₁ s = N.path.row₁ 0 s from rfl, N.row₁_tail hs]
    funext m; fin_cases m <;> simp [erow, Matrix.one_apply]
  have hy₁ : N.y₁ s = ![0, 1] := by
    rw [show N.y₁ s = N.path.row₁ 1 s from rfl, N.row₁_tail hs]
    funext m; fin_cases m <;> simp [erow, Matrix.one_apply]
  have hσ : 0 < s + N.X.u := by linarith [N.X.hTu]
  simp only [wstSq, jVr, B0, B1, a00, a01, a10, a11, ψ0, ψ1, Dt, rhoT, hx, hy, hx₁, hy₁,
    N.X.hjtail s hs, wedge]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

lemma continuousOn_rhoT : ContinuousOn (rhoT N) (Ici N.X.T) := by
  have hS : Ici N.X.T ⊆ Ici 0 := Ici_subset_Ici.2 N.X.hT.le
  have hσ : ∀ s ∈ Ici N.X.T, (s + N.X.u) ^ 2 ≠ 0 := fun s hs => by
    have : 0 < s + N.X.u := by have : N.X.T ≤ s := hs; linarith [N.X.hTu]
    positivity
  have hk := (continuousOn_k N.hr).mono hS
  have hY := (continuousOn_Yv N).mono hS
  have hY0 : ContinuousOn (fun s => Yv N s 0) (Ici N.X.T) := (continuous_apply 0).comp_continuousOn hY
  have hY1 : ContinuousOn (fun s => Yv N s 1) (Ici N.X.T) := (continuous_apply 1).comp_continuousOn hY
  have hσc : ContinuousOn (fun s : ℝ => (s + N.X.u) ^ 2) (Ici N.X.T) := by fun_prop
  exact hσc.mul ((((continuousOn_const.mul hk).div_const 2).sub (hY0.div hσc hσ)).pow 2 |>.add
    ((hY1.div hσc hσ).pow 2))

lemma Qp_tail {S : ℝ} (hS : N.X.T ≤ S) :
    Qp N S = (Yv N S 0 ^ 2 + Yv N S 1 ^ 2) * (S + N.X.u)⁻¹ := by
  obtain ⟨hx, hy⟩ := tail_rows N hS
  have hσ : 0 < S + N.X.u := by linarith [N.X.hTu]
  simp only [Qp, ψ0, ψ1, Dt, hx, hy, N.X.P_tail hS, wedge, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

lemma tendsto_Qp : Tendsto (Qp N) atTop (𝓝 0) := by
  have hY : ∀ m, Tendsto (fun S => Yv N S m) atTop (𝓝 (N.d * N.Tm 0 m)) := fun m => by
    have := (N.tendsto_Ix m).const_mul N.d
    simpa [Yv] using this
  have hinv : Tendsto (fun S : ℝ => (S + N.X.u)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h := (((hY 0).pow 2).add ((hY 1).pow 2)).mul hinv
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with S hS
  rw [Qp_tail N hS]

/-- **`eq:rho` integrated along a general rotating sheared generator**:
`Ξ = lim_{S→∞} ∫_0^S (|𝔴_*|² + j r²|V|²_q)`, the primitive `Q = ½(r²)'|ψ|²` being continuous
across the break, zero at the vertex and vanishing at infinity. -/
theorem rho_general :
    Tendsto (fun S => ∫ s in (0:ℝ)..S, (wstSq N s + jVr N s)) atTop (𝓝 N.Xi) := by
  have hT := N.X.hT
  have hFi : ∀ S, N.X.T ≤ S → IntervalIntegrable (fun s => wstSq N s + jVr N s) volume 0 S :=
    fun S hS => N.intervalIntegrable_pieces hS (continuousOn_rho_in N) (continuousOn_rhoT N)
      fun s hs => rho_tail N hs
  have hQc := continuousOn_Qp N
  have hFTC : ∀ S, N.X.T ≤ S → ∫ s in (0:ℝ)..S, (wstSq N s + jVr N s) =
      (∫ s in (0:ℝ)..S, N.xi s) - Qp N S := by
    intro S hS
    have hS0 : (0:ℝ) ≤ S := le_trans hT.le hS
    have ii : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ S → IntervalIntegrable
        (fun s => N.xi s - (wstSq N s + jVr N s)) volume u v :=
      fun hu huv hvS => ((N.ii_xi hS).sub (hFi S hS)).mono_set (by
        rw [uIcc_of_le huv, uIcc_of_le hS0]; exact Icc_subset_Icc hu hvS)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
      (hQc.mono Icc_subset_Ici_self) (fun s hs => hasDerivAt_Qp hs.1 hs.2.ne)
      (ii le_rfl hT.le hS)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
      (hQc.mono fun t ht => le_trans hT.le ht.1)
      (fun s hs => hasDerivAt_Qp (lt_trans hT hs.1) hs.1.ne') (ii hT.le hS le_rfl)
    have hsum := intervalIntegral.integral_add_adjacent_intervals (ii le_rfl hT.le hS)
      (ii hT.le hS le_rfl)
    rw [h1, h2, Qp_zero] at hsum
    rw [intervalIntegral.integral_sub (N.ii_xi hS) (hFi S hS)] at hsum
    linarith
  have hXi : Tendsto (fun S => ∫ s in (0:ℝ)..S, N.xi s) atTop (𝓝 N.Xi) := by
    have h := N.tendsto_Xi
    rwa [← h.limUnder_eq] at h
  have hlim := hXi.sub (tendsto_Qp N)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop N.X.T] with S hS
  rw [hFTC S hS]

/-- **`eq:rho` with integrability**: whenever `|𝔴_*|² + j r²|V|²_q` is integrable on `(0, ∞)`,
`Ξ = ∫_0^∞ (|𝔴_*|² + j r²|V|²_q)`. -/
theorem Xi_eq_general (hint : IntegrableOn (fun s => wstSq N s + jVr N s) (Ioi 0)) :
    N.Xi = ∫ s in Ioi (0:ℝ), (wstSq N s + jVr N s) :=
  tendsto_nhds_unique (rho_general N) (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)

/-- `cof(∇X):E` is integrable along every generator. -/
lemma integrableOn_linI : IntegrableOn N.linI (Ioi 0) := by
  have k0 := N.integrableOn_kx 0
  have k1 := N.integrableOn_kx 1
  have K0 := N.integrableOn_Ky 0
  have K1 := N.integrableOn_Ky 1
  have h : IntegrableOn (fun s => N.H 0 0 * (Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s 1) +
      -N.H 0 1 * (Green.Kray N.a N.d N.R (lr N.a N.d N.R) s * N.y s 0) +
      N.H 1 1 * (k N.a (N.R s) * N.x s 0) + -N.H 1 0 * (k N.a (N.R s) * N.x s 1)) (Ioi 0) :=
    (((K1.const_mul _).fun_add (K0.const_mul _)).fun_add (k0.const_mul _)).fun_add
      (k1.const_mul _)
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [NonzeroImpactRay.linI, NonzeroImpactRay.rowOf, wedge]
  ring

/-- **`eq:nablaX` integrated, for every rotating sheared generator**:
`H₁∧𝒯₂ + 𝒯₁∧H₂ = ∫_0^∞ cof(∇X):E`. -/
theorem lin_eq_general : N.lin = ∫ s in Ioi (0:ℝ), N.linI s :=
  tendsto_nhds_unique N.tendsto_int_linI
    (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_linI N) tendsto_id)

end RotRay

end

end NullPenrose.Characteristic
