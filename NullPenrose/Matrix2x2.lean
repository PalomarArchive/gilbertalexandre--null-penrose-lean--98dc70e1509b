module

public import Mathlib

/-!
# Layer 1: `2 × 2` conformal algebra, the seam jump and the slot identities

A real `2 × 2` matrix acts on the oriented Euclidean plane `ℂ` by
`ξ ↦ N⁺ ξ + N⁻ ξ̄` (Section `sec:radial` of the manuscript), with
`N⁺ = (N₁₁ + N₂₂ + i(N₂₁ - N₁₂))/2` and `N⁻ = (N₁₁ - N₂₂ + i(N₂₁ + N₁₂))/2`.
-/

@[expose] public section

namespace NullPenrose.Matrix2x2

noncomputable section

open Complex Matrix

/-- Real `2 × 2` matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

/-- The complex-linear component `N⁺`. -/
def plus (N : M2) : ℂ := ⟨(N 0 0 + N 1 1) / 2, (N 1 0 - N 0 1) / 2⟩

/-- The complex-antilinear component `N⁻`. -/
def minus (N : M2) : ℂ := ⟨(N 0 0 - N 1 1) / 2, (N 1 0 + N 0 1) / 2⟩

/-- Identification of `ℝ²` with `ℂ`. -/
def toC (v : Fin 2 → ℝ) : ℂ := ⟨v 0, v 1⟩

/-- Positive rotation by `π/2`. -/
def J : M2 := !![0, -1; 1, 0]

/-- The cofactor matrix: the Frobenius gradient of the determinant, `cof N = (det N) N^{-T}`. -/
def cof (N : M2) : M2 := !![N 1 1, -N 1 0; -N 0 1, N 0 0]

/-- The Frobenius pairing `A : B = ∑ Aᵢⱼ Bᵢⱼ`. -/
def frob (A B : M2) : ℝ := ∑ i, ∑ j, A i j * B i j

lemma frob_apply (A B : M2) :
    frob A B = A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 := by
  simp [frob, Fin.sum_univ_two]; ring

/-- The action of `N` is `ξ ↦ N⁺ ξ + N⁻ ξ̄`. -/
theorem toC_mulVec (N : M2) (v : Fin 2 → ℝ) :
    toC (N *ᵥ v) = plus N * toC v + minus N * (starRingEnd ℂ) (toC v) := by
  apply Complex.ext <;>
    simp [toC, plus, minus, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `det N = |N⁺|² - |N⁻|²`. -/
theorem det_eq (N : M2) : N.det = normSq (plus N) - normSq (minus N) := by
  rw [Matrix.det_fin_two]; simp [plus, minus, normSq_apply]; ring

/-- Composition rule for the complex components: `(NM)⁺ = N⁺M⁺ + N⁻ conj M⁻`. -/
theorem plus_mul (N M : M2) :
    plus (N * M) = plus N * plus M + minus N * (starRingEnd ℂ) (minus M) := by
  apply Complex.ext <;>
    simp [plus, minus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Composition rule for the complex components: `(NM)⁻ = N⁺M⁻ + N⁻ conj M⁺`. -/
theorem minus_mul (N M : M2) :
    minus (N * M) = plus N * minus M + minus N * (starRingEnd ℂ) (plus M) := by
  apply Complex.ext <;>
    simp [plus, minus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem plus_smul (c : ℝ) (N : M2) : plus (c • N) = c * plus N := by
  apply Complex.ext <;> simp [plus] <;> ring

theorem minus_smul (c : ℝ) (N : M2) : minus (c • N) = c * minus N := by
  apply Complex.ext <;> simp [minus] <;> ring

theorem plus_add (N M : M2) : plus (N + M) = plus N + plus M := by
  apply Complex.ext <;> simp [plus] <;> ring

theorem minus_add (N M : M2) : minus (N + M) = minus N + minus M := by
  apply Complex.ext <;> simp [minus] <;> ring

/-- `N⁺` is invariant under simultaneous rotation of the frame on both sides. -/
theorem plus_conj_rot (N : M2) : plus (J * N * Jᵀ) = plus N := by
  apply Complex.ext <;>
    simp [plus, J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

/-! ## Cofactor and determinant -/

theorem cof_add (A B : M2) : cof (A + B) = cof A + cof B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cof] <;> ring

theorem cof_smul (c : ℝ) (A : M2) : cof (c • A) = c • cof A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cof]

theorem frob_cof_self (N : M2) : frob (cof N) N = 2 * N.det := by
  rw [frob_apply, Matrix.det_fin_two]; simp [cof]; ring

theorem frob_cof_comm (A B : M2) : frob (cof A) B = frob (cof B) A := by
  rw [frob_apply, frob_apply]; simp [cof]; ring

/-- `cof N = (det N) N^{-T}`, i.e. `cof N · Nᵀ = (det N) Id`. -/
theorem cof_mul_transpose (N : M2) : cof N * Nᵀ = N.det • (1 : M2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cof, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- The derivative of the determinant is the Frobenius pairing with the cofactor. -/
theorem hasDerivAt_det {E E' : ℝ → M2} {s : ℝ}
    (hE : ∀ i j, HasDerivAt (fun s => E s i j) (E' s i j) s) :
    HasDerivAt (fun s => (E s).det) (frob (cof (E s)) (E' s)) s := by
  have e : (fun s => (E s).det) = fun s => E s 0 0 * E s 1 1 - E s 0 1 * E s 1 0 := by
    funext s; rw [Matrix.det_fin_two]
  rw [e]
  convert ((hE 0 0).mul (hE 1 1)).sub ((hE 0 1).mul (hE 1 0)) using 1
  rw [frob_apply]; simp [cof]; ring

/-- `(det E)'' = cof E : E'' + 2 det E'`. -/
theorem hasDerivAt_det_second {E E' E'' : ℝ → M2} {s : ℝ}
    (hE : ∀ i j, HasDerivAt (fun s => E s i j) (E' s i j) s)
    (hE' : ∀ i j, HasDerivAt (fun s => E' s i j) (E'' s i j) s) :
    HasDerivAt (fun s => frob (cof (E s)) (E' s))
      (frob (cof (E s)) (E'' s) + 2 * (E' s).det) s := by
  have e : (fun s => frob (cof (E s)) (E' s)) = fun s =>
      E s 1 1 * E' s 0 0 + (-E s 1 0) * E' s 0 1 + (-E s 0 1) * E' s 1 0 +
        E s 0 0 * E' s 1 1 := by
    funext s; rw [frob_apply]; simp [cof]
  rw [e]
  have := ((((hE 1 1).mul (hE' 0 0)).add (((hE 1 0).neg).mul (hE' 0 1))).add
    (((hE 0 1).neg).mul (hE' 1 0))).add ((hE 0 0).mul (hE' 1 1))
  convert this using 1
  rw [frob_apply, Matrix.det_fin_two]; simp [cof]; ring

/-! ## Symmetric trace-free matrices: the seam jump -/

/-- Symmetric and trace free. -/
def SymTF (S : M2) : Prop := S 0 1 = S 1 0 ∧ S 0 0 + S 1 1 = 0

/-- `J S J = S` for symmetric trace-free `S`. -/
theorem J_mul_mul_J {S : M2} (hS : SymTF S) : J * S * J = S := by
  obtain ⟨h1, h2⟩ := hS
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> linarith

/-- `S⁺ = 0` for symmetric trace-free `S`. -/
theorem plus_eq_zero {S : M2} (hS : SymTF S) : plus S = 0 := by
  obtain ⟨h1, h2⟩ := hS
  apply Complex.ext <;> simp [plus] <;> linarith

theorem SymTF.smul {S : M2} (hS : SymTF S) (c : ℝ) : SymTF (c • S) := by
  obtain ⟨h1, h2⟩ := hS
  refine ⟨by simp [h1], ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul]; rw [← mul_add, h2, mul_zero]

/-- The seam jump in the special case `E = R₁ Id` at the join (the appended round end): with
`[E'] = R₁ [B]` and `[B]` symmetric and trace free, `[𝓛E] = J [E'] J ∇T = R₁ [B] ∇T`. The
general coframe case is `seam_jump_general`. -/
theorem seam_jump {B : M2} (hB : SymTF B) (R₁ : ℝ) (v : Fin 2 → ℝ) :
    (J * (R₁ • B) * J) *ᵥ v = R₁ • (B *ᵥ v) := by
  rw [J_mul_mul_J (hB.smul R₁), Matrix.smul_mulVec]

/-- The seam jump for a general coframe `E` (`lem:transport`): for `S` symmetric and trace
free, `J (S E) J = S cof E`, so `[𝓛E] = S cof(E) ∇T`. -/
theorem seam_jump_general {S : M2} (hS : SymTF S) (E : M2) :
    J * (S * E) * J = S * cof E := by
  obtain ⟨h1, h2⟩ := hS
  have h2' : S 1 1 = -S 0 0 := by linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [J, cof, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h1, h2'] <;>
    ring

/-- No Dirac atom in `A₀ = (𝓙E)⁺`: the atom `[E'] δ_T` of `E''`, multiplied on the right by
`E⁻¹ = R₁⁻¹ Id`, is symmetric trace free, so its complex-linear part vanishes. -/
theorem no_atom {B : M2} (hB : SymTF B) (c : ℝ) : plus (c • B) = 0 :=
  plus_eq_zero (hB.smul c)

/-- More generally the complex-linear part of `S E` for `S` symmetric trace free and `E`
conformal (`E⁻ = 0`) vanishes. -/
theorem plus_symTF_mul_conformal {S E : M2} (hS : SymTF S) (hE : minus E = 0) :
    plus (S * E) = 0 := by
  rw [plus_mul, plus_eq_zero hS, hE]; simp

/-! ## The slot identities `eq:slots` -/

/-- For symmetric `S`, the complex-linear part is real: `S⁺ = tr S / 2`. -/
lemma plus_of_symm {S : M2} (hS : S 0 1 = S 1 0) : plus S = ((S 0 0 + S 1 1) / 2 : ℝ) := by
  apply Complex.ext <;> simp [plus, hS]

/-- `eq:slots`, first identity: if `W = S E` with `S` symmetric of trace `-2j`, then
`A₀ = μ̄ B₀ - j(1 - |μ|²) α` where `α = E⁺`, `β = E⁻`, `μ = β/α`, `A₀ = W⁺`, `B₀ = W⁻`. -/
theorem slots_A0 (E S : M2) (j : ℝ) (hα : plus E ≠ 0) (hS : S 0 1 = S 1 0)
    (htr : S 0 0 + S 1 1 = -2 * j) :
    plus (S * E) = (starRingEnd ℂ) (minus E / plus E) * minus (S * E) -
      (j * (1 - normSq (minus E / plus E)) : ℝ) * plus E := by
  rw [plus_mul, minus_mul, plus_of_symm hS, htr]
  set α := plus E
  set β := minus E
  set m := minus S
  have hαc : (starRingEnd ℂ) α ≠ 0 := by simpa using hα
  have hn : (normSq (β / α) : ℂ) = β / α * (starRingEnd ℂ) (β / α) := by
    rw [Complex.mul_conj]
  push_cast
  rw [hn, map_div₀]
  field_simp
  ring

/-- The shear `σ² = tr((B - ρ Id)²)/2` of a symmetric `B` equals `|B⁻|²`. -/
def shearSq (B : M2) : ℝ :=
  ((B - ((B 0 0 + B 1 1) / 2) • (1 : M2)) * (B - ((B 0 0 + B 1 1) / 2) • (1 : M2))).trace / 2

theorem shearSq_eq {B : M2} (hB : B 0 1 = B 1 0) : shearSq B = normSq (minus B) := by
  simp [shearSq, minus, normSq_apply, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    hB]
  ring

/-- `eq:slots`, second identity (`σ = |μ'|/η`): if `E' = B E` with `B` symmetric and
`det E > 0`, then with `μ = β/α`, `η = 1 - |μ|²` and `μ' = (β'α - βα')/α²`,
`σ² = |μ'|²/η²`. -/
theorem slots_sigma (E B : M2) (hB : B 0 1 = B 1 0) (hdet : 0 < E.det) :
    normSq (minus B) =
      normSq ((minus (B * E) * plus E - minus E * plus (B * E)) / plus E ^ 2) /
        (1 - normSq (minus E / plus E)) ^ 2 := by
  have hdet' := hdet
  rw [det_eq] at hdet'
  set α := plus E
  set β := minus E
  have hα : α ≠ 0 := by
    intro h0; rw [h0] at hdet'; simp at hdet'; linarith [normSq_nonneg β]
  have hnα : 0 < normSq α := normSq_pos.2 hα
  have key : minus (B * E) * α - β * plus (B * E) =
      minus B * ((normSq α - normSq β : ℝ) : ℂ) := by
    rw [minus_mul, plus_mul, plus_of_symm hB]
    push_cast
    rw [← Complex.mul_conj α, ← Complex.mul_conj β]
    ring
  rw [key, map_div₀, map_mul, normSq_ofReal, map_pow, map_div₀]
  have hne : normSq α - normSq β ≠ 0 := by linarith
  field_simp

/-- Calculus form of `σ = |μ'|/η`: along a family of coframes with `E' = BE`, the quotient
`μ = β/α` is differentiable with derivative `(β'α - βα')/α²`. -/
theorem hasDerivAt_mu {α β : ℝ → ℂ} {α' β' : ℂ} {s : ℝ} (hα : HasDerivAt α α' s)
    (hβ : HasDerivAt β β' s) (h0 : α s ≠ 0) :
    HasDerivAt (fun s => β s / α s) ((β' * α s - β s * α') / α s ^ 2) s :=
  hβ.div hα h0

end

end NullPenrose.Matrix2x2
