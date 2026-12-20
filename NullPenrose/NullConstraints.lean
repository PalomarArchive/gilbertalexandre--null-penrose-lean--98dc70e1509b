module

public import NullPenrose.NonzeroImpactAndBalance
public import NullPenrose.ChargedPenrose

/-!
# Coordinate null constraints: `lem:eta`, the torsion step, and the balance and charge data

* **Cartan formalism in a chart (`lem:eta`).** On a coordinate chart of the label sphere, a
  `q`-orthonormal coframe `θⁱ = Θᵢₐ dxᵃ` (the rows of `Θ = ΦE`, with `Φ` a round orthonormal
  coframe and `E` the parallel coframe of `eq:parallel`) has the explicit connection form
  `ω = (dθ⁰/vol) θ⁰ + (dθ¹/vol) θ¹` (`conn`), the unique one-form with the first structure
  equations `dθ⁰ = ω ∧ θ¹`, `dθ¹ = -ω ∧ θ⁰` (`structure_eq`, `conn_unique`); `ω = q(∇e₀, e₁)`,
  so `η = ω - ω_γ` is the relative connection form of `lem:eta` and `eq:gb` is the difference of
  the second structure equations. Along the generators `θ' = Sθ` with `S` the symmetric shape
  operator in the frame (`E' = EB`), and **`eq:etaprime`** holds:
  `η' = -*_q(div_q B - dθ)` (`eta_prime`), with `div_q B` computed from the frame derivatives of
  `S` and the connection.
* **`eq:etaint` ← momentum constraint.** Under `eq:mom` (`w' + θw = -div_q B + dθ + J_m`),
  `(η - *_q w)' = ι_{2Bq⁻¹w - q⁻¹J_m} dA_q` (`eta_sub_star_prime`), whose integration from
  infinity is `eq:etaint` (`NonzeroImpactAndBalance.etaint` performs it through the break).
* **The torsion step `eq:etaint` → `eq:transport`.** The sky-valued one-form `E = Σ 𝔢ᵢ θⁱ`
  satisfies `d^∇E = -η ∧ JE` exactly when the two coframes satisfy their structure equations
  (`torsion_eq`), and `η = ι_ξ dΩ_γ` then gives `ℒE = -J d^∇E/dΩ_γ = Eξ` (`torsion_transport`);
  with `ξ = h⁻¹w - ∫_s^∞(2Bh⁻¹w - h⁻¹J_m)` this is `eq:transport` (`transport_of_etaint`).
-/

@[expose] public section

namespace NullPenrose.NullConstraints

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Matrix2x2

/-! ## 1. Cartan structure equations of a coframe in a chart -/

section Cartan

/-- The coefficient of `dx⁰ ∧ dx¹` in `dθⁱ`: `∂₀Θᵢ₁ - ∂₁Θᵢ₀`, from the coordinate derivatives
`Θ₀ = ∂₀Θ`, `Θ₁ = ∂₁Θ`. -/
def cdθ (Θ₀ Θ₁ : M2) (i : Fin 2) : ℝ := Θ₀ i 1 - Θ₁ i 0

/-- The wedge of two one-forms, as the coefficient of `dx⁰ ∧ dx¹`. -/
def wedgeC (α β : Fin 2 → ℝ) : ℝ := α 0 * β 1 - α 1 * β 0

/-- The connection form `ω = q(∇e₀, e₁)` of the orthonormal coframe with rows `Θ`:
`ω_b = (dθ⁰ Θ₀_b + dθ¹ Θ₁_b)/det Θ`. -/
def conn (Θ Θ₀ Θ₁ : M2) (b : Fin 2) : ℝ :=
  (cdθ Θ₀ Θ₁ 0 * Θ 0 b + cdθ Θ₀ Θ₁ 1 * Θ 1 b) / Θ.det

/-- The coordinate one-form with components `(Θᵢ₀, Θᵢ₁)`, i.e. the row `θⁱ`. -/
def row (Θ : M2) (i : Fin 2) : Fin 2 → ℝ := fun a => Θ i a

/-- **The first structure equations** `dθ⁰ = ω ∧ θ¹`, `dθ¹ = -ω ∧ θ⁰`. -/
theorem structure_eq {Θ Θ₀ Θ₁ : M2} (hdet : Θ.det ≠ 0) :
    cdθ Θ₀ Θ₁ 0 = wedgeC (conn Θ Θ₀ Θ₁) (row Θ 1) ∧
      cdθ Θ₀ Θ₁ 1 = -wedgeC (conn Θ Θ₀ Θ₁) (row Θ 0) := by
  constructor <;>
  · simp only [wedgeC, conn, row]
    field_simp
    rw [Matrix.det_fin_two]
    ring

/-- **Uniqueness of the connection form**: the structure equations determine `ω`. -/
theorem conn_unique {Θ Θ₀ Θ₁ : M2} (hdet : Θ.det ≠ 0) {ω : Fin 2 → ℝ}
    (h0 : cdθ Θ₀ Θ₁ 0 = wedgeC ω (row Θ 1)) (h1 : cdθ Θ₀ Θ₁ 1 = -wedgeC ω (row Θ 0)) :
    ω = conn Θ Θ₀ Θ₁ := by
  simp only [cdθ, wedgeC, row] at h0 h1
  funext b
  simp only [conn, cdθ]
  rw [eq_div_iff hdet, Matrix.det_fin_two]
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · linear_combination (-(Θ 0 0)) * h0 + (-(Θ 1 0)) * h1
  · linear_combination (-(Θ 0 1)) * h0 + (-(Θ 1 1)) * h1

/-- The inverse coframe (the orthonormal frame `eⱼ` in coordinates): `Θ⁻¹ = adj Θ/det Θ`. -/
def tinv (Θ : M2) (a j : Fin 2) : ℝ := cof Θ j a / Θ.det

/-- The frame value `α(eⱼ) = Σₐ αₐ (Θ⁻¹)ₐⱼ` of a coordinate one-form. -/
def evF (Θ : M2) (α : Fin 2 → ℝ) (j : Fin 2) : ℝ := α 0 * tinv Θ 0 j + α 1 * tinv Θ 1 j

/-- The Hodge star of `q`: `*_q α = α(e₀) θ¹ - α(e₁) θ⁰`, in coordinate components. -/
def starC (Θ : M2) (α : Fin 2 → ℝ) (b : Fin 2) : ℝ :=
  evF Θ α 0 * Θ 1 b - evF Θ α 1 * Θ 0 b

/-- `ι_X dA_q = X⁰ θ¹ - X¹ θ⁰` for a vector with frame components `X`. -/
def iotaC (Θ : M2) (X : Fin 2 → ℝ) (b : Fin 2) : ℝ := X 0 * Θ 1 b - X 1 * Θ 0 b

/-- The derivative `eⱼ(f) = Σₐ (Θ⁻¹)ₐⱼ ∂ₐ f` of a function with coordinate partials
`(f₀, f₁)` along the frame vector `eⱼ`. -/
def fder (Θ : M2) (f₀ f₁ : ℝ) (j : Fin 2) : ℝ := tinv Θ 0 j * f₀ + tinv Θ 1 j * f₁

/-- The frame values `ω(eⱼ) = dθʲ/vol`. -/
def omF (Θ Θ₀ Θ₁ : M2) (j : Fin 2) : ℝ := cdθ Θ₀ Θ₁ j / Θ.det

/-- The frame components of `div_q B - dθ`, for `B` with symmetric frame matrix `S` (so
`Beⱼ = Σᵢ Sᵢⱼ eᵢ`) and coordinate derivatives `S₀ = ∂₀S`, `S₁ = ∂₁S`:
`(div_q B)ₖ = Σⱼ q((∇_{eⱼ}B)eₖ, eⱼ)` with `∇e₀ = ω e₁`, `∇e₁ = -ω e₀`, and `θ = tr S`. -/
def betaF (Θ Θ₀ Θ₁ S S₀ S₁ : M2) (k : Fin 2) : ℝ :=
  if k = 0 then
    fder Θ (S₀ 1 0) (S₁ 1 0) 1 - fder Θ (S₀ 1 1) (S₁ 1 1) 0 +
      omF Θ Θ₀ Θ₁ 1 * (S 0 0 - S 1 1) - 2 * omF Θ Θ₀ Θ₁ 0 * S 0 1
  else
    fder Θ (S₀ 0 1) (S₁ 0 1) 0 - fder Θ (S₀ 0 0) (S₁ 0 0) 1 +
      2 * omF Θ Θ₀ Θ₁ 1 * S 0 1 + omF Θ Θ₀ Θ₁ 0 * (S 0 0 - S 1 1)

/-- The coordinate components of `div_q B - dθ = Σₖ βₖ θᵏ`. -/
def betaC (Θ Θ₀ Θ₁ S S₀ S₁ : M2) (a : Fin 2) : ℝ :=
  betaF Θ Θ₀ Θ₁ S S₀ S₁ 0 * Θ 0 a + betaF Θ Θ₀ Θ₁ S S₀ S₁ 1 * Θ 1 a

/-- The value of `-*_q β` for `β = Σ βₖ θᵏ`: `β₁ θ⁰ - β₀ θ¹`. -/
def negStarBeta (Θ Θ₀ Θ₁ S S₀ S₁ : M2) (b : Fin 2) : ℝ :=
  betaF Θ Θ₀ Θ₁ S S₀ S₁ 1 * Θ 0 b - betaF Θ Θ₀ Θ₁ S S₀ S₁ 0 * Θ 1 b

end Cartan

/-! ## 2. Transport along the generators: `eq:etaprime` and `eq:etaint` -/

section Transport

/-- **A coframe transported along the generators of a null hypersurface**, at a fixed point of
a label chart, as functions of the affine parameter `s`. `Θ` is a `q`-orthonormal coframe
(`θ = ΦE` for a parallel coframe `E` and a round orthonormal coframe `Φ`), `Θ₀, Θ₁` its
coordinate derivatives, `S` the symmetric frame matrix of `B = q⁻¹q'/2` and `S₀, S₁` its
coordinate derivatives. `E' = EB` reads `Θ' = SΘ`; differentiating it in the chart (mixed
partials commute) gives `Θₐ' = SₐΘ + SΘₐ`. -/
structure CoframeJet where
  Θ : ℝ → M2
  Θ₀ : ℝ → M2
  Θ₁ : ℝ → M2
  S : ℝ → M2
  S₀ : ℝ → M2
  S₁ : ℝ → M2
  hΘ : ∀ s i j, HasDerivAt (fun t => Θ t i j) ((S s * Θ s) i j) s
  hΘ₀ : ∀ s i j, HasDerivAt (fun t => Θ₀ t i j) ((S₀ s * Θ s + S s * Θ₀ s) i j) s
  hΘ₁ : ∀ s i j, HasDerivAt (fun t => Θ₁ t i j) ((S₁ s * Θ s + S s * Θ₁ s) i j) s
  hS : ∀ s, S s 1 0 = S s 0 1
  hS₀ : ∀ s, S₀ s 1 0 = S₀ s 0 1
  hS₁ : ∀ s, S₁ s 1 0 = S₁ s 0 1
  hdet : ∀ s, (Θ s).det ≠ 0

namespace CoframeJet

variable (X : CoframeJet)

lemma hasDerivAt_det (s : ℝ) :
    HasDerivAt (fun t => (X.Θ t).det)
      (((X.S s * X.Θ s) 0 0 * X.Θ s 1 1 + X.Θ s 0 0 * (X.S s * X.Θ s) 1 1) -
        ((X.S s * X.Θ s) 0 1 * X.Θ s 1 0 + X.Θ s 0 1 * (X.S s * X.Θ s) 1 0)) s := by
  simp only [Matrix.det_fin_two]
  exact ((X.hΘ s 0 0).mul (X.hΘ s 1 1)).sub ((X.hΘ s 0 1).mul (X.hΘ s 1 0))

/-- **`eq:etaprime` (`lem:eta`)**: along the generators the connection form of the transported
coframe, hence the relative connection form `η = ω - ω_γ` (the round coframe does not depend on
`s`), satisfies `η' = -*_q(div_q B - dθ)`. -/
theorem eta_prime (s : ℝ) (b : Fin 2) :
    HasDerivAt (fun t => conn (X.Θ t) (X.Θ₀ t) (X.Θ₁ t) b)
      (negStarBeta (X.Θ s) (X.Θ₀ s) (X.Θ₁ s) (X.S s) (X.S₀ s) (X.S₁ s) b) s := by
  have hd := X.hasDerivAt_det s
  have hdet := X.hdet s
  have hc : ∀ i, HasDerivAt (fun t => cdθ (X.Θ₀ t) (X.Θ₁ t) i)
      ((X.S₀ s * X.Θ s + X.S s * X.Θ₀ s) i 1 - (X.S₁ s * X.Θ s + X.S s * X.Θ₁ s) i 0) s :=
    fun i => (X.hΘ₀ s i 1).sub (X.hΘ₁ s i 0)
  have h := (((hc 0).mul (X.hΘ s 0 b)).add ((hc 1).mul (X.hΘ s 1 b))).div hd hdet
  convert h using 1
  · funext t; simp [conn]
  · have h1 := X.hS s
    have h2 := X.hS₀ s
    have h3 := X.hS₁ s
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases b <;>
    · simp only [negStarBeta, betaF, fder, tinv, omF, cdθ, Matrix.mul_apply, Fin.sum_univ_two,
        cof, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Matrix.add_apply,
        Pi.mul_apply, Pi.add_apply, h10]
      rw [h1, h2, h3]
      field_simp
      rw [Matrix.det_fin_two]
      ring

/-- **`(η - *_q w)' = ι_{2Bq⁻¹w - q⁻¹J_m} dA_q`** under the momentum constraint `eq:mom`,
`w' + θw - J_m = -(div_q B - dθ)`, written in coordinates. Integrating from infinity gives
`eq:etaint` (`η = ι_{h⁻¹w - ∫_s^∞(2Bh⁻¹w - h⁻¹J_m)} dΩ_γ`, since `q⁻¹ dA_q = h⁻¹ dΩ_γ`). -/
theorem eta_sub_star_prime (w Jm : ℝ → Fin 2 → ℝ) (w' : ℝ → Fin 2 → ℝ)
    (hw : ∀ s a, HasDerivAt (fun t => w t a) (w' s a) s)
    (hmom : ∀ s a, w' s a = -((X.S s 0 0 + X.S s 1 1) * w s a) + Jm s a -
      betaC (X.Θ s) (X.Θ₀ s) (X.Θ₁ s) (X.S s) (X.S₀ s) (X.S₁ s) a)
    (s : ℝ) (b : Fin 2) :
    HasDerivAt (fun t => conn (X.Θ t) (X.Θ₀ t) (X.Θ₁ t) b - starC (X.Θ t) (w t) b)
      (iotaC (X.Θ s) (fun j => 2 * (X.S s j 0 * evF (X.Θ s) (w s) 0 +
        X.S s j 1 * evF (X.Θ s) (w s) 1) - evF (X.Θ s) (Jm s) j) b) s := by
  have hd := X.hasDerivAt_det s
  have hdet := X.hdet s
  have he := X.eta_prime s b
  have hcof : ∀ a j, HasDerivAt (fun t => cof (X.Θ t) j a)
      (cof (X.S s * X.Θ s) j a) s := fun a j => by
    fin_cases a <;> fin_cases j <;>
      simp only [cof, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]
    all_goals first
      | exact X.hΘ s _ _
      | exact (X.hΘ s _ _).neg
  have hev : ∀ j, HasDerivAt (fun t => evF (X.Θ t) (w t) j) _ s := fun j =>
    ((hw s 0).mul ((hcof 0 j).div hd hdet)).add ((hw s 1).mul ((hcof 1 j).div hd hdet))
  have hstar := ((hev 0).mul (X.hΘ s 1 b)).sub ((hev 1).mul (X.hΘ s 0 b))
  have h := he.sub hstar
  convert h using 1
  · funext t; simp [starC]
  · have h1 := X.hS s
    have h2 := X.hS₀ s
    have h3 := X.hS₁ s
    have hm0 := hmom s 0
    have hm1 := hmom s 1
    rw [hm0, hm1]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    fin_cases b <;>
    · simp only [negStarBeta, betaF, betaC, fder, tinv, omF, cdθ, evF, iotaC,
        Matrix.mul_apply, Fin.sum_univ_two, Pi.div_apply,
        cof, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, h10]
      rw [h1, h2, h3]
      field_simp
      rw [Matrix.det_fin_two]
      ring

end CoframeJet

end Transport

/-! ## 3. The torsion step: `eq:etaint` → `eq:transport` -/

section Torsion

/-- `d^∇E` for the sky-valued one-form `E = Σ 𝔢ᵢ θⁱ`, in the frame `(𝔢₀, 𝔢₁)` of the round
coframe with connection form `ωγ`, as coefficients of `dx⁰ ∧ dx¹`:
`d^∇E = 𝔢₀(dθ⁰ - ωγ ∧ θ¹) + 𝔢₁(dθ¹ + ωγ ∧ θ⁰)`. -/
def dnablaE (Θ Θ₀ Θ₁ : M2) (ωγ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![cdθ Θ₀ Θ₁ 0 - wedgeC ωγ (row Θ 1), cdθ Θ₀ Θ₁ 1 + wedgeC ωγ (row Θ 0)]

/-- The complex structure on frame components: `J𝔢₀ = 𝔢₁`, `J𝔢₁ = -𝔢₀`. -/
def Jrot (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1, v 0]

/-- `η ∧ JE` with `JE = 𝔢₁ θ⁰ - 𝔢₀ θ¹`, as coefficients of `dx⁰ ∧ dx¹`. -/
def etaWedgeJE (Θ : M2) (η : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-wedgeC η (row Θ 1), wedgeC η (row Θ 0)]

/-- **The torsion equation** `d^∇E = -η ∧ JE`, with `η = ω - ωγ`, from the structure equations
of the `q`-coframe (`structure_eq`); `ωγ` is any one-form (the round connection form). -/
theorem torsion_eq {Θ Θ₀ Θ₁ : M2} (hdet : Θ.det ≠ 0) (ωγ : Fin 2 → ℝ) :
    dnablaE Θ Θ₀ Θ₁ ωγ = -etaWedgeJE Θ (conn Θ Θ₀ Θ₁ - ωγ) := by
  obtain ⟨h0, h1⟩ := structure_eq (Θ₀ := Θ₀) (Θ₁ := Θ₁) hdet
  funext i
  fin_cases i
  · simp only [dnablaE, etaWedgeJE, Fin.zero_eta, Matrix.cons_val_zero, Pi.neg_apply]
    rw [h0]; simp only [wedgeC, row, Pi.sub_apply]; ring
  · simp only [dnablaE, etaWedgeJE, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.neg_apply]
    rw [h1]; simp only [wedgeC, row, Pi.sub_apply]; ring

/-- The Lie-transport velocity `ℒE := -J d^∇E / dΩ_γ` in frame components, with `dΩ_γ` the area
form of the round coframe `Φ`. -/
def lieE (Θ Θ₀ Θ₁ Φ : M2) (ωγ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  -Jrot fun i => dnablaE Θ Θ₀ Θ₁ ωγ i / Φ.det

/-- **`eq:transport` from `eq:etaint`**: for the parallel coframe `θ = EΦ` (rows of `E * Φ`) and
`η = ι_ξ dΩ_γ` (`iotaC Φ ξ`), the torsion equation gives `ℒE = -J d^∇E/dΩ_γ = Eξ`. With
`ξ = h⁻¹w - ∫_s^∞(2Bh⁻¹w - h⁻¹J_m)` (the integrated form of `eta_sub_star_prime`) this is
`eq:transport`. -/
theorem torsion_transport {E Φ Θ₀ Θ₁ : M2} (hdet : (E * Φ).det ≠ 0) (hΦ : Φ.det ≠ 0)
    {ωγ ξ : Fin 2 → ℝ} (hη : conn (E * Φ) Θ₀ Θ₁ - ωγ = iotaC Φ ξ) :
    lieE (E * Φ) Θ₀ Θ₁ Φ ωγ = E.mulVec ξ := by
  have h := torsion_eq (Θ₀ := Θ₀) (Θ₁ := Θ₁) hdet ωγ
  rw [hη] at h
  funext i
  simp only [lieE, Jrot, h]
  fin_cases i <;>
  · simp only [etaWedgeJE, wedgeC, row, iotaC, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mulVec, dotProduct, Pi.neg_apply, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    rw [Matrix.det_fin_two]
    ring

end Torsion

/-! ## 4. Radial Einstein–Maxwell cones: `ChargedData` from the constraints -/

section Radial

open NullPenrose.ChargedPenrose

/-- **A spherically symmetric Einstein–Maxwell–`Λ` null cone** in an affine parameter `s`,
observed on the level `s = T ≥ 0`. Spherical symmetry makes the shear vanish and forces the
transverse Maxwell component `t = 𝓕(ℓ, ·)|_{TS}` (an invariant one-form on the round sphere) to
vanish, so `j = j_M = |ε|² = 0` in the absence of other null matter, `w = 0`, `K_q = 1/r²`,
`B_M = 0` (after the duality rotation) and `e = e_M = P²`. The hypotheses are the coordinate
constraints: focusing `eq:focus` `r'' = -(σ² + j) r`, the affine normalization `r' → 1`, the
electric Gauss law `eq:chgauss` `(r²P)' = *_γ dt_⊥ = 0`, and the cross constraint `eq:cross`
`(r²p)' = r²(-K_q + e - 3ν)` on `s ≥ 0`; the initial section has `p₀ ≥ 0`. -/
structure RadialEMCone where
  aC : ℝ
  Q : ℝ
  ν : ℝ
  T : ℝ
  r : ℝ → ℝ
  r' : ℝ → ℝ
  σ : ℝ → ℝ
  j : ℝ → ℝ
  p : ℝ → ℝ
  P : ℝ → ℝ
  e : ℝ → ℝ
  haC : 0 < aC
  hν : 0 ≤ ν
  hT : 0 ≤ T
  hr : ∀ s, HasDerivAt r (r' s) s
  /-- `eq:focus` -/
  focus : ∀ s, HasDerivAt r' (-(σ s ^ 2 + j s) * r s) s
  shear_free : ∀ s, σ s = 0
  no_flux : ∀ s, j s = 0
  hr0 : r 0 = aC
  /-- the affine normalization at infinity -/
  slope : Tendsto r' atTop (𝓝 1)
  /-- `eq:chgauss` with `t = 0` -/
  maxwell : ∀ s, 0 ≤ s → HasDerivAt (fun t => r t ^ 2 * P t) 0 s
  charge : aC ^ 2 * P 0 = Q
  hQ : 0 ≤ Q
  /-- `e = e_M = P² + B_M²` with `B_M = 0` -/
  energy_density : ∀ s, e s = P s ^ 2
  /-- `eq:cross` with `K_q = 1/r²`, `w = 0` -/
  cross : ∀ s, 0 ≤ s → HasDerivAt (fun t => r t ^ 2 * p t)
    (r s ^ 2 * (-(1 / r s ^ 2) + e s - 3 * ν)) s
  hp0 : 0 ≤ p 0

namespace RadialEMCone

variable (C : RadialEMCone)

/-- Focusing with `σ = j = 0` and `r' → 1` force `r' ≡ 1`. -/
theorem r'_eq_one (s : ℝ) : C.r' s = 1 := by
  have hd : ∀ x, HasDerivAt C.r' 0 x := fun x => by
    have h := C.focus x
    rwa [C.shear_free, C.no_flux, show -((0:ℝ) ^ 2 + 0) * C.r x = 0 by ring] at h
  have hc : ∀ x, C.r' x = C.r' 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) x 0
  have ht : Tendsto C.r' atTop (𝓝 (C.r' 0)) :=
    tendsto_const_nhds.congr fun x => (hc x).symm
  rw [hc s, tendsto_nhds_unique ht C.slope]

/-- **The area radius is affine**: `r = s + a∘`. -/
theorem r_eq (s : ℝ) : C.r s = s + C.aC := by
  have hd : ∀ x, HasDerivAt (fun t => C.r t - t) 0 x := fun x => by
    have h := (C.hr x).fun_sub (hasDerivAt_id' x)
    rwa [C.r'_eq_one, sub_self] at h
  have := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).deriv) s 0
  simp only [C.hr0, sub_zero] at this
  linarith

theorem r_pos {s : ℝ} (hs : 0 ≤ s) : 0 < C.r s := by rw [C.r_eq]; linarith [C.haC]

/-- A function with zero derivative on `[0, ∞)` is constant there. -/
lemma const_of_deriv_zero {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → HasDerivAt f 0 s) {s : ℝ}
    (hs : 0 ≤ s) : f s = f 0 :=
  constant_of_has_deriv_right_zero (fun x hx => (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hf x hx.1).hasDerivWithinAt) s ⟨hs, le_rfl⟩

/-- **Conservation of the electric flux**: `r²P ≡ Q`. -/
theorem r2P {s : ℝ} (hs : 0 ≤ s) : C.r s ^ 2 * C.P s = C.Q := by
  rw [const_of_deriv_zero C.maxwell hs, C.hr0, C.charge]

theorem P_eq {s : ℝ} (hs : 0 ≤ s) : C.P s = C.Q / C.r s ^ 2 := by
  have := (C.r_pos hs).ne'
  rw [← C.r2P hs]; field_simp

/-- The integrated cross constraint: `r²p + s + Q²/r + νr³` is conserved. -/
theorem cross_conserved {s : ℝ} (hs : 0 ≤ s) :
    C.r s ^ 2 * C.p s + s + C.Q ^ 2 / C.r s + C.ν * C.r s ^ 3 =
      C.aC ^ 2 * C.p 0 + C.Q ^ 2 / C.aC + C.ν * C.aC ^ 3 := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt
      (fun t => C.r t ^ 2 * C.p t + t + C.Q ^ 2 / C.r t + C.ν * C.r t ^ 3) 0 t := by
    intro t ht
    have hr1 : HasDerivAt C.r 1 t := by have := C.hr t; rwa [C.r'_eq_one] at this
    have hne := (C.r_pos ht).ne'
    have h := (((C.cross t ht).fun_add (hasDerivAt_id' t)).fun_add
      ((hasDerivAt_const t (C.Q ^ 2)).fun_div hr1 hne)).fun_add ((hr1.fun_pow 3).const_mul C.ν)
    convert h using 1
    rw [C.energy_density, C.P_eq ht]
    field_simp
    ring
  have := const_of_deriv_zero hd hs
  simpa [C.hr0] using this

/-- **The observed charged energy `eq:chobs`** on the level `s = T`:
`2𝓔_ch = R̃³(F_{1/3} + ν + P²)` with `F_{1/3} = K_q + θp/2 = 1/R̃² + p/R̃` (`Z = 0`). -/
def En : ℝ := (C.r C.T + C.r C.T ^ 2 * C.p C.T + C.ν * C.r C.T ^ 3 + C.r C.T ^ 3 * C.P C.T ^ 2) / 2

/-- **`eq:balance` + `eq:flat` for the radial cone**, derived from the constraints:
`2𝓔_ch = a∘ + a∘²p₀ + Q²/a∘ + νa∘³`, independently of the observing level. -/
theorem two_En : 2 * C.En = C.aC + C.aC ^ 2 * C.p 0 + C.Q ^ 2 / C.aC + C.ν * C.aC ^ 3 := by
  have h := C.cross_conserved C.hT
  have hne := (C.r_pos C.hT).ne'
  have hrT := C.r_eq C.T
  unfold En
  rw [C.P_eq C.hT]
  have e : C.r C.T ^ 3 * (C.Q / C.r C.T ^ 2) ^ 2 = C.Q ^ 2 / C.r C.T := by field_simp
  rw [e]
  linarith

/-- The averaged flux density `⟨𝒲⟩ = |w|_h² + r²e = r²e` (`w = 0`). -/
def Wbar (s : ℝ) : ℝ := C.r s ^ 2 * C.e s

theorem Wbar_eq {s : ℝ} (hs : 0 ≤ s) : C.Wbar s = C.Q ^ 2 / (s + C.aC) ^ 2 := by
  have := (C.r_pos hs).ne'
  rw [Wbar, C.energy_density, C.P_eq hs, ← C.r_eq]
  field_simp

theorem Wbar_tail {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn C.Wbar (Ioi T) ∧ ∫ s in Ioi T, C.Wbar s = C.Q ^ 2 / (T + C.aC) := by
  have hI := integral_Ioi_coulomb (Q := C.Q) (aC := C.aC) (T := T) (by linarith [C.haC])
  have hc : EqOn C.Wbar (fun s => C.Q ^ 2 / (s + C.aC) ^ 2) (Ioi T) := fun s hs =>
    C.Wbar_eq (le_of_lt (lt_of_le_of_lt hT hs))
  exact ⟨hI.1.congr_fun hc.symm measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi hc).trans hI.2⟩

theorem vol_zero : ∫ s in (0:ℝ)..C.T, ((s + C.aC) ^ 2 - C.r s ^ 2) = 0 := by
  have : ∀ s, (s + C.aC) ^ 2 - C.r s ^ 2 = 0 := fun s => by rw [C.r_eq]; ring
  simp [this]

/-- **The `ChargedData` of a radial Einstein–Maxwell cone**, every field derived from the
constraints: `u = r - s = a∘ = r_i`, `U₂ = a∘`, `𝓑 = 0`, `⟨𝒲⟩ = Q²/(s + a∘)²`. -/
def toChargedData : ChargedData where
  aC := C.aC
  Q := C.Q
  ν := C.ν
  En := C.En
  Estar2 := C.aC + C.aC ^ 2 * C.p 0 + ∫ s in Ioi 0, C.Wbar s
  ri2p0 := C.aC ^ 2 * C.p 0
  uavg := C.aC
  U₂ := C.aC
  Bvol := C.aC ^ 3 - C.aC ^ 3 + 3 * ∫ s in (0:ℝ)..C.T, ((s + C.aC) ^ 2 - C.r s ^ 2)
  Wbar := C.Wbar
  haC := C.haC
  hQ := C.hQ
  hν := C.hν
  hU₂ := le_rfl
  hp0 := mul_nonneg (sq_nonneg _) C.hp0
  hB := by rw [C.vol_zero]; norm_num
  balance := by
    rw [C.vol_zero, (C.Wbar_tail le_rfl).2, C.two_En]; ring
  flat := by ring
  int_W := (C.Wbar_tail le_rfl).1
  flatprice := fun ϑ _ _ => by
    rw [(C.Wbar_tail le_rfl).2, zero_add, ← sub_nonneg]
    have h := C.haC
    have : C.aC + C.aC ^ 2 * C.p 0 + C.Q ^ 2 / C.aC - C.aC ^ 2 * C.p 0 -
        ((1 - ϑ ^ 2) * C.aC + 2 * ϑ * C.Q) = (ϑ * C.aC - C.Q) ^ 2 / C.aC := by
      field_simp; ring
    rw [this]; positivity
  restart := fun sst hs => by
    rw [(C.Wbar_tail hs).2, ← sub_nonneg]
    have hx : 0 < sst + C.aC := by linarith [C.haC]
    have : C.aC + sst + C.Q ^ 2 / (sst + C.aC) - 2 * C.Q =
        (sst + C.aC - C.Q) ^ 2 / (sst + C.aC) := by
      field_simp; ring
    rw [this]; positivity
  flux := fun s hs => (C.Wbar_eq hs).symm.le

/-- **`thm:charge` for radial cones, from the constraints**: `𝓔_ch ≥ m_{ν,Q}(a∘)`. -/
theorem charge_bound : mCharged C.ν C.Q C.aC ≤ C.En := C.toChargedData.energy_ge

end RadialEMCone

/-- `2M = a∘ + Q²/a∘ + νa∘³` at `a∘ = 1`, `Q = 1/2`, `ν = 1`. -/
def rnM2 : ℝ := 9 / 4

/-- The Reissner–Nordström–AdS transverse expansion `p = -(1 - 2M/r + Q²/r² + νr²)/r`, written as
`-(r - 2M + Q²/r + νr³)/r²`, at `a∘ = 1`, `Q = 1/2`, `ν = 1`, `r = s + 1`. -/
def rnp (s : ℝ) : ℝ := -((s + 1) - rnM2 + (1 / 4) * (s + 1)⁻¹ + (s + 1) ^ 3) / (s + 1) ^ 2

/-- **The exact Reissner–Nordström–AdS null cone** (`a∘ = 1`, `Q = 1/2`, `ν = 1`) from the
horizon `p₀ = 0`, observed at `T = 1`. -/
def rnCone : RadialEMCone where
  aC := 1
  Q := 1 / 2
  ν := 1
  T := 1
  r s := s + 1
  r' _ := 1
  σ _ := 0
  j _ := 0
  p := rnp
  P s := (1 / 2) / (s + 1) ^ 2
  e s := ((1 / 2) / (s + 1) ^ 2) ^ 2
  haC := one_pos
  hν := zero_le_one
  hT := zero_le_one
  hr s := (hasDerivAt_id' s).add_const 1
  focus s := by simpa using hasDerivAt_const s (1 : ℝ)
  shear_free _ := rfl
  no_flux _ := rfl
  hr0 := by norm_num
  slope := tendsto_const_nhds
  maxwell s hs := by
    refine (hasDerivAt_const s (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < s by linarith)] with t ht
    have : t + 1 ≠ 0 := by linarith
    field_simp
  charge := by norm_num
  hQ := by norm_num
  energy_density _ := rfl
  cross s hs := by
    have hne : s + 1 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 s := (hasDerivAt_id' s).add_const 1
    have hinv : HasDerivAt (fun t : ℝ => (t + 1)⁻¹) (-1 / (s + 1) ^ 2) s := h1.inv hne
    have hd : HasDerivAt (fun t : ℝ => -((t + 1) - rnM2 + (1 / 4) * (t + 1)⁻¹ + (t + 1) ^ 3))
        (-(1 + (1 / 4) * (-1 / (s + 1) ^ 2) + 3 * (s + 1) ^ 2)) s := by
      have := (((h1.sub_const rnM2).fun_add (hinv.const_mul (1 / 4))).fun_add (h1.fun_pow 3)).fun_neg
      convert this using 1; push_cast; ring
    have hev : (fun t : ℝ => (t + 1) ^ 2 * rnp t) =ᶠ[𝓝 s]
        fun t => -((t + 1) - rnM2 + (1 / 4) * (t + 1)⁻¹ + (t + 1) ^ 3) := by
      filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < s by linarith)] with t ht
      have : t + 1 ≠ 0 := by linarith
      simp only [rnp]; field_simp
    convert hd.congr_of_eventuallyEq hev using 1
    field_simp
    ring
  hp0 := by norm_num [rnp, rnM2]

/-- **Non-vacuity and sharpness of the radial charged bound**: the exact Reissner–Nordström–AdS
cone satisfies every coordinate constraint and attains `𝓔_ch = m_{ν,Q}(a∘)` at `Q = 1/2 < a∘`. -/
theorem rn_witness : rnCone.aC = 1 ∧ rnCone.Q = 1 / 2 ∧ rnCone.ν = 1 ∧
    rnCone.En = mCharged rnCone.ν rnCone.Q rnCone.aC := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h2 := rnCone.two_En
  have hm := mCharged_subextremal (ν := 1) (Q := 1 / 2) (aC := 1) zero_le_one (by norm_num)
    (by norm_num)
  have hp : rnCone.p 0 = 0 := by norm_num [rnCone, rnp, rnM2]
  have e1 : rnCone.aC = 1 := rfl
  have e2 : rnCone.Q = 1 / 2 := rfl
  have e3 : rnCone.ν = 1 := rfl
  rw [hp, e1, e2, e3] at h2
  rw [e1, e2, e3]
  norm_num at h2 hm
  linarith

end Radial

end

end NullPenrose.NullConstraints
