module

public import NullPenrose.Characteristic.SmoothBalance
public import NullPenrose.Characteristic.RotatingRho
public import NullPenrose.ShearedComplete.ShearedWitness

/-!
# Coordinate `lem:balance` and sheared sky transport for rotating generators

**Part A: `lem:balance` in coordinates** (`SmoothBalance`). For every `SmoothBalanceSheet`
(conformally round levels `q = r²γ` with `r = exp ℓ` varying over the sky, a moving break
`T(x)`, focusing `r'' = -jr`, a tangent connection one-form `w`) every Stokes and Gauss–Bonnet
field of `BalanceDatum` is derived, so `2𝓔 = 2𝓔_* + ν⟨u³ + 3∫_0^T((s + u)² - r²)⟩`
(`SmoothBalanceSheet.balance`), `2𝓔 ≥ 2𝓔_* + ν a∘³` for `ν ≥ 0` (`balance_ge`), with the exact
defect and equality criterion (`balance_defect`, `balance_eq_iff`), and a witness with a genuinely
moving break and `ν > 0` (`exists_moving_break_sheet`).

**Part B: sheared sky transport at `b ≠ 0` for rotating generators.** `ShearedSkyCone` takes four
per-ray identities as fields. For an arbitrary `NonzeroImpactRay` (general complex `α`, `β`: the
coframe may be non-diagonal with a rotating shear eigenframe) two of them are now theorems
(`RotatingRho`):

* `lin_eq`: `H₁∧𝒯₂ + 𝒯₁∧H₂ = ∫_0^∞ cof(∇X):E` (`RotRay.lin_eq_general`);
* `rho`: `Ξ = ∫_0^∞ (|𝔴_*|² + j r²|V|²_q)` with `𝔴_* = r(X/2 - Aᵀψ)`, `A = E'E⁻¹`,
  `ψ = E^{-*}Y` (`RotRay.Xi_eq_general`, from `eq:rho` in the form `Q' = ξ - |𝔴_*|² - jr²|V|²`).

A **`GeneralShearedSkyCone`** keeps only the realization of these per-ray quantities by sky fields
(`|𝔴_*|²` and `j r²|V|²` of `RotRay`) and the single sky identity obtained by pairing
`eq:transport` with `X` and integrating by parts on the sphere,
`∫_0^∞ div_S Z_s = ∫_0^∞ (2𝔴·𝔴_* + r²J_m(V)) + H₁∧𝒯₂ + 𝒯₁∧H₂`. The angular Leibniz rule is
then the definition of `X·ℒE = div_S Z_s - cof(∇X):E`, and `exchange`, `lin_eq` and `rho` are
derived (`toSheared`), giving **Theorem 8** for rotating generators
(`general_sheared_nonzero_impact_penrose`: `2𝓔_* ≥ a∘`) with rigidity
(`general_sheared_rigidity`).

Witness (`exists_general_sheared_cone`): the explicit diagonal sheared cone of
`ShearedComplete.ShearedWitness` is a `GeneralShearedSkyCone` (`|𝔴_*|²` and `j r²|V|²` of the
diagonal generator agree with the general formulas, `diag_wstSq`, `diag_jVr`): `b ≠ 0`, a
genuinely sheared generator, a nonzero tangent current, `ζ ≠ 0` and `a∘ < 2𝓔_*`.

Caveat: the witness generators are diagonal (non-rotating). The general theorems cover rotating
non-diagonal coframes, but no sky family of rotating generators solving both fitting equations
`eq:fit` at `b ≠ 0` is constructed here.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.RayFamily NullPenrose.SkyTransport
open NullPenrose.ShearedSkyTransport

/-- **A cone of rotating sheared generators fitted to `(a, b, ζ)`.** As `ShearedSkyCone`, but the
per-ray identities `leibniz`, `lin_eq`, `exchange`, `rho` are replaced by the realization of the
comparison current and matter term by the general per-ray formulas (`hwst`, `hjV`) and by the
single sky identity `transport`: `eq:transport` paired with `X`, integrated over each generator,
after the angular integration by parts `div_S Z_s = X·ℒE + cof(∇X):E`. -/
structure GeneralShearedSkyCone where
  a : ℝ
  ha : 0 < a
  b : V3 → V3
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2
  ζ : ℂ
  ray : ℝ × ℝ → NonzeroImpactRay
  hra : ∀ ω, (ray ω).a = a
  hrd : ∀ ω, (ray ω).d = Real.sqrt (sqS b ω.1 ω.2)
  hH : ∀ ω, (ray ω).H = AdaptedFrame.Hadapt b ω.1 ω.2
  hu : ContinuousOn (fun ω => (ray ω).X.u) skyDomain
  hri : ContinuousOn (fun ω => (ray ω).X.r 0) skyDomain
  p0 : ℝ × ℝ → ℝ
  hp0 : ∀ ω, 0 ≤ p0 ω
  hp0c : ContinuousOn p0 skyDomain
  w : ℝ → ℝ × ℝ → V3
  wst : ℝ → ℝ × ℝ → V3
  re : ℝ → ℝ × ℝ → ℝ
  JmV : ℝ → ℝ × ℝ → ℝ
  jV : ℝ → ℝ × ℝ → ℝ
  hre : ∀ s ω, 0 ≤ re s ω
  hcone : ∀ s ω, 0 ≤ re s ω - JmV s ω + jV s ω
  Z : ℝ → V3 → V3
  hZ : SkyFieldFamily Z
  hZb : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ s, 0 < s → ∀ ω ∈ skyDomain, |divZS Z s ω| ≤ g s
  hflat : Continuous (Function.uncurry fun s (ω : ℝ × ℝ) =>
    w (max s 0) ω ⬝ᵥ w (max s 0) ω + re (max s 0) ω)
  hflatb : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ s, 0 < s → ∀ ω ∈ skyDomain, |w s ω ⬝ᵥ w s ω + re s ω| ≤ g s
  iC : ∀ ω ∈ skyDomain, IntegrableOn (fun s => (w s ω - wst s ω) ⬝ᵥ (w s ω - wst s ω) +
    (re s ω - JmV s ω + jV s ω)) (Ioi 0)
  iR : ∀ ω ∈ skyDomain, IntegrableOn (fun s => wst s ω ⬝ᵥ wst s ω + jV s ω) (Ioi 0)
  /-- the comparison current realizes `|𝔴_*|² = r²|X/2 - Aᵀψ|²` -/
  hwst : ∀ ω, ∀ s, 0 < s → wst s ω ⬝ᵥ wst s ω = RotRay.wstSq (ray ω) s
  /-- the matter term realizes `j r²|V|²_q` -/
  hjV : ∀ ω, ∀ s, 0 < s → jV s ω = RotRay.jVr (ray ω) s
  /-- `eq:transport` paired with `X`, integrated, after angular integration by parts -/
  transport : ∀ ω ∈ skyDomain, ∫ s in Ioi (0:ℝ), divZS Z s ω =
    (∫ s in Ioi (0:ℝ), (2 * (w s ω ⬝ᵥ wst s ω) + JmV s ω)) + (ray ω).lin
  fit_mean : ∫ ω, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb =
    ∫ ω, (ray ω).X.u ∂skyProb
  fit_plus : ∀ ω, (ray ω).ζr = ζ

namespace GeneralShearedSkyCone

variable (C : GeneralShearedSkyCone)

lemma integrableOn_divZS {ω : ℝ × ℝ} (hω : ω ∈ skyDomain) :
    IntegrableOn (fun s => divZS C.Z s ω) (Ioi 0) := by
  have hdivc : Continuous fun s => divZS C.Z (max s 0) ω := C.hZ.hcont.uncurry_right ω
  obtain ⟨g, hg, hgb⟩ := C.hZb
  have h1 : IntegrableOn (fun s => divZS C.Z (max s 0) ω) (Ioi 0) := by
    refine Integrable.mono' hg hdivc.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    rw [Real.norm_eq_abs, max_eq_left hs.le]
    exact hgb s hs ω hω
  exact IntegrableOn.congr_fun h1 (fun s (hs : s ∈ Ioi 0) => by
    simp only [max_eq_left (le_of_lt hs)]) measurableSet_Ioi

/-- `X·ℒE := div_S Z_s - cof(∇X):E`. -/
def XLE (s : ℝ) (ω : ℝ × ℝ) : ℝ := divZS C.Z s ω - (C.ray ω).linI s

/-- **The derived sheared cone**: `leibniz` by definition of `X·ℒE`, `lin_eq` and `rho` from the
general rotating-generator identities, `exchange` from `transport`. -/
def toSheared : ShearedSkyCone where
  a := C.a
  ha := C.ha
  b := C.b
  hb := C.hb
  htan := C.htan
  hsub := C.hsub
  ζ := C.ζ
  ray := C.ray
  hra := C.hra
  hrd := C.hrd
  hH := C.hH
  hu := C.hu
  hri := C.hri
  p0 := C.p0
  hp0 := C.hp0
  hp0c := C.hp0c
  w := C.w
  wst := C.wst
  re := C.re
  JmV := C.JmV
  jV := C.jV
  hre := C.hre
  hcone := C.hcone
  XLE := C.XLE
  linD := fun s ω => (C.ray ω).linI s
  Z := C.Z
  hZ := C.hZ
  hZb := C.hZb
  hflat := C.hflat
  hflatb := C.hflatb
  iX := fun ω hω => (C.integrableOn_divZS hω).sub (RotRay.integrableOn_linI (C.ray ω))
  iC := C.iC
  iR := C.iR
  leibniz := fun ω _ s _ => by simp only [XLE]; ring
  lin_eq := fun ω _ => RotRay.lin_eq_general (C.ray ω)
  exchange := fun ω hω => by
    have h1 := integral_sub (C.integrableOn_divZS hω) (RotRay.integrableOn_linI (C.ray ω))
    simp only [XLE]
    rw [h1, C.transport ω hω, RotRay.lin_eq_general (C.ray ω)]
    ring
  rho := fun ω hω => by
    have hint : IntegrableOn (fun s => RotRay.wstSq (C.ray ω) s + RotRay.jVr (C.ray ω) s)
        (Ioi 0) :=
      (C.iR ω hω).congr_fun (fun s (hs : 0 < s) => by
        simp only [C.hwst ω s hs, C.hjV ω s hs]) measurableSet_Ioi
    rw [RotRay.Xi_eq_general (C.ray ω) hint]
    exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => by
      simp only [C.hwst ω s hs, C.hjV ω s hs]
  fit_mean := C.fit_mean
  fit_plus := C.fit_plus

/-- The area radius `a∘` of the cone. -/
abbrev aC : ℝ := C.toSheared.toSolved.toFitted.aC

/-- Twice the flat energy `2𝓔_*` of the cone. -/
abbrev Estar2 : ℝ := C.toSheared.toSolved.toFitted.Estar2

/-- **Theorem 8 for rotating sheared generators at nonzero impact**: `2𝓔_* ≥ a∘`. -/
theorem general_sheared_nonzero_impact_penrose : C.aC ≤ C.Estar2 :=
  C.toSheared.energy_ge

/-- **Rigidity**: equality forces `a = a∘` and `ζ = 0`; hence `ζ ≠ 0` gives `a∘ < 2𝓔_*`. -/
theorem general_sheared_rigidity (heq : C.Estar2 = C.aC) : C.a = C.aC ∧ C.ζ = 0 :=
  C.toSheared.rigidity heq

theorem general_sheared_strict (hζ : C.ζ ≠ 0) : C.aC < C.Estar2 :=
  lt_of_le_of_ne C.general_sheared_nonzero_impact_penrose fun heq =>
    hζ (C.general_sheared_rigidity heq.symm).2

/-- **Every sheared cone whose comparison quantities agree with the general per-ray formulas is a
general one**: `transport` follows from its `leibniz`, `exchange` and `lin_eq`. -/
def ofSheared (S : ShearedSkyCone)
    (hwst : ∀ ω, ∀ s, 0 < s → S.wst s ω ⬝ᵥ S.wst s ω = RotRay.wstSq (S.ray ω) s)
    (hjV : ∀ ω, ∀ s, 0 < s → S.jV s ω = RotRay.jVr (S.ray ω) s) : GeneralShearedSkyCone where
  a := S.a
  ha := S.ha
  b := S.b
  hb := S.hb
  htan := S.htan
  hsub := S.hsub
  ζ := S.ζ
  ray := S.ray
  hra := S.hra
  hrd := S.hrd
  hH := S.hH
  hu := S.hu
  hri := S.hri
  p0 := S.p0
  hp0 := S.hp0
  hp0c := S.hp0c
  w := S.w
  wst := S.wst
  re := S.re
  JmV := S.JmV
  jV := S.jV
  hre := S.hre
  hcone := S.hcone
  Z := S.Z
  hZ := S.hZ
  hZb := S.hZb
  hflat := S.hflat
  hflatb := S.hflatb
  iC := S.iC
  iR := S.iR
  hwst := hwst
  hjV := hjV
  transport := fun ω hω => by
    have iD : IntegrableOn (fun s => divZS S.Z s ω) (Ioi 0) := by
      have hdivc : Continuous fun s => divZS S.Z (max s 0) ω := S.hZ.hcont.uncurry_right ω
      obtain ⟨g, hg, hgb⟩ := S.hZb
      have h1 : IntegrableOn (fun s => divZS S.Z (max s 0) ω) (Ioi 0) := by
        refine Integrable.mono' hg hdivc.aestronglyMeasurable.restrict ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall fun s (hs : 0 < s) => ?_)
        rw [Real.norm_eq_abs, max_eq_left hs.le]
        exact hgb s hs ω hω
      exact IntegrableOn.congr_fun h1 (fun s (hs : s ∈ Ioi 0) => by
        simp only [max_eq_left (le_of_lt hs)]) measurableSet_Ioi
    have iX := S.iX ω hω
    have iL : IntegrableOn (fun s => S.linD s ω) (Ioi 0) :=
      (iD.sub iX).congr_fun (fun s (hs : 0 < s) => by
        simp only [Pi.sub_apply, S.leibniz ω hω s hs]; ring) measurableSet_Ioi
    have hD : ∫ s in Ioi (0:ℝ), divZS S.Z s ω =
        (∫ s in Ioi (0:ℝ), S.XLE s ω) + ∫ s in Ioi (0:ℝ), S.linD s ω := by
      rw [← integral_add iX iL]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs => S.leibniz ω hω s hs
    rw [hD, S.exchange ω hω, ← S.lin_eq ω hω]
  fit_mean := S.fit_mean
  fit_plus := S.fit_plus

end GeneralShearedSkyCone

/-! ## Witness: the explicit sheared cone is a general one -/

section Witness

open NullPenrose.ShearedComplete NullPenrose.ShearedComplete.Diag

variable {N : NonzeroImpactRay} {μ : ℝ}

lemma diag_rows (hD : IsDiag N μ) (s : ℝ) :
    N.x s = ![ph N.X.u μ s, 0] ∧ N.y s = ![0, s + N.X.u] ∧ N.x₁ s = ![ph₁ μ s, 0] ∧
      N.y₁ s = ![0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext m <;> fin_cases m <;>
    simp [RotRay.x_apply, RotRay.y_apply, RotRay.x₁_apply, RotRay.y₁_apply, hD.hα, hD.hβ,
      hD.hα₁, hD.hβ₁, GeneralCoframeReduction.ofPM] <;> ring

lemma diag_Ix1 (hD : IsDiag N μ) (s : ℝ) : Ix N.a N.R N.x s 1 = 0 := by
  have h : ∀ t, N.x t 1 = 0 := fun t => by rw [(diag_rows hD t).1]; rfl
  simp [Ix, h]

/-- The general comparison current reduces to `m_* b` on a diagonal generator. -/
lemma diag_wstSq (hD : IsDiag N μ) {s : ℝ} (hs : 0 ≤ s) :
    RotRay.wstSq N s = N.d ^ 2 * mS N μ s ^ 2 := by
  obtain ⟨hx, hy, hx₁, hy₁⟩ := diag_rows hD s
  have hI1 := diag_Ix1 hD s
  have hp := hD.φ_pos hs
  have hσ := hD.σ_pos hs
  have hr := hD.r_sq hs
  have hIm : RoundRay.Im N s = Ix N.a N.R N.x s 0 := rfl
  rw [mS, mul_pow, hr, hIm]
  simp only [RotRay.wstSq, RotRay.B0, RotRay.B1, RotRay.a00, RotRay.a01, RotRay.a10,
    RotRay.a11, RotRay.ψ0, RotRay.ψ1, RotRay.Dt, RotRay.Yv, hx, hy, hx₁, hy₁, wedge,
    Pi.smul_apply, smul_eq_mul, hI1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  ring

/-- The general matter term reduces to `j d² σ I²/φ` on a diagonal generator. -/
lemma diag_jVr (hD : IsDiag N μ) {s : ℝ} (hs : 0 ≤ s) : RotRay.jVr N s = jV N μ s := by
  obtain ⟨hx, hy, -, -⟩ := diag_rows hD s
  have hI1 := diag_Ix1 hD s
  have hp := hD.φ_pos hs
  have hσ := hD.σ_pos hs
  have hIm : RoundRay.Im N s = Ix N.a N.R N.x s 0 := rfl
  rw [jV, hIm]
  simp only [RotRay.jVr, RotRay.ψ0, RotRay.ψ1, RotRay.Dt, RotRay.Yv, hx, hy, wedge,
    Pi.smul_apply, smul_eq_mul, hI1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  ring

/-- **Non-vacuity of Theorem 8 for the general structure at `b ≠ 0`**: a general sheared cone with
`b ≠ 0`, a genuinely sheared generator (`β(0) ≠ 0`), a nonzero tangent current, `ζ ≠ 0` and
`a∘ < 2𝓔_*`, the general per-ray formulas for `|𝔴_*|²` and `j r²|V|²` being realized. -/
theorem exists_general_sheared_cone : ∃ C : GeneralShearedSkyCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ (∃ ω, (C.ray ω).X.β 0 ≠ 0) ∧
    (∀ s ω, C.w s ω ⬝ᵥ nVec ω.1 ω.2 = 0) ∧ (∃ s ω, C.w s ω ≠ 0) ∧ C.ζ ≠ 0 ∧
    C.aC < C.Estar2 := by
  obtain ⟨E, hb, hβ, hwt, hwn, hζ, -⟩ := ShearedWitness.exists_explicit_sheared_cone
  have hwst : ∀ ω, ∀ s, 0 < s → E.toSheared.wst s ω ⬝ᵥ E.toSheared.wst s ω =
      RotRay.wstSq (E.toSheared.ray ω) s := fun ω s hs => by
    show E.wst s ω ⬝ᵥ E.wst s ω = RotRay.wstSq (E.ray ω) s
    rw [diag_wstSq (E.isDiag ω) hs.le, ExplicitShearedSkyCone.wst, smul_dotProduct,
      dotProduct_smul, E.hbb ω, smul_eq_mul, smul_eq_mul]
    ring
  have hjV : ∀ ω, ∀ s, 0 < s → E.toSheared.jV s ω = RotRay.jVr (E.toSheared.ray ω) s :=
    fun ω s hs => (diag_jVr (E.isDiag ω) hs.le).symm
  let C := GeneralShearedSkyCone.ofSheared E.toSheared hwst hjV
  exact ⟨C, hb, hβ, hwt, hwn, hζ, C.general_sheared_strict hζ⟩

/-! ### A non-diagonal generator at nonzero impact -/

/-- The off-diagonal shear amplitude `c(s) = (1 - min(s, 1))²/4`. -/
def cnd (s : ℝ) : ℝ := (1 / 4) * (1 - min s 1) ^ 2

/-- Its derivative `c'(s) = -(1 - min(s, 1))/2` (zero beyond the break, so `E` is `C¹` there). -/
def cnd₁ (s : ℝ) : ℝ := -(1 / 2) * (1 - min s 1)

lemma cnd_nonneg (s : ℝ) : 0 ≤ cnd s := by unfold cnd; positivity

lemma cnd_le {s : ℝ} (hs : 0 ≤ s) : cnd s ≤ 1 / 4 := by
  unfold cnd
  have h1 : min s 1 ≤ 1 := min_le_right _ _
  have h2 : 0 ≤ min s 1 := le_min hs zero_le_one
  nlinarith

lemma cnd_tail {s : ℝ} (hs : 1 ≤ s) : cnd s = 0 := by simp [cnd, min_eq_right hs]

lemma cnd₁_tail {s : ℝ} (hs : 1 ≤ s) : cnd₁ s = 0 := by simp [cnd₁, min_eq_right hs]

lemma cnd_eventually {s : ℝ} (hs : s < 1) :
    cnd =ᶠ[𝓝 s] fun t => (1 / 4) * (1 - t) ^ 2 := by
  filter_upwards [Iio_mem_nhds hs] with t (ht : t < 1)
  simp [cnd, min_eq_left ht.le]

lemma cnd₁_eventually {s : ℝ} (hs : s < 1) :
    cnd₁ =ᶠ[𝓝 s] fun t => -(1 / 2) * (1 - t) := by
  filter_upwards [Iio_mem_nhds hs] with t (ht : t < 1)
  simp [cnd₁, min_eq_left ht.le]

lemma continuous_cnd : Continuous cnd := by unfold cnd; fun_prop
lemma continuous_cnd₁ : Continuous cnd₁ := by unfold cnd₁; fun_prop

/-- `j = c c''/(det E)` with `c'' = 1/2`. -/
def jnd (s : ℝ) : ℝ := if 0 ≤ s then (1 / 2) * cnd s / ((s + 1) ^ 2 - cnd s ^ 2) else 0

lemma den_pos {s : ℝ} (hs : 0 ≤ s) : 0 < (s + 1) ^ 2 - cnd s ^ 2 := by
  have h1 := cnd_le hs
  have h2 := cnd_nonneg s
  nlinarith

/-- **A non-diagonal sheared generator**: `E = [[s + 1, c], [c, s + 1]]` on `[0, 1]` (shear axes at
`45°` to `b`), `α = s + 1`, `β = i c(s)`, round tail `E = (s + 1) Id` beyond `T = 1`. -/
def ndX : GeneralCoframeReduction.ShearRay where
  T := 1
  hT := one_pos
  u := 1
  hTu := by norm_num
  α := fun s => ((s + 1 : ℝ) : ℂ)
  α₁ := fun _ => 1
  α₂ := fun _ => 0
  β := fun s => Complex.I * ((cnd s : ℝ) : ℂ)
  β₁ := fun s => Complex.I * ((cnd₁ s : ℝ) : ℂ)
  β₂ := fun _ => Complex.I * ((1 / 2 : ℝ) : ℂ)
  j := jnd
  hα := fun s _ => GeneralCoframeReduction.hasDerivAt_tail_lin 1 s
  hα₁c := continuousOn_const
  hα₂ := fun s _ => hasDerivAt_const s (1 : ℂ)
  hβ := fun s hs => by
    have hd : HasDerivAt (fun t : ℝ => (1 / 4) * (1 - t) ^ 2) (-(1 / 2) * (1 - s)) s := by
      have := ((hasDerivAt_id' s).const_sub (1 : ℝ)).fun_pow 2 |>.const_mul (1 / 4 : ℝ)
      convert this using 1; simp; ring
    have h := (hd.congr_of_eventuallyEq (cnd_eventually hs.2)).ofReal_comp.const_mul Complex.I
    convert h using 1
    simp [cnd₁, min_eq_left hs.2.le]
  hβc := (continuous_const.mul (Complex.continuous_ofReal.comp continuous_cnd)).continuousOn
  hβ₁c := (continuous_const.mul (Complex.continuous_ofReal.comp continuous_cnd₁)).continuousOn
  hβ₂ := fun s hs => by
    have hd : HasDerivAt (fun t : ℝ => -(1 / 2) * (1 - t)) (1 / 2) s := by
      have := ((hasDerivAt_id' s).const_sub (1 : ℝ)).const_mul (-(1 / 2) : ℝ)
      convert this using 1; simp
    exact (hd.congr_of_eventuallyEq (cnd₁_eventually hs.2)).ofReal_comp.const_mul Complex.I
  hαtail := fun _ _ => rfl
  hβtail := fun s hs => by simp [cnd_tail hs]
  hβ₁tail := fun s hs => by simp [cnd₁_tail hs.le]
  hdet := fun s hs => by
    have h1 := cnd_le hs
    have h2 := cnd_nonneg s
    simp only [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, one_mul]
    nlinarith
  hcof := fun s _ => by
    simp [Complex.mul_im, Complex.mul_re]
  htwist := fun s hs => by
    have hd := den_pos hs.1.le
    have hj : jnd s = (1 / 2) * cnd s / ((s + 1) ^ 2 - cnd s ^ 2) := by simp [jnd, hs.1.le]
    have hn1 : Complex.normSq (((s + 1 : ℝ) : ℂ)) = (s + 1) ^ 2 := by
      rw [Complex.normSq_ofReal]; ring
    have hn2 : Complex.normSq (Complex.I * ((cnd s : ℝ) : ℂ)) = cnd s ^ 2 := by
      rw [Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal]; ring
    have hr : -(jnd s * (Complex.normSq (((s + 1 : ℝ) : ℂ)) -
        Complex.normSq (Complex.I * ((cnd s : ℝ) : ℂ)))) = -(cnd s / 2) := by
      rw [hn1, hn2, hj]; field_simp
    show (starRingEnd ℂ) (((s + 1 : ℝ) : ℂ)) * 0 -
        (starRingEnd ℂ) (Complex.I * ((cnd s : ℝ) : ℂ)) * (Complex.I * ((1 / 2 : ℝ) : ℂ)) =
      ((-(jnd s * (Complex.normSq (((s + 1 : ℝ) : ℂ)) -
        Complex.normSq (Complex.I * ((cnd s : ℝ) : ℂ))))) : ℝ)
    rw [hr]
    apply Complex.ext
    · simp; ring
    · simp
  hjc := by
    refine ContinuousOn.congr (f := fun s => (1 / 2) * cnd s / ((s + 1) ^ 2 - cnd s ^ 2)) ?_ ?_
    · exact ((continuous_const.mul continuous_cnd).continuousOn).div
        ((((continuous_id.add continuous_const).pow 2).sub (continuous_cnd.pow 2)).continuousOn)
        fun s hs => (den_pos hs.1).ne'
    · intro s hs; simp [jnd, hs.1]
  hj0 := fun s => by
    unfold jnd
    split_ifs with h
    · exact div_nonneg (mul_nonneg (by norm_num) (cnd_nonneg s)) (den_pos h).le
    · exact le_rfl
  hjtail := fun s hs => by simp [jnd, cnd_tail hs.le]

lemma one_lt_dc : (1 / 2 : ℝ) < dc 1 := by
  have h : (1:ℝ) ≤ Real.sqrt 3 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  unfold dc; nlinarith

/-- The non-diagonal generator tested against the comparison ray of mass `1` and impact `1/2`. -/
def ndRay : NonzeroImpactRay where
  X := ndX
  a := 1
  d := 1 / 2
  R := rayY 1 ((1 / 2) ^ 2)
  hr := isRay_rayY one_pos (by norm_num) one_lt_dc
  hR0 := rayY_zero' one_pos (by norm_num) one_lt_dc
  hα₂c := continuousOn_const
  hβ₂c := continuousOn_const
  H := 0

lemma ndRay_x (s : ℝ) : ndRay.x s 0 = s + 1 ∧ ndRay.x s 1 = cnd s := by
  constructor <;> simp [RotRay.x_apply, ndRay, ndX, GeneralCoframeReduction.ofPM]

/-- **The per-ray identities hold for a non-diagonal generator at nonzero impact**: `d = 1/2`,
`E₁₂(0) = 1/4 ≠ 0`, `∂_s(E₁₂/E₁₁)(0) = -3/4 ≠ 0`, and `eq:rho` (`rho_general`) and `eq:nablaX`
(`lin_eq_general`) apply. -/
theorem exists_nondiagonal_generator : ∃ N : NonzeroImpactRay, N.d ≠ 0 ∧ N.x 0 1 ≠ 0 ∧
    HasDerivAt (fun s => N.x s 1 / N.x s 0) (-3 / 4) 0 ∧
    Tendsto (fun S => ∫ s in (0:ℝ)..S, (RotRay.wstSq N s + RotRay.jVr N s)) atTop (𝓝 N.Xi) ∧
    N.lin = ∫ s in Ioi (0:ℝ), N.linI s := by
  refine ⟨ndRay, by norm_num [ndRay], ?_, ?_, RotRay.rho_general ndRay,
    RotRay.lin_eq_general ndRay⟩
  · rw [(ndRay_x 0).2]; norm_num [cnd]
  · have hev : (fun s => ndRay.x s 1 / ndRay.x s 0) =ᶠ[𝓝 0]
        fun t => (1 / 4) * (1 - t) ^ 2 / (t + 1) := by
      filter_upwards [cnd_eventually (show (0:ℝ) < 1 by norm_num)] with t ht
      rw [(ndRay_x t).1, (ndRay_x t).2, ht]
    have hd : HasDerivAt (fun t : ℝ => (1 / 4) * (1 - t) ^ 2 / (t + 1)) (-3 / 4) 0 := by
      have h1 := (((hasDerivAt_id' (0:ℝ)).const_sub (1 : ℝ)).fun_pow 2).const_mul (1 / 4 : ℝ)
      have h2 := (hasDerivAt_id' (0:ℝ)).add_const (1 : ℝ)
      have := h1.fun_div h2 (by norm_num)
      convert this using 1
      norm_num
    exact hd.congr_of_eventuallyEq hev

end Witness

end

end NullPenrose.Characteristic
