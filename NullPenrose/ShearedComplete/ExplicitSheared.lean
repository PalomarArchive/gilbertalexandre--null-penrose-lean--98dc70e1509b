module

public import NullPenrose.ShearedSkyTransport
public import NullPenrose.ShearedComplete.DiagRay

/-!
# Explicit sheared cones at nonzero impact

`ShearedSkyTransport.ShearedSkyCone` takes the per-ray identities of the proof of `prop:first`
(`leibniz`, `lin_eq`, `exchange`, `rho`) as hypotheses on abstract fields. Here every field is
computed from the coframe and every identity is derived.

An **`ExplicitShearedSkyCone`** has an impact field `b`, terminal radii `u` and, at each sky point,
the sheared generator `E = diag(φ, s + u)` (`Diag.sRay`) in the adapted frame of `b`, with shear
tensor `-m² κ b⊗b` of amplitude `μ = κ|b|²` (a tensor field vanishing with `b`). Then:

* `Z_s = cof(E)ᵀX = (s + u) k_a b` (`SkyTransport.Zs`), the field of the angular integration by
  parts, does not see the shear;
* `cof(∇X):E = (s + u)(k div b + 2k' ⟨∇_b b, b⟩) - μ m² k H₂₂` and `X·ℒE = k(∇u·b + m² Λ·b)`
  with `Λ = κ H₂₂ b`, so `leibniz` is the derivative of `Z_s` (`divD_Zs`);
* `lin_eq` is `lin = H₁₁ ∫ K σ + H₂₂ ∫ k φ` (`Diag.IsDiag.lin_eq_moments`);
* `𝔴_* = m_* b`, `j r²|V|²` and `rho` are `Diag.IsDiag.Xi_eq` (two-piece primitive across the
  break);
* the current `𝔴 = (rφ)⁻¹(C + (2φ(0) - φ)∇u + (φm² - 2P)Λ)` obeys the scalar
  exchange identity (`Diag.IsDiag.exchange`). The hypothesis on the current alone does
  not enforce the transverse component of momentum. Both components are checked for the
  zonal witness in `ShearedMomentum`.

Hence `ExplicitShearedSkyCone.toSheared` and `toSolved`: `2𝓔_* ≥ a∘`, strictly when `ζ ≠ 0`
(`aC_lt_Estar2`).
-/

@[expose] public section

namespace NullPenrose.ShearedComplete

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.RayFamily NullPenrose.SkyTransport
open NullPenrose.ShearedSkyTransport
open NullPenrose.ShearedComplete.Diag

/-- **The sheared ray at a sky point**: the sheared generator of amplitude `μ = κ|b|²` and terminal
radius `u(n)`, tested against the comparison ray of squared impact `|b(n)|²` in the adapted
frame. -/
def skyShearRay (a : ℝ) (ha : 0 < a) (b : V3 → V3) (hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2)
    (u : V3 → ℝ) (hu : ∀ θ φ, 0 < u (nVec θ φ)) (κ : ℝ × ℝ → ℝ) (hκ0 : ∀ ω, 0 ≤ κ ω)
    (hκu : ∀ ω, κ ω * sqS b ω.1 ω.2 ≤ u (nVec ω.1 ω.2) / 2) (ω : ℝ × ℝ) : NonzeroImpactRay :=
  sRay a (sqS b ω.1 ω.2) (u (nVec ω.1 ω.2)) (κ ω * sqS b ω.1 ω.2) ha (dot_self_nonneg' _)
    (hsub ω.1 ω.2) (hu ω.1 ω.2) (mul_nonneg (hκ0 ω) (dot_self_nonneg' _)) (hκu ω)
    (AdaptedFrame.Hadapt b ω.1 ω.2)

/-- **An explicit sheared cone at nonzero impact.** A smooth tangent impact field `b`, terminal
radii given by a `C¹` ambient function `u > 0`, a continuous shear coefficient `κ ≥ 0` (shear
tensor `-m² κ b⊗b`, amplitude `μ = κ|b|² ≤ u/2`) whose coefficient `κ H₂₂` is
continuous, continuous currents `C`, transverse expansions `p₀ ≥ 0`, and the two fitting
equations `eq:fit` for the sheared rays. -/
structure ExplicitShearedSkyCone where
  a : ℝ
  ha : 0 < a
  b : V3 → V3
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2
  u : V3 → ℝ
  hu : ContDiff ℝ 1 u
  hupos : ∀ θ φ, 0 < u (nVec θ φ)
  κ : ℝ × ℝ → ℝ
  hκ0 : ∀ ω, 0 ≤ κ ω
  hκc : Continuous κ
  hκu : ∀ ω, κ ω * sqS b ω.1 ω.2 ≤ u (nVec ω.1 ω.2) / 2
  hΛc : Continuous fun ω : ℝ × ℝ => κ ω * AdaptedFrame.Hadapt b ω.1 ω.2 1 1
  Cv : ℝ × ℝ → V3
  hCv : Continuous Cv
  p0 : ℝ × ℝ → ℝ
  hp0 : ∀ ω, 0 ≤ p0 ω
  hp0c : ContinuousOn p0 skyDomain
  ζ : ℂ
  /-- `eq:fit`, first equation -/
  fit_mean : ∫ ω, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb =
    ∫ ω, u (nVec ω.1 ω.2) ∂skyProb
  /-- `eq:fit`, second equation `M⁺ = ζ` for the sheared rays -/
  fit_plus : ∀ ω, (skyShearRay a ha b hsub u hupos κ hκ0 hκu ω).ζr = ζ

namespace ExplicitShearedSkyCone

variable (C : ExplicitShearedSkyCone)

/-- The sheared rays of the cone. -/
def ray (ω : ℝ × ℝ) : NonzeroImpactRay :=
  skyShearRay C.a C.ha C.b C.hsub C.u C.hupos C.κ C.hκ0 C.hκu ω

/-- The longitudinal source `Λ = κ H₂₂ b`. -/
def Λ (ω : ℝ × ℝ) : V3 :=
  (C.κ ω * AdaptedFrame.Hadapt C.b ω.1 ω.2 1 1) • C.b (nVec ω.1 ω.2)

/-- **The current** `𝔴` (`Diag.wv`) for the longitudinal source. -/
def w (s : ℝ) (ω : ℝ × ℝ) : V3 :=
  wv (C.ray ω) (C.κ ω * sqS C.b ω.1 ω.2) (C.Cv ω) (gradS C.u ω.1 ω.2) (C.Λ ω) s

/-- **The comparison current** `𝔴_* = m_* b`. -/
def wst (s : ℝ) (ω : ℝ × ℝ) : V3 :=
  mS (C.ray ω) (C.κ ω * sqS C.b ω.1 ω.2) s • C.b (nVec ω.1 ω.2)

/-- `X·ℒE = k (∇u·b + m² Λ·b)`. -/
def XLE (s : ℝ) (ω : ℝ × ℝ) : ℝ :=
  kap C.a (sqS C.b ω.1 ω.2) s * (gradS C.u ω.1 ω.2 ⬝ᵥ C.b (nVec ω.1 ω.2) +
    pp s * (C.Λ ω ⬝ᵥ C.b (nVec ω.1 ω.2)))

/-- `cof(∇X):E = (s + u)(k div b + 2k'⟨∇_b b, b⟩) - μ m² k H₂₂`. -/
def linD (s : ℝ) (ω : ℝ × ℝ) : ℝ :=
  (s + C.u (nVec ω.1 ω.2)) * (kap C.a (sqS C.b ω.1 ω.2) s * divS C.b ω.1 ω.2 +
    2 * kap' C.a (sqS C.b ω.1 ω.2) s * βS C.b ω.1 ω.2) -
  C.κ ω * sqS C.b ω.1 ω.2 * pp s * kap C.a (sqS C.b ω.1 ω.2) s *
    AdaptedFrame.Hadapt C.b ω.1 ω.2 1 1

lemma isDiag (ω : ℝ × ℝ) : IsDiag (C.ray ω) (C.κ ω * sqS C.b ω.1 ω.2) :=
  isDiag_sRay C.ha (dot_self_nonneg' _) (C.hsub ω.1 ω.2) (C.hupos ω.1 ω.2)
    (mul_nonneg (C.hκ0 ω) (dot_self_nonneg' _)) (C.hκu ω) _

lemma hb1 : ContDiff ℝ 1 C.b := C.hb.of_le (by norm_num)

lemma hbb (ω : ℝ × ℝ) : C.b (nVec ω.1 ω.2) ⬝ᵥ C.b (nVec ω.1 ω.2) = (C.ray ω).d ^ 2 := by
  show sqS C.b ω.1 ω.2 = Real.sqrt (sqS C.b ω.1 ω.2) ^ 2
  rw [Real.sq_sqrt (show 0 ≤ sqS C.b ω.1 ω.2 from dot_self_nonneg' _)]

lemma cont_un : Continuous fun ω : ℝ × ℝ => C.u (nVec ω.1 ω.2) :=
  C.hu.continuous.comp continuous_nVec

lemma hYD : ∀ θ φ, sqS C.b θ φ ∈ YD C.a := fun θ φ =>
  YD_of_sub C.ha (dot_self_nonneg' _) (C.hsub θ φ)

/-! ### The sky field `Z_s` -/

lemma divZS_Zs {s : ℝ} (hs : 0 ≤ s) (ω : ℝ × ℝ) :
    divZS (fun s => Zs C.a C.b C.u s) s ω = divZ C.a C.b C.u s ω.1 ω.2 :=
  divD_Zs C.ha C.hb1 C.hu hs C.htan C.hYD ω.1 ω.2

lemma skyFieldFamily_Zs : SkyFieldFamily (fun s => Zs C.a C.b C.u s) where
  hd s hs θ φ := differentiableAt_Zs C.ha C.hb1 C.hu hs (x := nVec θ φ) (C.hYD θ φ)
  hθ s hs := continuous_fderivZs_frame C.ha C.hb1 C.hu C.hYD hs continuous_eθ
  hφ s hs := continuous_fderivZs_frame C.ha C.hb1 C.hu C.hYD hs continuous_eφ
  htan s _ θ φ := by
    simp only [Zs, smul_dotProduct, C.htan _ (nVec_dot_self θ φ), smul_eq_mul, mul_zero]
  hcont := by
    have e : (Function.uncurry fun s (ω : ℝ × ℝ) =>
        divZS (fun s => Zs C.a C.b C.u s) (max s 0) ω) =
        Function.uncurry fun s (ω : ℝ × ℝ) => divZ C.a C.b C.u (max s 0) ω.1 ω.2 := by
      funext ⟨s, ω⟩
      simp only [Function.uncurry_apply_pair]
      exact C.divZS_Zs (le_max_right s 0) ω
    rw [e]
    exact continuous_divZc C.ha C.hb1 C.hsub C.hu

lemma divZS_bound : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ s, 0 < s → ∀ ω ∈ skyDomain, |divZS (fun s => Zs C.a C.b C.u s) s ω| ≤ g s := by
  obtain ⟨K, hK0, hK⟩ := exists_divZ_bound C.ha C.hb1 C.hsub C.hu C.hupos
  refine ⟨fun s => K / (s + C.a) ^ 2, integrableOn_inv_sq C.ha hK0, fun s hs ω hω => ?_⟩
  rw [C.divZS_Zs hs.le]
  exact hK s hs.le ω hω

/-! ### The per-ray identities -/

/-- **The angular Leibniz rule**: `div_S Z_s = X·ℒE + cof(∇X):E`. -/
lemma leibniz (ω : ℝ × ℝ) (s : ℝ) (hs : 0 < s) :
    divZS (fun s => Zs C.a C.b C.u s) s ω = C.XLE s ω + C.linD s ω := by
  rw [C.divZS_Zs hs.le, divZ]
  simp only [XLE, linD, Λ, smul_dotProduct, smul_eq_mul, gradS_dot C.htan C.u ω.1 ω.2]
  rw [show C.b (nVec ω.1 ω.2) ⬝ᵥ C.b (nVec ω.1 ω.2) = sqS C.b ω.1 ω.2 from rfl]
  ring

/-- **The linear part**: `H₁∧𝒯₂ + 𝒯₁∧H₂ = ∫_0^∞ cof(∇X):E`. -/
lemma lin_eq (ω : ℝ × ℝ) : (C.ray ω).lin = ∫ s in Ioi (0:ℝ), C.linD s ω := by
  have hD := C.isDiag ω
  rw [hD.lin_eq_moments, hD.Tm00, hD.Tm11]
  have i1 := hD.integrableOn_Kσ.const_mul ((C.ray ω).H 0 0)
  have i2 := hD.integrableOn_kφ.const_mul ((C.ray ω).H 1 1)
  rw [← MeasureTheory.integral_const_mul, mul_comm (∫ s in Ioi (0:ℝ), _) _,
    ← MeasureTheory.integral_const_mul, ← integral_add i1 i2]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  have h := lin_integrand_skyRay C.ha C.hsub C.hupos ω C.htan s
  simp only [skyRay_a, skyRay_d, skyRay_R, skyRay_u, skyRay_H] at h
  show AdaptedFrame.Hadapt C.b ω.1 ω.2 0 0 * (Green.Kray C.a (Real.sqrt (sqS C.b ω.1 ω.2))
      (rayY C.a (sqS C.b ω.1 ω.2)) (lr C.a (Real.sqrt (sqS C.b ω.1 ω.2))
        (rayY C.a (sqS C.b ω.1 ω.2))) s * (s + C.u (nVec ω.1 ω.2))) +
    AdaptedFrame.Hadapt C.b ω.1 ω.2 1 1 * (k C.a (rayY C.a (sqS C.b ω.1 ω.2) s) *
      ph (C.u (nVec ω.1 ω.2)) (C.κ ω * sqS C.b ω.1 ω.2) s) = C.linD s ω
  rw [linD, ← h]
  simp only [ph, kap]
  ring

/-- **The radial exchange**: `∫ X·ℒE = ∫ 2𝔴·𝔴_*`. -/
lemma exchange (ω : ℝ × ℝ) : ∫ s in Ioi (0:ℝ), C.XLE s ω =
    ∫ s in Ioi (0:ℝ), (2 * (C.w s ω ⬝ᵥ C.wst s ω) + 0) := by
  simp only [add_zero]
  exact (C.isDiag ω).exchange (C.Cv ω) (gradS C.u ω.1 ω.2) (C.Λ ω) (C.b (nVec ω.1 ω.2))

lemma wst_dot (s : ℝ) (ω : ℝ × ℝ) : C.wst s ω ⬝ᵥ C.wst s ω =
    (C.ray ω).d ^ 2 * mS (C.ray ω) (C.κ ω * sqS C.b ω.1 ω.2) s ^ 2 := by
  simp only [wst, smul_dotProduct, dotProduct_smul, smul_eq_mul, C.hbb ω]
  ring

/-- **`eq:rho` integrated**: `Ξ = ∫ (|𝔴_*|² + j r²|V|²)`. -/
lemma rho (ω : ℝ × ℝ) : (C.ray ω).Xi = ∫ s in Ioi (0:ℝ),
    (C.wst s ω ⬝ᵥ C.wst s ω + jV (C.ray ω) (C.κ ω * sqS C.b ω.1 ω.2) s) := by
  rw [(C.isDiag ω).Xi_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by rw [C.wst_dot]

lemma iX (ω : ℝ × ℝ) : IntegrableOn (fun s => C.XLE s ω) (Ioi 0) :=
  (C.isDiag ω).integrableOn_kL (gradS C.u ω.1 ω.2) (C.Λ ω) (C.b (nVec ω.1 ω.2))

lemma iR (ω : ℝ × ℝ) : IntegrableOn (fun s => C.wst s ω ⬝ᵥ C.wst s ω +
    jV (C.ray ω) (C.κ ω * sqS C.b ω.1 ω.2) s) (Ioi 0) :=
  (C.isDiag ω).integrableOn_rho.congr_fun (fun s _ => by simp only [C.wst_dot])
    measurableSet_Ioi

lemma iC (ω : ℝ × ℝ) : IntegrableOn (fun s => (C.w s ω - C.wst s ω) ⬝ᵥ (C.w s ω - C.wst s ω) +
    (0 - 0 + jV (C.ray ω) (C.κ ω * sqS C.b ω.1 ω.2) s)) (Ioi 0) := by
  have hD := C.isDiag ω
  have h := ((hD.integrableOn_wv2 (C.Cv ω) (gradS C.u ω.1 ω.2) (C.Λ ω)).sub
    ((hD.integrableOn_mSψ (C.Cv ω) (gradS C.u ω.1 ω.2) (C.Λ ω) (C.b (nVec ω.1 ω.2))).const_mul
      2)).add hD.integrableOn_rho
  refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Pi.sub_apply, sub_dotProduct, dotProduct_sub, w, wst, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, C.hbb ω, sub_self, zero_add]
  rw [dotProduct_comm (C.b (nVec ω.1 ω.2))]
  ring

/-! ### The flat energy: continuity and domination -/

/-- The closed form of the current, `(√(φσ) φ)⁻¹ (C + (2φ(0) - φ)g + (φm² - 2P)Λ)`. -/
lemma w_eq (s : ℝ) (ω : ℝ × ℝ) : C.w s ω =
    (Real.sqrt (ph (C.u (nVec ω.1 ω.2)) (C.κ ω * sqS C.b ω.1 ω.2) s *
      (s + C.u (nVec ω.1 ω.2))) * ph (C.u (nVec ω.1 ω.2)) (C.κ ω * sqS C.b ω.1 ω.2) s)⁻¹ •
    (C.Cv ω + (2 * ph (C.u (nVec ω.1 ω.2)) (C.κ ω * sqS C.b ω.1 ω.2) 0 -
      ph (C.u (nVec ω.1 ω.2)) (C.κ ω * sqS C.b ω.1 ω.2) s) • gradS C.u ω.1 ω.2 +
      (ph (C.u (nVec ω.1 ω.2)) (C.κ ω * sqS C.b ω.1 ω.2) s * pp s -
        2 * P2 (C.κ ω * sqS C.b ω.1 ω.2) s) • C.Λ ω) := by
  simp only [w, wv, wn, GeneralCoframeReduction.ShearRay.r, (C.isDiag ω).ρ_eq]
  rfl

lemma continuous_flat : Continuous (Function.uncurry fun s (ω : ℝ × ℝ) =>
    C.w (max s 0) ω ⬝ᵥ C.w (max s 0) ω + 0) := by
  set S : ℝ × (ℝ × ℝ) → ℝ := fun p => max p.1 0 with hS
  set U : ℝ × (ℝ × ℝ) → ℝ := fun p => C.u (nVec p.2.1 p.2.2) with hU
  set M : ℝ × (ℝ × ℝ) → ℝ := fun p => C.κ p.2 * sqS C.b p.2.1 p.2.2 with hM
  have cS : Continuous S := continuous_fst.max continuous_const
  have cU : Continuous U := C.cont_un.comp continuous_snd
  have cM : Continuous M :=
    (C.hκc.comp continuous_snd).mul ((continuous_sqS1 C.hb1).comp continuous_snd)
  have cP : Continuous fun p => ph (U p) (M p) (S p) := by
    simp only [ph, pp]
    exact (cS.add cU).sub (cM.mul ((ZeroImpact.continuous_hm.comp cS).pow 2))
  have cP0 : Continuous fun p => ph (U p) (M p) 0 := by
    simp only [ph, pp]
    exact (continuous_const.add cU).sub (cM.mul continuous_const)
  have cP2 : Continuous fun p => P2 (M p) (S p) := by
    simp only [P2]
    exact (((continuous_const.sub ((ZeroImpact.continuous_hm.comp cS).pow 3)).div_const 3)).add
      ((cM.mul (continuous_const.sub ((ZeroImpact.continuous_hm.comp cS).pow 4))).div_const 2)
  have cpp : Continuous fun p => pp (S p) := continuous_pp.comp cS
  have hpos : ∀ p, 0 < Real.sqrt (ph (U p) (M p) (S p) * (S p + U p)) * ph (U p) (M p) (S p) :=
    fun p => by
      have hs : 0 ≤ S p := le_max_right _ _
      have hu := C.hupos p.2.1 p.2.2
      have hP := ph_pos hu (mul_nonneg (C.hκ0 p.2) (dot_self_nonneg' _)) (C.hκu p.2) hs
      have h2 : 0 < S p + U p := by simp only [hU]; linarith
      exact mul_pos (Real.sqrt_pos.2 (mul_pos hP h2)) hP
  have cD : Continuous fun p => Real.sqrt (ph (U p) (M p) (S p) * (S p + U p)) *
      ph (U p) (M p) (S p) :=
    (Real.continuous_sqrt.comp (cP.mul (cS.add cU))).mul cP
  have cW : Continuous fun p => C.Cv p.2 + (2 * ph (U p) (M p) 0 - ph (U p) (M p) (S p)) •
      gradS C.u p.2.1 p.2.2 + (ph (U p) (M p) (S p) * pp (S p) - 2 * P2 (M p) (S p)) • C.Λ p.2 :=
    ((C.hCv.comp continuous_snd).add (((continuous_const.mul cP0).sub cP).smul
      ((continuous_gradS C.hu).comp continuous_snd))).add (((cP.mul cpp).sub
        (continuous_const.mul cP2)).smul ((C.hΛc.smul (C.hb1.continuous.comp
          continuous_nVec)).comp continuous_snd))
  have cw := (cD.inv₀ fun p => (hpos p).ne').smul cW
  have e : (Function.uncurry fun s (ω : ℝ × ℝ) => C.w (max s 0) ω ⬝ᵥ C.w (max s 0) ω + 0) =
      fun p => ((Real.sqrt (ph (U p) (M p) (S p) * (S p + U p)) * ph (U p) (M p) (S p))⁻¹ •
        (C.Cv p.2 + (2 * ph (U p) (M p) 0 - ph (U p) (M p) (S p)) • gradS C.u p.2.1 p.2.2 +
          (ph (U p) (M p) (S p) * pp (S p) - 2 * P2 (M p) (S p)) • C.Λ p.2)) ⬝ᵥ
      ((Real.sqrt (ph (U p) (M p) (S p) * (S p + U p)) * ph (U p) (M p) (S p))⁻¹ •
        (C.Cv p.2 + (2 * ph (U p) (M p) 0 - ph (U p) (M p) (S p)) • gradS C.u p.2.1 p.2.2 +
          (ph (U p) (M p) (S p) * pp (S p) - 2 * P2 (M p) (S p)) • C.Λ p.2)) := by
    funext ⟨s, ω⟩
    simp only [Function.uncurry_apply_pair, add_zero, C.w_eq]
    rfl
  rw [e]
  exact cw.dotProduct cw

lemma flat_bound : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ s, 0 < s → ∀ ω ∈ skyDomain, |C.w s ω ⬝ᵥ C.w s ω + 0| ≤ g s := by
  have hun := C.cont_un
  have hune : ∀ ω : ℝ × ℝ, C.u (nVec ω.1 ω.2) ≠ 0 := fun ω => (C.hupos ω.1 ω.2).ne'
  have cM : Continuous fun ω : ℝ × ℝ => C.κ ω * sqS C.b ω.1 ω.2 :=
    C.hκc.mul (continuous_sqS1 C.hb1)
  have cg := continuous_gradS C.hu
  have cΛ : Continuous C.Λ := C.hΛc.smul (C.hb1.continuous.comp continuous_nVec)
  have hF : Continuous fun ω : ℝ × ℝ => 24 * (C.Cv ω ⬝ᵥ C.Cv ω / C.u (nVec ω.1 ω.2) ^ 2 +
      4 * (gradS C.u ω.1 ω.2 ⬝ᵥ gradS C.u ω.1 ω.2) +
      (1 + (1 + C.κ ω * sqS C.b ω.1 ω.2) / C.u (nVec ω.1 ω.2)) ^ 2 * (C.Λ ω ⬝ᵥ C.Λ ω)) :=
    continuous_const.mul ((((C.hCv.dotProduct C.hCv).div (hun.pow 2)
      fun ω => pow_ne_zero 2 (hune ω)).add (continuous_const.mul (cg.dotProduct cg))).add
      (((continuous_const.add ((continuous_const.add cM).div hun hune)).pow 2).mul
        (cΛ.dotProduct cΛ)))
  obtain ⟨B, hB0, hB⟩ := exists_bound_sky hF
  obtain ⟨m, hm, hmle⟩ := exists_lower_sky hun fun ω => C.hupos ω.1 ω.2
  refine ⟨fun s => B / (s + m) ^ 2, integrableOn_inv_sq hm hB0, fun s hs ω hω => ?_⟩
  have h1 := (C.isDiag ω).wv_dot_le (C.Cv ω) (gradS C.u ω.1 ω.2) (C.Λ ω) hs.le
  have hum : m ≤ C.u (nVec ω.1 ω.2) := hmle ω hω
  have hup := C.hupos ω.1 ω.2
  rw [add_zero, abs_of_nonneg (dot_self_nonneg' _)]
  calc C.w s ω ⬝ᵥ C.w s ω ≤ _ := h1
    _ ≤ B / (s + C.u (nVec ω.1 ω.2)) ^ 2 :=
      div_le_div_of_nonneg_right (le_trans (le_abs_self _) (hB ω hω)) (sq_nonneg _)
    _ ≤ B / (s + m) ^ 2 :=
      div_le_div_of_nonneg_left hB0 (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-! ### The sheared cone -/

/-- **Explicit sheared cones are sheared cones**: every field of `ShearedSkyCone` is computed
from the coframe and every per-ray identity is derived. -/
def toSheared : ShearedSkyCone where
  a := C.a
  ha := C.ha
  b := C.b
  hb := C.hb
  htan := C.htan
  hsub := C.hsub
  ζ := C.ζ
  ray := C.ray
  hra := fun _ => rfl
  hrd := fun _ => rfl
  hH := fun _ => rfl
  hu := C.cont_un.continuousOn
  hri := by
    have e : (fun ω => (C.ray ω).X.r 0) = fun ω : ℝ × ℝ => Real.sqrt
        (ph (C.u (nVec ω.1 ω.2)) (C.κ ω * sqS C.b ω.1 ω.2) 0 * (0 + C.u (nVec ω.1 ω.2))) := by
      funext ω
      simp only [GeneralCoframeReduction.ShearRay.r, (C.isDiag ω).ρ_eq]
      rfl
    rw [e]
    refine (Real.continuous_sqrt.comp ?_).continuousOn
    simp only [ph, pp]
    exact ((continuous_const.add C.cont_un).sub ((C.hκc.mul (continuous_sqS1 C.hb1)).mul
      continuous_const)).mul (continuous_const.add C.cont_un)
  p0 := C.p0
  hp0 := C.hp0
  hp0c := C.hp0c
  w := C.w
  wst := C.wst
  re := fun _ _ => 0
  JmV := fun _ _ => 0
  jV := fun s ω => jV (C.ray ω) (C.κ ω * sqS C.b ω.1 ω.2) s
  hre := fun _ _ => le_rfl
  hcone := fun s ω => by simpa using (C.isDiag ω).jV_nonneg s
  XLE := C.XLE
  linD := C.linD
  Z := fun s => Zs C.a C.b C.u s
  hZ := C.skyFieldFamily_Zs
  hZb := C.divZS_bound
  hflat := C.continuous_flat
  hflatb := C.flat_bound
  iX := fun ω _ => C.iX ω
  iC := fun ω _ => C.iC ω
  iR := fun ω _ => C.iR ω
  leibniz := fun ω _ s hs => C.leibniz ω s hs
  lin_eq := fun ω _ => C.lin_eq ω
  exchange := fun ω _ => C.exchange ω
  rho := fun ω _ => C.rho ω
  fit_mean := C.fit_mean
  fit_plus := C.fit_plus

/-- The solved nonzero-impact cone of the explicit sheared cone. -/
def toSolved : NonzeroImpactFull.SolvedNonzeroImpactCone := C.toSheared.toSolved

/-- **`2𝓔_* ≥ a∘` for an explicit sheared cone.** -/
theorem energy_ge : C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 :=
  C.toSheared.energy_ge

/-- **Strictness from the fit**: if `ζ ≠ 0` then `a∘ < 2𝓔_*` (the equality case forces `ζ = 0`). -/
theorem aC_lt_Estar2 (hζ : C.ζ ≠ 0) : C.toSolved.toFitted.aC < C.toSolved.toFitted.Estar2 := by
  refine lt_of_le_of_ne C.energy_ge fun heq => hζ ?_
  exact (C.toSheared.rigidity heq.symm).2

end ExplicitShearedSkyCone

end

end NullPenrose.ShearedComplete
