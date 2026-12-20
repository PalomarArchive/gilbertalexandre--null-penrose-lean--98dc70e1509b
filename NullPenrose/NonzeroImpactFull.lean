module

public import NullPenrose.SkyDivergence
public import NullPenrose.Squares
public import NullPenrose.NonzeroImpactAndBalance
public import NullPenrose.NonzeroImpactRay

/-!
# Nonzero impact: the sky assembly of `thm:squares` at `b ≠ 0`

`thm:squares` (`Squares.thm_squares`) is an identity between sky means of per-ray quantities
(`RayData`); the only input that is not per-ray is the divergence identity of `prop:green`,
`⟨c - a - div b + L det ∇b⟩ = 0`. Here that input is **derived** for every smooth, tangent and
strictly subcritical impact field `b` (`|b| < d_c(a)`), with no adaptedness or `b = 0`
restriction, from `SkyDivergence.sky_divergence_zero`, as are the integrability of the
divergence terms and of the intercept (`continuous_div_sky`, `continuous_intercept_sky`).

* `NonzeroImpactCone`: a cone at a general impact field. The sky fields `c = c(a, |b|)`,
  `div b` and `L det ∇b` of its rays are those of `b`; the per-ray identities of
  `prop:first`, `prop:green` (`eq:greenresult`), `eq:crossG`, the capacity shift, the Hermitian
  expansion, the integrated Picone identity and the matter square are recorded per ray, together
  with the fit equations `eq:fit` and the per-ray sign facts (`p₀ ≥ 0`, `𝒞 ≥ 0`, `𝒢 ≥ 0`,
  `L > 0`).
* `NonzeroImpactCone.squaresHyp`: the `SquaresHyp` of the cone, with `divergence`, `int_div` and
  `int_c` derived; hence **`eq:squares`** (`squares`) and **`2𝓔_* ≥ a∘`** (`energy_ge`) and the
  rigidity `2𝓔_* = a∘ ⇒ a = a∘, ζ = 0` (`rigidity`) hold at nonzero impact.
* `rotCone`: a witness at the genuinely nonzero rotation field `b(x) = (e₃ × x)/2`
  (`|b| ≤ 1/2 < 1 < d_c(1)`), whose divergence terms are the true sky fields of `b`; the per-ray
  data are the flat ones (`ζ = 0`, `M = 0`), so the witness shows the hypotheses are jointly
  satisfiable at `b ≠ 0`, with `2𝓔_* = a∘ = 1`.
* `SolvedNonzeroImpactCone`: a cone whose rays are `NonzeroImpactRay`s (one-break sheared
  coframes along the Schwarzschild comparison ray of impact `|b(ω)|`). Every per-ray field of
  `SquaresHyp` (`green`, `capacity`, `cross`, `expand`, `picone`, `matter`, the Dirichlet
  integrability) is **derived** from the ray equations (`NonzeroImpactRay.green_ray`,
  `cross_ray`, `picone_ray`, `first_ray`), the sky fields from `sky_divergence_zero` and the
  Stokes identities, and `eq:crossG` from `⟨div b⟩ = ⟨curl b⟩ = 0` and `⟨c⟩ = ⟨u⟩`. The only
  non-ray input is `transport`, the sky identity obtained by pairing `eq:transport` with `X`
  (angular integration by parts), together with integrability in the sky direction.
-/

@[expose] public section

namespace NullPenrose.NonzeroImpactFull

noncomputable section

open Real MeasureTheory Set Filter Topology Complex
open NullPenrose.Schwarzschild NullPenrose.SphereCalculus NullPenrose.SkyDivergence
open NullPenrose.Squares NullPenrose.Matrix2x2

/-- **A cone at a general smooth subcritical impact field.** -/
structure NonzeroImpactCone where
  a : ℝ
  ha : 0 < a
  /-- the impact field, an ambient `C²` field tangent to the unit sphere, `|b| < d_c(a)` -/
  b : V3 → V3
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2
  aC : ℝ
  ζ : ℂ
  Estar2 : ℝ
  /-- the per-ray data on the sky `(θ, φ)` -/
  X : RayData (ℝ × ℝ)
  /-- the sky fields of the rays are those of `b` -/
  hc : ∀ p : ℝ × ℝ, X.c p = intercept a (Real.sqrt (sqS b p.1 p.2))
  hdivb : ∀ p : ℝ × ℝ, X.divb p = divS b p.1 p.2
  hLdetH : ∀ p : ℝ × ℝ, X.LdetH p = Lker a (Real.sqrt (sqS b p.1 p.2)) * detS b p.1 p.2
  /-- `eq:first` (`prop:first`) -/
  first : Estar2 - (a ^ 2 + aC ^ 2) / (2 * a) =
    ∫ ω, (X.ri ω ^ 2 * X.p0 ω + X.Cm ω + X.Pp ω + X.frj ω) ∂skyProb
  /-- `eq:greenresult` (`prop:green`) on each ray -/
  green : ∀ ω, X.Pp ω = X.Qz ω - X.Qv ω - (X.M ω).det / X.L ω + X.div a ω
  /-- `eq:fit` -/
  fit_mean : ∫ ω, X.c ω ∂skyProb = ∫ ω, X.u ω ∂skyProb
  fit_plus : ∀ ω, plus (X.M ω) = ζ
  /-- the capacity shift -/
  capacity : ∀ ω, X.Qvhat ω = X.Qv ω + normSq ζ / X.L ω
  /-- `eq:crossG` -/
  cross : ∫ ω, (X.ReQmuz ω - X.jcross ω - X.Qvhat ω) ∂skyProb = 0
  /-- the Hermitian expansion -/
  expand : ∀ ω, X.QzMu ω = X.Qz ω - 2 * X.ReQmuz ω + X.Qmuvhat ω
  /-- the integrated Picone identity -/
  picone : ∀ ω, X.Qvhat ω - X.Qmuvhat ω =
    X.PicBulk ω + X.PicJ ω + (X.c ω - X.u ω + a / 2) * normSq ζ
  /-- the matter square -/
  matter : ∀ ω, X.PicJ ω + 2 * X.jcross ω + X.frj ω = X.MatSq ω
  int_integrand : Integrable X.integrand skyProb
  int_cross : Integrable (fun ω => X.ReQmuz ω - X.jcross ω - X.Qvhat ω) skyProb
  int_u : Integrable X.u skyProb
  /-- the per-ray signs -/
  hp0 : ∀ ω, 0 ≤ X.p0 ω
  hC : ∀ ω, 0 ≤ X.Cm ω
  hG : ∀ ω, 0 ≤ X.G ω
  hL : ∀ ω, 0 < X.L ω

namespace NonzeroImpactCone

variable (K : NonzeroImpactCone)

/-- The divergence terms of the rays are the sky field `c - a - div b + L det ∇b` of `b`. -/
lemma div_eq (p : ℝ × ℝ) : K.X.div K.a p = intercept K.a (Real.sqrt (sqS K.b p.1 p.2)) - K.a -
    divS K.b p.1 p.2 + Lker K.a (Real.sqrt (sqS K.b p.1 p.2)) * detS K.b p.1 p.2 := by
  simp only [RayData.div, K.hc, K.hdivb, K.hLdetH]

/-- **The divergence identity at nonzero impact** (derived from `sky_divergence_zero`). -/
theorem divergence : ∫ ω, K.X.div K.a ω ∂skyProb = 0 := by
  rw [integral_congr_ae (Eventually.of_forall K.div_eq)]
  exact sky_divergence_zero K.ha K.hb K.hsub K.htan

theorem int_div : Integrable (K.X.div K.a) skyProb :=
  (integrable_skyProb (continuous_div_sky K.ha K.hb K.hsub).continuousOn).congr
    (Eventually.of_forall fun p => (K.div_eq p).symm)

theorem int_c : Integrable K.X.c skyProb :=
  (integrable_skyProb (continuous_intercept_sky K.ha K.hb K.hsub).continuousOn).congr
    (Eventually.of_forall fun p => (K.hc p).symm)

/-- **The `SquaresHyp` of a cone at nonzero impact.** -/
theorem squaresHyp : SquaresHyp skyProb K.X K.a K.aC K.ζ K.Estar2 where
  ha := K.ha
  hL := K.hL
  first := K.first
  green := K.green
  divergence := K.divergence
  fit_mean := K.fit_mean
  fit_plus := K.fit_plus
  capacity := K.capacity
  cross := K.cross
  expand := K.expand
  picone := K.picone
  matter := K.matter
  int_integrand := K.int_integrand
  int_div := K.int_div
  int_cross := K.int_cross
  int_c := K.int_c
  int_u := K.int_u

/-- **`eq:squares` at nonzero impact.** -/
theorem squares : K.Estar2 - K.aC = (K.a - K.aC) ^ 2 / (2 * K.a) + K.a / 2 * normSq K.ζ +
    ∫ ω, K.X.integrand ω ∂skyProb :=
  thm_squares K.squaresHyp

/-- **`2𝓔_* ≥ a∘` at nonzero impact.** -/
theorem energy_ge : K.aC ≤ K.Estar2 :=
  Squares.energy_ge K.squaresHyp K.hp0 K.hC K.hG K.hL

/-- **Rigidity at nonzero impact**: `2𝓔_* = a∘` forces `a = a∘` and `ζ = 0`. -/
theorem rigidity (heq : K.Estar2 = K.aC) : K.a = K.aC ∧ K.ζ = 0 :=
  Squares.rigidity K.squaresHyp K.hp0 K.hC K.hG K.hL heq

end NonzeroImpactCone

/-! ### A witness at the nonzero rotation field `b(x) = (e₃ × x)/2` -/

/-- The generator of rotations about `e₃`, scaled by `1/2`. -/
def rotA : Matrix (Fin 3) (Fin 3) ℝ := !![0, -(1 / 2), 0; 1 / 2, 0, 0; 0, 0, 0]

/-- `b(x) = (e₃ × x)/2`. -/
def rotb (x : V3) : V3 := Matrix.mulVec rotA x

lemma contDiff_rotb : ContDiff ℝ 2 rotb := by
  have := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin rotA)).contDiff (n := 2)
  convert this using 1
  funext x
  rfl

lemma rotb_dot (x : V3) : rotb x ⬝ᵥ x = 0 := by
  simp [rotb, rotA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma rotb_sq (x : V3) : rotb x ⬝ᵥ rotb x = (x 0 ^ 2 + x 1 ^ 2) / 4 := by
  simp [rotb, rotA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma rotb_ne_zero : rotb ![1, 0, 0] ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [rotb, rotA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this

lemma rotb_sub (θ φ : ℝ) : sqS rotb θ φ < dc 1 ^ 2 := by
  have hn := nVec_dot_self (θ := θ) (φ := φ)
  have h1 := NonzeroImpactAndBalance.one_lt_dc
  have hsq : sqS rotb θ φ ≤ 1 / 4 := by
    rw [sqS, rotb_sq]
    simp only [dotProduct, Fin.sum_univ_three] at hn
    nlinarith [sq_nonneg (nVec θ φ 2)]
  nlinarith

/-- The divergence terms `c - 1 - div b + L det ∇b` of the rotation field. -/
def rotDiv (p : ℝ × ℝ) : ℝ := intercept 1 (Real.sqrt (sqS rotb p.1 p.2)) - 1 -
  divS rotb p.1 p.2 + Lker 1 (Real.sqrt (sqS rotb p.1 p.2)) * detS rotb p.1 p.2

/-- The flat per-ray data over the rotation field. -/
def rotRays : RayData (ℝ × ℝ) where
  u p := intercept 1 (Real.sqrt (sqS rotb p.1 p.2))
  c p := intercept 1 (Real.sqrt (sqS rotb p.1 p.2))
  ri _ := 0
  p0 _ := 0
  Cm _ := 0
  L _ := 1
  Qz _ := 0
  Qv _ := 0
  Qvhat _ := 0
  Qmuvhat _ := 0
  ReQmuz _ := 0
  QzMu _ := 0
  jcross _ := 0
  Pp := rotDiv
  divb p := divS rotb p.1 p.2
  LdetH p := Lker 1 (Real.sqrt (sqS rotb p.1 p.2)) * detS rotb p.1 p.2
  frj _ := 0
  PicBulk _ := 0
  PicJ _ := 0
  MatSq _ := 0
  M _ := 0

lemma rotRays_integrand : rotRays.integrand = fun _ => 0 := by
  funext p
  simp [RayData.integrand, RayData.G, rotRays, minus]

/-- **The nonzero-impact witness**: `a = a∘ = 1`, `ζ = 0`, `2𝓔_* = 1`. -/
def rotCone : NonzeroImpactCone where
  a := 1
  ha := one_pos
  b := rotb
  hb := contDiff_rotb
  htan x _ := rotb_dot x
  hsub := rotb_sub
  aC := 1
  ζ := 0
  Estar2 := 1
  X := rotRays
  hc _ := rfl
  hdivb _ := rfl
  hLdetH _ := rfl
  first := by
    have h := sky_divergence_zero one_pos contDiff_rotb rotb_sub fun x _ => rotb_dot x
    simp only [rotRays, mul_zero, zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    rw [show (fun p : ℝ × ℝ => rotDiv p) = fun p => intercept 1 (Real.sqrt (sqS rotb p.1 p.2)) -
      1 - divS rotb p.1 p.2 + Lker 1 (Real.sqrt (sqS rotb p.1 p.2)) * detS rotb p.1 p.2 from rfl, h]
    norm_num
  green _ := by simp [rotRays, RayData.div, rotDiv]
  fit_mean := rfl
  fit_plus _ := by simp [rotRays, plus]; rfl
  capacity _ := by simp [rotRays]
  cross := by simp [rotRays]
  expand _ := by simp [rotRays]
  picone _ := by simp [rotRays]
  matter _ := by simp [rotRays]
  int_integrand := by rw [rotRays_integrand]; exact integrable_zero _ _ _
  int_cross := by simp only [rotRays, sub_zero]; exact integrable_zero _ _ _
  int_u := (integrable_skyProb (continuous_intercept_sky one_pos contDiff_rotb
    rotb_sub).continuousOn)
  hp0 _ := le_rfl
  hC _ := le_rfl
  hG _ := by simp [RayData.G, rotRays]
  hL _ := one_pos

/-- **Non-vacuity at nonzero impact**: the rotation-field cone has `b ≠ 0` and satisfies
`eq:squares` with `2𝓔_* = a∘ = a = 1`. -/
theorem nonzero_impact_cone_witness :
    rotCone.b ≠ 0 ∧ rotCone.a = 1 ∧ rotCone.aC = 1 ∧ rotCone.Estar2 = 1 ∧
      rotCone.aC ≤ rotCone.Estar2 := by
  refine ⟨fun h => rotb_ne_zero (congrFun h _), rfl, rfl, rfl, rotCone.energy_ge⟩

/-! ## Cones of solved nonzero-impact rays -/

open NullPenrose.NonzeroImpactAndBalance (Hframe plus_Hframe)
open NullPenrose.CoframeTransport (FittedCone)

/-- **A cone of solved nonzero-impact rays.** Each sky direction `ω` carries a `NonzeroImpactRay`
along the comparison ray of mass `a` and impact `|b(ω)|`, whose matrix `H` is `∇b` in an
orthonormal frame (it has the invariants `H⁺ = (div b + i curl b)/2` and `det H = det ∇b`). The
fit equations `eq:fit` are `⟨c⟩ = ⟨u⟩` and `M⁺ = ζ`. The energy density is recorded through
`𝒞 ≥ 0` and the flat energy `Cflat = ∫(|w|² + r² e)`; `transport` is the angular pairing of
`eq:transport` with `X`, `⟨Cflat⟩ = ⟨𝒞 - Ξ - ∫ cof(∇X):E⟩`. -/
structure SolvedNonzeroImpactCone where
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
  hplus : ∀ ω, plus (ray ω).H = plus (Hframe b ω.1 ω.2)
  hdet : ∀ ω, (ray ω).H.det = detS b ω.1 ω.2
  /-- `eq:fit`, first equation -/
  fit_mean : ∫ ω, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb = ∫ ω, (ray ω).X.u ∂skyProb
  /-- `eq:fit`, second equation `M⁺ = ζ` -/
  fit_plus : ∀ ω, (ray ω).ζr = ζ
  hu : ContinuousOn (fun ω => (ray ω).X.u) skyDomain
  p0 : ℝ × ℝ → ℝ
  hp0 : ∀ ω, 0 ≤ p0 ω
  Cm : ℝ × ℝ → ℝ
  hCm : ∀ ω, 0 ≤ Cm ω
  Cflat : ℝ × ℝ → ℝ
  /-- the angular pairing of `eq:transport` with `X` -/
  transport : ∫ ω, Cflat ω ∂skyProb = ∫ ω, (Cm ω - (ray ω).Xi - (ray ω).lin) ∂skyProb
  int_p0 : Integrable (fun ω => (ray ω).X.r 0 ^ 2 * p0 ω) skyProb
  int_ri : Integrable (fun ω => (ray ω).X.r 0 ^ 2) skyProb
  int_Cflat : Integrable Cflat skyProb
  int_Cmix : Integrable (fun ω => Cm ω - (ray ω).Xi - (ray ω).lin) skyProb
  int_integrand : Integrable (fun ω => (ray ω).X.r 0 ^ 2 * p0 ω + Cm ω +
    ((ray ω).dir.QzMu + (ray ω).PicBulk + (ray ω).dir.MatSq) +
    Complex.normSq (minus (ray ω).M) / (ray ω).dir.Lc) skyProb

namespace SolvedNonzeroImpactCone

variable (K : SolvedNonzeroImpactCone)

lemma tr_H (ω : ℝ × ℝ) : (K.ray ω).H 0 0 + (K.ray ω).H 1 1 = divS K.b ω.1 ω.2 := by
  have h := congrArg Complex.re (K.hplus ω)
  rw [plus_Hframe] at h
  simp [plus] at h
  linarith

/-- The intercept `c(ω) = c(a, |b(ω)|)`. -/
def cS (ω : ℝ × ℝ) : ℝ := intercept K.a (Real.sqrt (sqS K.b ω.1 ω.2))

lemma int_u : Integrable (fun ω => (K.ray ω).X.u) skyProb := integrable_skyProb K.hu

lemma cont_cS : Continuous K.cS := continuous_intercept_sky K.ha K.hb K.hsub

/-- The boundary-flux density of `eq:crossG`: `-Re(ζ̄ (H⁺ + u - c))`. -/
def crossF (ω : ℝ × ℝ) : ℝ := -(K.ζ.re * (divS K.b ω.1 ω.2 / 2 + ((K.ray ω).X.u - K.cS ω)) +
  K.ζ.im * (curlS K.b ω.1 ω.2 / 2))

lemma cross_pt (ω : ℝ × ℝ) : (K.ray ω).dir.ReQmuz - (K.ray ω).dir.jcross -
    (K.ray ω).dir.Qvhat K.ζ = K.crossF ω := by
  have h := (K.ray ω).cross_ray
  rw [K.fit_plus ω, K.hplus ω, plus_Hframe, K.hra ω, K.hrd ω] at h
  rw [h, crossF, cS]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

lemma cont_crossF : ContinuousOn K.crossF skyDomain := by
  have hb1 : ContDiff ℝ 1 K.b := K.hb.of_le (by norm_num)
  have hd := (continuous_divS hb1).continuousOn (s := skyDomain)
  have hc := (continuous_curlS hb1).continuousOn (s := skyDomain)
  exact ((continuousOn_const.mul ((hd.div_const 2).add (K.hu.sub K.cont_cS.continuousOn))).add
    (continuousOn_const.mul (hc.div_const 2))).neg

lemma integral_crossF : ∫ ω, K.crossF ω ∂skyProb = 0 := by
  have hb1 : ContDiff ℝ 1 K.b := K.hb.of_le (by norm_num)
  have iD : Integrable (fun ω : ℝ × ℝ => divS K.b ω.1 ω.2 / 2) skyProb :=
    integrable_skyProb ((continuous_divS hb1).div_const 2).continuousOn
  have iC : Integrable (fun ω : ℝ × ℝ => curlS K.b ω.1 ω.2 / 2) skyProb :=
    integrable_skyProb ((continuous_curlS hb1).div_const 2).continuousOn
  have ic : Integrable K.cS skyProb := integrable_skyProb K.cont_cS.continuousOn
  have iuc : Integrable (fun ω => (K.ray ω).X.u - K.cS ω) skyProb := K.int_u.sub ic
  have e1 : ∫ ω, divS K.b ω.1 ω.2 / 2 ∂skyProb = 0 := by
    rw [integral_div, integral_divS_skyProb hb1 K.htan, zero_div]
  have e2 : ∫ ω, curlS K.b ω.1 ω.2 / 2 ∂skyProb = 0 := by
    rw [integral_div, integral_curlS_skyProb hb1, zero_div]
  have e3 : ∫ ω, ((K.ray ω).X.u - K.cS ω) ∂skyProb = 0 := by
    rw [integral_sub K.int_u ic]
    simp only [cS]
    rw [← K.fit_mean, sub_self]
  have e4 := integral_add iD iuc
  have h1 : Integrable (fun ω : ℝ × ℝ => K.ζ.re * (divS K.b ω.1 ω.2 / 2 +
      ((K.ray ω).X.u - K.cS ω))) skyProb := (iD.add iuc).const_mul _
  have h2 : Integrable (fun ω : ℝ × ℝ => K.ζ.im * (curlS K.b ω.1 ω.2 / 2)) skyProb :=
    iC.const_mul _
  simp only [crossF]
  rw [integral_neg, integral_add h1 h2, integral_const_mul, integral_const_mul, e4, e1, e2, e3]
  simp

/-- The fitted cone of the solved rays. -/
def toFitted : FittedCone where
  a := K.a
  ha := K.ha
  b := K.b
  hb := K.hb
  htan := K.htan
  hsub := K.hsub
  ζ := K.ζ
  aC := Real.sqrt (∫ ω, (K.ray ω).X.r 0 ^ 2 ∂skyProb)
  Estar2 := ∫ ω, ((K.ray ω).X.u + (K.ray ω).X.r 0 ^ 2 * K.p0 ω + K.Cflat ω) ∂skyProb
  u := fun ω => (K.ray ω).X.u
  ri := fun ω => (K.ray ω).X.r 0
  p0 := K.p0
  Cm := K.Cm
  Pp := fun ω => (K.ray ω).Ppoly
  PicBulk := fun ω => (K.ray ω).PicBulk
  M := fun ω => (K.ray ω).M
  ray := fun ω => (K.ray ω).dir
  hLc := fun ω => by
    show Lker (K.ray ω).a (K.ray ω).d = _
    rw [K.hra ω, K.hrd ω]
  first := by
    have hpt : ∀ ω, (K.ray ω).X.r 0 ^ 2 * K.p0 ω + K.Cm ω + (K.ray ω).Ppoly + (K.ray ω).dir.frj =
        (((K.ray ω).X.r 0 ^ 2 * K.p0 ω + (K.ray ω).X.u) + (K.Cm ω - (K.ray ω).Xi -
          (K.ray ω).lin)) - K.a / 2 - (K.ray ω).X.r 0 ^ 2 / (2 * K.a) := fun ω => by
      have h := (K.ray ω).first_ray
      rw [K.hra ω] at h
      rw [(K.ray ω).X.r_sq le_rfl]
      linarith
    have hE : ∫ ω, ((K.ray ω).X.u + (K.ray ω).X.r 0 ^ 2 * K.p0 ω + K.Cflat ω) ∂skyProb =
        (∫ ω, (K.ray ω).X.u ∂skyProb) + (∫ ω, (K.ray ω).X.r 0 ^ 2 * K.p0 ω ∂skyProb) +
          ∫ ω, (K.Cm ω - (K.ray ω).Xi - (K.ray ω).lin) ∂skyProb := by
      have i1 : Integrable (fun ω => (K.ray ω).X.u + (K.ray ω).X.r 0 ^ 2 * K.p0 ω) skyProb :=
        K.int_u.add K.int_p0
      rw [integral_add i1 K.int_Cflat, integral_add K.int_u K.int_p0, K.transport]
    have hR : ∫ ω, ((K.ray ω).X.r 0 ^ 2 * K.p0 ω + K.Cm ω + (K.ray ω).Ppoly +
        (K.ray ω).dir.frj) ∂skyProb =
        (∫ ω, (K.ray ω).X.r 0 ^ 2 * K.p0 ω ∂skyProb) + (∫ ω, (K.ray ω).X.u ∂skyProb) +
          (∫ ω, (K.Cm ω - (K.ray ω).Xi - (K.ray ω).lin) ∂skyProb) - K.a / 2 -
          (∫ ω, (K.ray ω).X.r 0 ^ 2 ∂skyProb) / (2 * K.a) := by
      simp_rw [hpt]
      have j1 : Integrable (fun ω => (K.ray ω).X.r 0 ^ 2 * K.p0 ω + (K.ray ω).X.u) skyProb :=
        K.int_p0.add K.int_u
      have j2 : Integrable (fun ω => (K.ray ω).X.r 0 ^ 2 * K.p0 ω + (K.ray ω).X.u +
          (K.Cm ω - (K.ray ω).Xi - (K.ray ω).lin)) skyProb := j1.add K.int_Cmix
      have j3 : Integrable (fun ω => (K.ray ω).X.r 0 ^ 2 * K.p0 ω + (K.ray ω).X.u +
          (K.Cm ω - (K.ray ω).Xi - (K.ray ω).lin) - K.a / 2) skyProb :=
        j2.sub (integrable_const _)
      have j4 : Integrable (fun ω => (K.ray ω).X.r 0 ^ 2 / (2 * K.a)) skyProb :=
        K.int_ri.div_const _
      rw [integral_sub j3 j4, integral_sub j2 (integrable_const _), integral_add j1 K.int_Cmix,
        integral_add K.int_p0 K.int_u]
      simp only [integral_const, smul_eq_mul]
      rw [MeasureTheory.integral_div]
      simp
    rw [hR, hE, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    have := K.ha
    field_simp
    ring
  green := fun ω => by
    have h := (K.ray ω).green_ray
    rw [K.tr_H ω, K.hdet ω] at h
    simp only [NonzeroImpactRay.L] at h
    rw [K.hra ω, K.hrd ω] at h
    exact h
  fit_mean := K.fit_mean
  fit_plus := K.fit_plus
  cross := by
    rw [← K.integral_crossF]
    exact integral_congr_ae (Eventually.of_forall K.cross_pt)
  picone := fun ω => by
    have h := (K.ray ω).picone_ray
    rw [K.fit_plus ω, K.hra ω, K.hrd ω] at h
    exact h
  int_integrand := K.int_integrand
  int_cross := (integrable_skyProb K.cont_crossF).congr
    (Eventually.of_forall fun ω => (K.cross_pt ω).symm)
  int_u := K.int_u

/-- **`SquaresHyp` for a cone of solved nonzero-impact rays.** -/
theorem squaresHyp : SquaresHyp skyProb K.toFitted.toRayData K.toFitted.a K.toFitted.aC K.ζ
    K.toFitted.Estar2 :=
  K.toFitted.squaresHyp

/-- **`eq:squares` at nonzero impact for solved rays.** -/
theorem squares : K.toFitted.Estar2 - K.toFitted.aC =
    (K.a - K.toFitted.aC) ^ 2 / (2 * K.a) + K.a / 2 * normSq K.ζ +
      ∫ ω, K.toFitted.toRayData.integrand ω ∂skyProb :=
  K.toFitted.thm_squares

/-- **`2𝓔_* ≥ a∘` at nonzero impact for solved rays.** -/
theorem energy_ge : K.toFitted.aC ≤ K.toFitted.Estar2 :=
  K.toFitted.energy_ge K.hp0 K.hCm (fun ω => (K.ray ω).PicBulk_nonneg)
    fun ω s _ => (K.ray ω).X.hj0 s

/-- **Rigidity at nonzero impact for solved rays.** -/
theorem rigidity (heq : K.toFitted.Estar2 = K.toFitted.aC) : K.a = K.toFitted.aC ∧ K.ζ = 0 :=
  K.toFitted.rigidity K.hp0 K.hCm (fun ω => (K.ray ω).PicBulk_nonneg)
    (fun ω s _ => (K.ray ω).X.hj0 s) heq

end SolvedNonzeroImpactCone

end

end NullPenrose.NonzeroImpactFull
