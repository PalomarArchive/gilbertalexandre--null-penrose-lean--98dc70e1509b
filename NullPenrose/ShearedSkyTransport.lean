module

public import NullPenrose.NonzeroImpactWitness
public import NullPenrose.NullConstraints

/-!
# The sky half of `eq:transport` for sheared generators

`SkyTransport` derives the sky identity `transport` of `SolvedNonzeroImpactCone` for round
generators. Here the sky half is proved for an arbitrary family of sky fields, and the per-ray
half is split into the three identities of the proof of `prop:first`, stated for general one-break
sheared coframes (`NonzeroImpactRay`) with shear, null energy `j` and matter flux:

* **The torsion step paired with `X`** (`paired_transport`): from `NullConstraints.torsion_transport`
  (`ℒE = Eξ`, `eq:transport`), `X·ℒE = (EᵀX)·ξ` in a chart.
* **Stokes and Fubini for a family of fields** (`sky_pairing_zero_sheared`): for fields `Z_s`
  tangent to the sphere, differentiable at its points, with continuous frame derivatives, whose
  spherical divergences are jointly continuous and dominated by an integrable function of `s`,
  `ω ↦ ∫_0^∞ div_S Z_s(ω) ds` is sky-integrable with sky mean zero.
* **`ShearedSkyCone`**: per sky point a sheared ray in the adapted frame of `b`, the current `𝔴`, the
  comparison current `𝔴_*` (`eq:comparison`), the matter densities `r²e`, `r²J_m(V)`, `jr²|V|²`
  (with the cone bound `e - J_m(V) + j|V|² ≥ 0`), and the radial densities `X·ℒE`, `cof(∇X):E`.
  Its per-ray hypotheses are the three identities of the proof of `prop:first`: the angular
  Leibniz rule `div_S Z_s = X·ℒE + cof(∇X):E` (pointwise in `s`), the radial exchange
  `∫ X·ℒE = ∫ (2𝔴·𝔴_* + r²J_m(V))` of `eq:transport` paired with `X`, and `eq:rho` integrated,
  `Ξ = ∫ (|𝔴_*|² + jr²|V|²)`. From them the per-ray pairing
  `∫(|𝔴|² + r²e) - 𝒞 + Ξ + lin = ∫_0^∞ div_S Z_s` (`pairing`) and, with Stokes and Fubini, the sky
  identity `transport` are **derived**, as are `hplus`, `hdet` (adapted frame) and every sky
  integrability field: `ShearedSkyCone.toSolved`, `energy_ge`, `rigidity`.
* **Witnesses.** Round cones are sheared cones (`RoundSkyCone.toSheared`), so the solved cone of
  `NonzeroImpactWitness` at `b ≠ 0` is one (`exists_sheared_cone_b_ne_zero`); and the cone whose
  every generator is the genuinely sheared one-break coframe `GeneralCoframeReduction.wRay`
  (`β(0) = -1/2 ≠ 0`) at `b = 0` is one (`exists_sheared_cone_shear`).
-/

@[expose] public section

namespace NullPenrose.ShearedSkyTransport

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.RayFamily NullPenrose.SkyTransport

/-! ## 1. The torsion step paired with `X` -/

/-- **`eq:transport` paired with `X`, pointwise**: under `eq:etaint` (`η = ι_ξ dΩ_γ`), the torsion
step gives `ℒE = Eξ` (`NullConstraints.torsion_transport`), hence `X·ℒE = (EᵀX)·ξ`. -/
theorem paired_transport {E Φ Θ₀ Θ₁ : M2} (hdet : (E * Φ).det ≠ 0) (hΦ : Φ.det ≠ 0)
    {ωγ ξ : Fin 2 → ℝ} (hη : NullConstraints.conn (E * Φ) Θ₀ Θ₁ - ωγ = NullConstraints.iotaC Φ ξ)
    (X : Fin 2 → ℝ) :
    X ⬝ᵥ NullConstraints.lieE (E * Φ) Θ₀ Θ₁ Φ ωγ = ((Matrix.transpose E).mulVec X) ⬝ᵥ ξ := by
  rw [NullConstraints.torsion_transport hdet hΦ hη, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

/-! ## 2. Stokes and Fubini for a family of sky fields -/

/-- The spherical divergence of `Z_s` at the sky point `ω`. -/
def divZS (Z : ℝ → V3 → V3) (s : ℝ) (ω : ℝ × ℝ) : ℝ :=
  divD (fun θ φ => fderiv ℝ (Z s) (nVec θ φ)) ω.1 ω.2

/-- **A regular family of sky fields** `Z_s`, `s ≥ 0`: tangent to the unit sphere and
differentiable at its points, with continuous frame derivatives, and with spherical divergence
jointly continuous in `(s, ω)` (clamped to `s ≥ 0`). -/
structure SkyFieldFamily (Z : ℝ → V3 → V3) : Prop where
  hd : ∀ s, 0 ≤ s → ∀ θ φ, DifferentiableAt ℝ (Z s) (nVec θ φ)
  hθ : ∀ s, 0 ≤ s → Continuous fun p : ℝ × ℝ => fderiv ℝ (Z s) (nVec p.1 p.2) (eθ p.1 p.2)
  hφ : ∀ s, 0 ≤ s → Continuous fun p : ℝ × ℝ => fderiv ℝ (Z s) (nVec p.1 p.2) (eφ p.1 p.2)
  htan : ∀ s, 0 ≤ s → ∀ θ φ, Z s (nVec θ φ) ⬝ᵥ nVec θ φ = 0
  hcont : Continuous (Function.uncurry fun s (ω : ℝ × ℝ) => divZS Z (max s 0) ω)

/-- **Stokes for each member of the family**: `⟨div_S Z_s⟩ = 0`. -/
theorem integral_divZS_skyProb {Z : ℝ → V3 → V3} (hZ : SkyFieldFamily Z) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, divZS Z s ω ∂skyProb = 0 :=
  integral_divD_skyProb (fun θ φ => (hZ.hd s hs θ φ).hasFDerivAt) (hZ.hθ s hs) (hZ.hφ s hs)
    (hZ.htan s hs)

/-- **The sky half of `eq:transport` for a family of fields** (`sky_pairing_zero_sheared`):
domination by an integrable function of `s`, Fubini on `(0, ∞) × S²` and Stokes for every `Z_s`
give `⟨∫_0^∞ div_S Z_s ds⟩ = 0`. -/
theorem sky_pairing_zero_sheared {Z : ℝ → V3 → V3} (hZ : SkyFieldFamily Z)
    (hb : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ s, 0 < s → ∀ ω ∈ skyDomain, |divZS Z s ω| ≤ g s) :
    Integrable (fun ω : ℝ × ℝ => ∫ s in Ioi (0:ℝ), divZS Z s ω) skyProb ∧
      ∫ ω, (∫ s in Ioi (0:ℝ), divZS Z s ω) ∂skyProb = 0 := by
  obtain ⟨g, hg, hgb⟩ := hb
  have hsw := sky_radial_swap (F := fun s (ω : ℝ × ℝ) => divZS Z (max s 0) ω) hZ.hcont hg
    fun s hs ω hω => by
      simp only [max_eq_left (le_of_lt hs)]
      exact hgb s hs ω hω
  have he : ∀ ω : ℝ × ℝ, ∫ s in Ioi (0:ℝ), divZS Z (max s 0) ω =
      ∫ s in Ioi (0:ℝ), divZS Z s ω := fun ω =>
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      simp only [max_eq_left (le_of_lt hs)]
  refine ⟨hsw.1.congr (Eventually.of_forall he), ?_⟩
  have h2 := hsw.2
  simp only [he] at h2
  rw [h2, setIntegral_congr_fun measurableSet_Ioi fun s _ =>
    integral_divZS_skyProb hZ (le_max_right s 0)]
  simp

/-! ## 3. Solved cones of sheared generators -/

/-- **A cone of sheared generators fitted to `(a, b, ζ)`.** At every sky point `ω` a one-break
sheared coframe (`NonzeroImpactRay`) tested against the comparison ray of impact `|b(ω)|` in the
adapted frame of `b`; the current `𝔴` and the comparison current `𝔴_*` (`eq:comparison`); the
matter densities `r²e ≥ 0`, `r²J_m(V)` and `jr²|V|²`, with the cone bound
`e - J_m(V) + j|V|² ≥ 0` (`eq:cone`); the radial densities `X·ℒE` and `cof(∇X):E`; and the sky
fields `Z_s` of the angular integration by parts. The per-ray hypotheses are the identities of
the proof of `prop:first`, holding on the sky domain:

* `leibniz`: the angular Leibniz rule `div_S Z_s = X·ℒE + cof(∇X):E`;
* `lin_eq`: `H₁∧𝒯₂ + 𝒯₁∧H₂ = ∫_0^∞ cof(∇X):E` (`eq:nablaX`);
* `exchange`: the radial exchange of `eq:transport` paired with `X` (`paired_transport`),
  `∫_0^∞ X·ℒE = ∫_0^∞ (2𝔴·𝔴_* + r²J_m(V))`;
* `rho`: `eq:rho` integrated, `Ξ = ∫_0^∞ (|𝔴_*|² + jr²|V|²)`;

together with the fitting equations `eq:fit` and integrability. -/
structure ShearedSkyCone where
  a : ℝ
  ha : 0 < a
  b : V3 → V3
  hb : ContDiff ℝ 2 b
  htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  hsub : ∀ θ φ, sqS b θ φ < dc a ^ 2
  ζ : ℂ
  /-- the generators -/
  ray : ℝ × ℝ → NonzeroImpactRay
  hra : ∀ ω, (ray ω).a = a
  hrd : ∀ ω, (ray ω).d = Real.sqrt (sqS b ω.1 ω.2)
  hH : ∀ ω, (ray ω).H = AdaptedFrame.Hadapt b ω.1 ω.2
  hu : ContinuousOn (fun ω => (ray ω).X.u) skyDomain
  hri : ContinuousOn (fun ω => (ray ω).X.r 0) skyDomain
  p0 : ℝ × ℝ → ℝ
  hp0 : ∀ ω, 0 ≤ p0 ω
  hp0c : ContinuousOn p0 skyDomain
  /-- the current `𝔴` and the comparison current `𝔴_*` -/
  w : ℝ → ℝ × ℝ → V3
  wst : ℝ → ℝ × ℝ → V3
  /-- the matter densities `r²e`, `r²J_m(V)`, `jr²|V|²` -/
  re : ℝ → ℝ × ℝ → ℝ
  JmV : ℝ → ℝ × ℝ → ℝ
  jV : ℝ → ℝ × ℝ → ℝ
  hre : ∀ s ω, 0 ≤ re s ω
  hcone : ∀ s ω, 0 ≤ re s ω - JmV s ω + jV s ω
  /-- the radial densities `X·ℒE` and `cof(∇X):E` -/
  XLE : ℝ → ℝ × ℝ → ℝ
  linD : ℝ → ℝ × ℝ → ℝ
  /-- the sky fields `Z_s` -/
  Z : ℝ → V3 → V3
  hZ : SkyFieldFamily Z
  hZb : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ s, 0 < s → ∀ ω ∈ skyDomain, |divZS Z s ω| ≤ g s
  /-- the flat energy density `|𝔴|² + r²e`: continuity and domination -/
  hflat : Continuous (Function.uncurry fun s (ω : ℝ × ℝ) =>
    w (max s 0) ω ⬝ᵥ w (max s 0) ω + re (max s 0) ω)
  hflatb : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ s, 0 < s → ∀ ω ∈ skyDomain, |w s ω ⬝ᵥ w s ω + re s ω| ≤ g s
  /-- per-ray integrability -/
  iX : ∀ ω ∈ skyDomain, IntegrableOn (fun s => XLE s ω) (Ioi 0)
  iC : ∀ ω ∈ skyDomain, IntegrableOn (fun s => (w s ω - wst s ω) ⬝ᵥ (w s ω - wst s ω) +
    (re s ω - JmV s ω + jV s ω)) (Ioi 0)
  iR : ∀ ω ∈ skyDomain, IntegrableOn (fun s => wst s ω ⬝ᵥ wst s ω + jV s ω) (Ioi 0)
  /-- the per-ray identities of `prop:first` -/
  leibniz : ∀ ω ∈ skyDomain, ∀ s, 0 < s → divZS Z s ω = XLE s ω + linD s ω
  lin_eq : ∀ ω ∈ skyDomain, (ray ω).lin = ∫ s in Ioi (0:ℝ), linD s ω
  exchange : ∀ ω ∈ skyDomain, ∫ s in Ioi (0:ℝ), XLE s ω =
    ∫ s in Ioi (0:ℝ), (2 * (w s ω ⬝ᵥ wst s ω) + JmV s ω)
  rho : ∀ ω ∈ skyDomain, (ray ω).Xi = ∫ s in Ioi (0:ℝ), (wst s ω ⬝ᵥ wst s ω + jV s ω)
  /-- `eq:fit` -/
  fit_mean : ∫ ω, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb =
    ∫ ω, (ray ω).X.u ∂skyProb
  fit_plus : ∀ ω, (ray ω).ζr = ζ

namespace ShearedSkyCone

variable (C : ShearedSkyCone)

/-- The flat energy `∫_0^∞ (|𝔴|² + r²e)` of `eq:flat`. -/
def Cflat (ω : ℝ × ℝ) : ℝ := ∫ s in Ioi (0:ℝ), (C.w s ω ⬝ᵥ C.w s ω + C.re s ω)

/-- The current square `𝒞 = ∫_0^∞ (|𝔴 - 𝔴_*|² + r²(e - J_m(V) + j|V|²))` of `eq:first`. -/
def Cm (ω : ℝ × ℝ) : ℝ := ∫ s in Ioi (0:ℝ),
  ((C.w s ω - C.wst s ω) ⬝ᵥ (C.w s ω - C.wst s ω) + (C.re s ω - C.JmV s ω + C.jV s ω))

lemma Cm_nonneg (ω : ℝ × ℝ) : 0 ≤ C.Cm ω :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => add_nonneg (dot_self_nonneg' _) (C.hcone s ω)

lemma integrableOn_flat {ω : ℝ × ℝ} (hω : ω ∈ skyDomain) :
    IntegrableOn (fun s => C.w s ω ⬝ᵥ C.w s ω + C.re s ω) (Ioi 0) := by
  obtain ⟨g, hg, hgb⟩ := C.hflatb
  have hc : Continuous fun s => C.w (max s 0) ω ⬝ᵥ C.w (max s 0) ω + C.re (max s 0) ω :=
    C.hflat.uncurry_right ω
  have h1 : IntegrableOn (fun s => C.w (max s 0) ω ⬝ᵥ C.w (max s 0) ω + C.re (max s 0) ω)
      (Ioi 0) := by
    refine Integrable.mono' hg hc.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) => ?_)
    rw [Real.norm_eq_abs, max_eq_left hs.le]
    exact hgb s hs ω hω
  exact IntegrableOn.congr_fun h1 (fun s (hs : s ∈ Ioi 0) => by
    simp only [max_eq_left (le_of_lt hs)]) measurableSet_Ioi

/-- **The per-ray pairing of `eq:transport` with `X`**, derived from the angular Leibniz rule,
the radial exchange and `eq:rho`: `∫(|𝔴|² + r²e) - 𝒞 + Ξ + lin = ∫_0^∞ div_S Z_s`. -/
theorem pairing {ω : ℝ × ℝ} (hω : ω ∈ skyDomain) :
    C.Cflat ω - C.Cm ω + (C.ray ω).Xi + (C.ray ω).lin = ∫ s in Ioi (0:ℝ), divZS C.Z s ω := by
  have iF := C.integrableOn_flat hω
  have iC := C.iC ω hω
  have iR := C.iR ω hω
  have iX := C.iX ω hω
  -- the integrand of the exchange: `2𝔴·𝔴_* + r²J_m(V) = flat - 𝒞-density + ρ-density`
  have hP : IntegrableOn (fun s => 2 * (C.w s ω ⬝ᵥ C.wst s ω) + C.JmV s ω) (Ioi 0) :=
    ((iF.sub iC).add iR).congr_fun (fun s _ => by
      simp only [Pi.add_apply, Pi.sub_apply, sub_dotProduct, dotProduct_sub,
        dotProduct_comm (C.wst s ω) (C.w s ω)]
      ring) measurableSet_Ioi
  -- `cof(∇X):E = div_S Z_s - X·ℒE`
  have hdivc : Continuous fun s => divZS C.Z (max s 0) ω := C.hZ.hcont.uncurry_right ω
  have iD : IntegrableOn (fun s => divZS C.Z s ω) (Ioi 0) := by
    obtain ⟨g, hg, hgb⟩ := C.hZb
    have h1 : IntegrableOn (fun s => divZS C.Z (max s 0) ω) (Ioi 0) := by
      refine Integrable.mono' hg hdivc.aestronglyMeasurable.restrict ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun s (hs : 0 < s) => ?_)
      rw [Real.norm_eq_abs, max_eq_left hs.le]
      exact hgb s hs ω hω
    exact IntegrableOn.congr_fun h1 (fun s (hs : s ∈ Ioi 0) => by
      simp only [max_eq_left (le_of_lt hs)]) measurableSet_Ioi
  have hD : ∫ s in Ioi (0:ℝ), divZS C.Z s ω =
      (∫ s in Ioi (0:ℝ), C.XLE s ω) + ∫ s in Ioi (0:ℝ), C.linD s ω := by
    have iL : IntegrableOn (fun s => C.linD s ω) (Ioi 0) :=
      (iD.sub iX).congr_fun (fun s (hs : 0 < s) => by
        simp only [Pi.sub_apply, C.leibniz ω hω s hs]; ring) measurableSet_Ioi
    rw [← integral_add iX iL]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => C.leibniz ω hω s hs
  have hFC : C.Cflat ω - C.Cm ω = (∫ s in Ioi (0:ℝ), (2 * (C.w s ω ⬝ᵥ C.wst s ω) + C.JmV s ω)) -
      ∫ s in Ioi (0:ℝ), (C.wst s ω ⬝ᵥ C.wst s ω + C.jV s ω) := by
    unfold Cflat Cm
    rw [← integral_sub iF iC, ← integral_sub hP iR]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (C.wst s ω) (C.w s ω)]
    ring
  rw [hFC, hD, C.exchange ω hω, C.rho ω hω, C.lin_eq ω hω]
  ring

/-- The sky half: `⟨∫_0^∞ div_S Z_s⟩ = 0`. -/
lemma sky : Integrable (fun ω : ℝ × ℝ => ∫ s in Ioi (0:ℝ), divZS C.Z s ω) skyProb ∧
    ∫ ω, (∫ s in Ioi (0:ℝ), divZS C.Z s ω) ∂skyProb = 0 :=
  sky_pairing_zero_sheared C.hZ C.hZb

/-- The flat energy is sky-integrable. -/
lemma int_Cflat : Integrable C.Cflat skyProb := by
  obtain ⟨g, hg, hgb⟩ := C.hflatb
  have hsw := sky_radial_swap C.hflat hg fun s hs ω hω => by
    simp only [max_eq_left (le_of_lt hs)]
    exact hgb s hs ω hω
  refine hsw.1.congr (Eventually.of_forall fun ω => ?_)
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by
    simp only [max_eq_left (le_of_lt hs)]

lemma pairing_ae : ∀ᵐ ω ∂skyProb, C.Cm ω - (C.ray ω).Xi - (C.ray ω).lin =
    C.Cflat ω - ∫ s in Ioi (0:ℝ), divZS C.Z s ω := by
  filter_upwards [ae_skyDomain] with ω hω
  have := C.pairing hω
  linarith

lemma int_Cmix : Integrable (fun ω => C.Cm ω - (C.ray ω).Xi - (C.ray ω).lin) skyProb :=
  (C.int_Cflat.sub C.sky.1).congr (C.pairing_ae.mono fun _ h => h.symm)

/-- **`eq:transport` paired with `X`, derived** for sheared generators:
`⟨∫(|𝔴|² + r²e)⟩ = ⟨𝒞 - Ξ - lin⟩`. -/
theorem transport : ∫ ω, C.Cflat ω ∂skyProb =
    ∫ ω, (C.Cm ω - (C.ray ω).Xi - (C.ray ω).lin) ∂skyProb := by
  rw [integral_congr_ae C.pairing_ae, integral_sub C.int_Cflat C.sky.1, C.sky.2, sub_zero]

lemma hplus (ω : ℝ × ℝ) : plus (C.ray ω).H = plus (Hframe C.b ω.1 ω.2) := by
  rw [C.hH ω, AdaptedFrame.plus_Hadapt]

lemma hdet (ω : ℝ × ℝ) : (C.ray ω).H.det = detS C.b ω.1 ω.2 := by
  rw [C.hH ω, AdaptedFrame.det_Hadapt]

lemma int_ri : Integrable (fun ω => (C.ray ω).X.r 0 ^ 2) skyProb :=
  integrable_skyProb (C.hri.pow 2)

lemma int_p0 : Integrable (fun ω => (C.ray ω).X.r 0 ^ 2 * C.p0 ω) skyProb :=
  integrable_skyProb ((C.hri.pow 2).mul C.hp0c)

/-- **A solved nonzero-impact cone of sheared generators**: `hplus`, `hdet` (adapted frame),
`transport` (per-ray pairing, Stokes and Fubini), the sky integrability fields and
`int_integrand` are derived. -/
def toSolved : NonzeroImpactFull.SolvedNonzeroImpactCone where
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
  hplus := C.hplus
  hdet := C.hdet
  fit_mean := C.fit_mean
  fit_plus := C.fit_plus
  hu := C.hu
  p0 := C.p0
  hp0 := C.hp0
  Cm := C.Cm
  hCm := C.Cm_nonneg
  Cflat := C.Cflat
  transport := C.transport
  int_p0 := C.int_p0
  int_ri := C.int_ri
  int_Cflat := C.int_Cflat
  int_Cmix := C.int_Cmix
  int_integrand := int_integrand_of C.ha C.hb C.hsub C.hra C.hrd C.hplus C.hdet C.fit_plus
    C.hu C.int_p0 C.int_ri C.int_Cmix

/-- **`2𝓔_* ≥ a∘` for a fitted cone of sheared generators.** -/
theorem energy_ge : C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 :=
  C.toSolved.energy_ge

/-- **Rigidity for a fitted cone of sheared generators.** -/
theorem rigidity (heq : C.toSolved.toFitted.Estar2 = C.toSolved.toFitted.aC) :
    C.a = C.toSolved.toFitted.aC ∧ C.ζ = 0 :=
  C.toSolved.rigidity heq

end ShearedSkyCone

/-! ## 4. Round cones are sheared cones -/

namespace RoundCone

variable (C : RoundSkyCone)

lemma hYD : ∀ θ φ, sqS C.b θ φ ∈ YD C.a := fun θ φ =>
  YD_of_sub C.ha (dot_self_nonneg' _) (C.hsub θ φ)

lemma divZS_Zs {s : ℝ} (hs : 0 ≤ s) (ω : ℝ × ℝ) :
    divZS (fun s => Zs C.a C.b C.u s) s ω = divZ C.a C.b C.u s ω.1 ω.2 :=
  divD_Zs C.ha C.hb1 C.hu hs C.htan (hYD C) ω.1 ω.2

/-- The pairing fields `Z_s = (s + u) k_a(R_{|b|²}(s)) b` form a regular family. -/
lemma skyFieldFamily_Zs : SkyFieldFamily (fun s => Zs C.a C.b C.u s) where
  hd s hs θ φ := differentiableAt_Zs C.ha C.hb1 C.hu hs (x := nVec θ φ) (hYD C θ φ)
  hθ s hs := continuous_fderivZs_frame C.ha C.hb1 C.hu (hYD C) hs continuous_eθ
  hφ s hs := continuous_fderivZs_frame C.ha C.hb1 C.hu (hYD C) hs continuous_eφ
  htan s _ θ φ := by
    simp only [Zs, smul_dotProduct, C.htan _ (nVec_dot_self θ φ), smul_eq_mul, mul_zero]
  hcont := by
    have e : (Function.uncurry fun s (ω : ℝ × ℝ) =>
        divZS (fun s => Zs C.a C.b C.u s) (max s 0) ω) =
        Function.uncurry fun s (ω : ℝ × ℝ) => divZ C.a C.b C.u (max s 0) ω.1 ω.2 := by
      funext ⟨s, ω⟩
      simp only [Function.uncurry_apply_pair]
      exact divZS_Zs C (le_max_right s 0) ω
    rw [e]
    exact continuous_divZc C.ha C.hb1 C.hsub C.hu

lemma divZS_bound : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
    ∀ s, 0 < s → ∀ ω ∈ skyDomain, |divZS (fun s => Zs C.a C.b C.u s) s ω| ≤ g s := by
  obtain ⟨K, hK0, hK⟩ := exists_divZ_bound C.ha C.hb1 C.hsub C.hu C.hupos
  refine ⟨fun s => K / (s + C.a) ^ 2, integrableOn_inv_sq C.ha hK0, fun s hs ω hω => ?_⟩
  rw [divZS_Zs C hs.le]
  exact hK s hs.le ω hω

lemma flat_bound : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ s, 0 < s → ∀ ω ∈ skyDomain,
    |RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s ⬝ᵥ
      RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s + 0| ≤ g s := by
  have hun := C.cont_un
  have hg := continuous_gradS C.hu
  obtain ⟨m, hm, hmle⟩ := exists_lower_sky hun fun ω => C.hupos ω.1 ω.2
  have hune : ∀ ω : ℝ × ℝ, C.u (nVec ω.1 ω.2) ≠ 0 := fun ω => (C.hupos ω.1 ω.2).ne'
  have hNf : Continuous fun ω : ℝ × ℝ => |C.Cv ω ⬝ᵥ C.Cv ω| / C.u (nVec ω.1 ω.2) ^ 2 +
      2 * |C.Cv ω ⬝ᵥ gradS C.u ω.1 ω.2| / C.u (nVec ω.1 ω.2) +
      |gradS C.u ω.1 ω.2 ⬝ᵥ gradS C.u ω.1 ω.2| :=
    ((((C.hCv.dotProduct C.hCv).abs.div (hun.pow 2) fun ω => pow_ne_zero 2 (hune ω))).add
      ((continuous_const.mul (C.hCv.dotProduct hg).abs).div hun hune)).add
        (hg.dotProduct hg).abs
  obtain ⟨B, hB0, hB⟩ := exists_bound_sky hNf
  refine ⟨fun s => B / (s + m) ^ 2, integrableOn_inv_sq hm hB0, fun s hs ω hω => ?_⟩
  have hN := skyRay_isRound C.ha C.hsub C.hupos ω
  have h1 := hN.wv2_le (C.Cv ω) (gradS C.u ω.1 ω.2) hs.le
  rw [skyRay_u] at h1
  have hum : m ≤ C.u (nVec ω.1 ω.2) := hmle ω hω
  have hup := C.hupos ω.1 ω.2
  rw [add_zero]
  calc _ ≤ _ := h1
    _ ≤ B / (s + C.u (nVec ω.1 ω.2)) ^ 2 :=
      div_le_div_of_nonneg_right (le_trans (le_abs_self _) (hB ω hω)) (sq_nonneg _)
    _ ≤ B / (s + m) ^ 2 :=
      div_le_div_of_nonneg_left hB0 (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)

lemma hbb (ω : ℝ × ℝ) : C.b (nVec ω.1 ω.2) ⬝ᵥ C.b (nVec ω.1 ω.2) = (C.ray ω).d ^ 2 := by
  rw [skyRay_d, Real.sq_sqrt (show 0 ≤ sqS C.b ω.1 ω.2 from dot_self_nonneg' _)]; rfl

/-- **The radial exchange for a round ray** (`RoundRay.Cflat_sub_Cm` and `eq:rho`):
`∫ k_a ∇u·b = ∫ 2𝔴·𝔴_*`. -/
lemma exchange (ω : ℝ × ℝ) :
    ∫ s in Ioi (0:ℝ), kap C.a (sqS C.b ω.1 ω.2) s * fderiv ℝ C.u (nVec ω.1 ω.2)
      (C.b (nVec ω.1 ω.2)) =
    ∫ s in Ioi (0:ℝ), (2 * (RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s ⬝ᵥ
      (RoundRay.mR (C.ray ω) s • C.b (nVec ω.1 ω.2))) + 0) := by
  have hN := skyRay_isRound C.ha C.hsub C.hupos ω
  have h1 := hN.Cflat_sub_Cm (C.Cv ω) (gradS C.u ω.1 ω.2) (C.b (nVec ω.1 ω.2)) (hbb C ω)
  rw [gradS_dot C.htan, hN.Xi_eq] at h1
  have iw := hN.integrableOn_wv2 (C.Cv ω) (gradS C.u ω.1 ω.2)
  have idv := hN.integrableOn_dv2 (C.Cv ω) (gradS C.u ω.1 ω.2) (C.b (nVec ω.1 ω.2)) (hbb C ω)
  have im := hN.integrableOn_wm2
  have e : ∫ s in Ioi (0:ℝ), (2 * (RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s ⬝ᵥ
      (RoundRay.mR (C.ray ω) s • C.b (nVec ω.1 ω.2))) + 0) =
      RoundRay.Cflat (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) -
        RoundRay.Cm (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) (C.b (nVec ω.1 ω.2)) +
        ∫ s in Ioi (0:ℝ), (C.ray ω).d ^ 2 * RoundRay.mR (C.ray ω) s ^ 2 := by
    unfold RoundRay.Cflat RoundRay.Cm
    have e1 := integral_sub iw idv
    have e2 := integral_add (iw.sub idv) im
    simp only [Pi.sub_apply] at e2
    rw [← e1, ← e2]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [RoundRay.dv_dot_dv _ _ _ (hbb C ω)]
    simp only [dotProduct_smul, smul_eq_mul]
    ring
  have hk : ∫ s in Ioi (0:ℝ), kap C.a (sqS C.b ω.1 ω.2) s =
      ∫ s in Ioi (0:ℝ), k (C.ray ω).a ((C.ray ω).R s) := rfl
  rw [e, h1, MeasureTheory.integral_mul_const, hk]
  ring

/-- **Round cones are sheared cones**: the round generators carry no shear, `j = e = J_m = 0`,
`𝔴_* = m b`, `X·ℒE = k_a ∇u·b` and `cof(∇X):E = (s + u)(k_a div b + 2κ' ⟨∇_b b, b⟩)`. -/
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
  hu := C.cont_u
  hri := C.cont_un.continuousOn.congr fun ω _ => skyRay_r0 C.ha C.hsub C.hupos ω
  p0 := C.p0
  hp0 := C.hp0
  hp0c := C.hp0c
  w := fun s ω => RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) s
  wst := fun s ω => RoundRay.mR (C.ray ω) s • C.b (nVec ω.1 ω.2)
  re := fun _ _ => 0
  JmV := fun _ _ => 0
  jV := fun _ _ => 0
  hre := fun _ _ => le_rfl
  hcone := fun _ _ => by norm_num
  XLE := fun s ω => kap C.a (sqS C.b ω.1 ω.2) s * fderiv ℝ C.u (nVec ω.1 ω.2)
    (C.b (nVec ω.1 ω.2))
  linD := fun s ω => (s + C.u (nVec ω.1 ω.2)) * (kap C.a (sqS C.b ω.1 ω.2) s *
    divS C.b ω.1 ω.2 + 2 * kap' C.a (sqS C.b ω.1 ω.2) s * βS C.b ω.1 ω.2)
  Z := fun s => Zs C.a C.b C.u s
  hZ := skyFieldFamily_Zs C
  hZb := divZS_bound C
  hflat := by
    have e : (Function.uncurry fun s (ω : ℝ × ℝ) =>
        RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) (max s 0) ⬝ᵥ
          RoundRay.wv (C.ray ω) (C.Cv ω) (gradS C.u ω.1 ω.2) (max s 0) + (0 : ℝ)) =
        Function.uncurry C.wv2c := by
      funext ⟨s, ω⟩
      simp only [Function.uncurry_apply_pair, add_zero]
      rfl
    rw [e]
    exact C.continuous_wv2c
  hflatb := flat_bound C
  iX := fun ω _ =>
    (skyRay_isRound C.ha C.hsub C.hupos ω).integrableOn_k.mul_const _
  iC := fun ω _ => by
    have h := (skyRay_isRound C.ha C.hsub C.hupos ω).integrableOn_dv2 (C.Cv ω)
      (gradS C.u ω.1 ω.2) (C.b (nVec ω.1 ω.2)) (hbb C ω)
    refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
    simp only [sub_self, add_zero]
    rfl
  iR := fun ω _ => by
    have h := (skyRay_isRound C.ha C.hsub C.hupos ω).integrableOn_wm2
    refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, add_zero, hbb C ω]
    ring
  leibniz := fun ω _ s hs => divZS_Zs C hs.le ω
  lin_eq := fun ω _ => lin_skyRay C.ha C.hsub C.hupos ω C.htan
  exchange := fun ω _ => exchange C ω
  rho := fun ω _ => by
    rw [(skyRay_isRound C.ha C.hsub C.hupos ω).Xi_eq]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, add_zero, hbb C ω]
    ring
  fit_mean := C.fit_mean
  fit_plus := C.fit_plus

end RoundCone

/-- **A sheared-cone solution with `b ≠ 0`**: the solved round cone of `NonzeroImpactWitness` at
`b(x) = (e₃ - x₃x)/4`, as a `ShearedSkyCone`. -/
theorem exists_sheared_cone_b_ne_zero : ∃ C : ShearedSkyCone,
    (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧ C.ζ = 0 ∧
      C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 := by
  refine ⟨RoundCone.toSheared NonzeroImpactWitness.witnessCone,
    ⟨![1, 0, 0], by rw [dot3]; simp, fun h => ?_⟩, rfl, ShearedSkyCone.energy_ge _⟩
  have := congrFun h 2
  simp [RoundCone.toSheared, NonzeroImpactWitness.witnessCone, NonzeroImpactWitness.bε,
    NonzeroImpactWitness.e3] at this

/-! ## 5. A cone of genuinely sheared generators -/

/-- **The sheared generator** `GeneralCoframeReduction.wRay` (`β(s) = (min(s, 1) - 1)/2`, a
nonzero shear on `[0, 1)`, round tail `E = (s + 1) Id`) on the comparison ray of mass `a = 1` and
impact zero. -/
def shearRay : NonzeroImpactRay where
  X := GeneralCoframeReduction.wRay
  a := 1
  d := 0
  R := rayY 1 (0 ^ 2)
  hr := isRay_rayY one_pos le_rfl (dc_pos one_pos)
  hR0 := rayY_zero' one_pos le_rfl (dc_pos one_pos)
  hα₂c := continuousOn_const
  hβ₂c := continuousOn_const
  H := 0

lemma shearRay_Xi : shearRay.Xi = 0 := by
  have hd : shearRay.d = 0 := rfl
  have h : (fun S => ∫ s in (0:ℝ)..S, shearRay.xi s) = fun _ => 0 := by
    funext S
    simp [NonzeroImpactRay.xi, hd]
  show limUnder atTop (fun S => ∫ s in (0:ℝ)..S, shearRay.xi s) = 0
  rw [h]
  exact tendsto_const_nhds.limUnder_eq

lemma shearRay_lin : shearRay.lin = 0 := by
  have hH : shearRay.H = 0 := rfl
  simp [NonzeroImpactRay.lin, NonzeroImpactRay.rowOf, hH, wedge]

lemma shearRay_β : shearRay.X.β 0 ≠ 0 := by
  show GeneralCoframeReduction.wRay.β 0 ≠ 0
  rw [GeneralCoframeReduction.wRay_β]
  norm_num

lemma Hframe_zero (θ φ : ℝ) : Hframe (fun _ : V3 => (0 : V3)) θ φ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Hframe]

lemma Hadapt_zero (θ φ : ℝ) : AdaptedFrame.Hadapt (fun _ : V3 => (0 : V3)) θ φ = 0 := by
  simp [AdaptedFrame.Hadapt, Hframe_zero]

lemma divZS_zero (s : ℝ) (ω : ℝ × ℝ) : divZS (fun _ _ => (0 : V3)) s ω = 0 := by
  simp [divZS, divD]

lemma skyFieldFamily_zero : SkyFieldFamily (fun _ _ => (0 : V3)) where
  hd _ _ _ _ := differentiableAt_const _
  hθ _ _ := by simpa using continuous_const
  hφ _ _ := by simpa using continuous_const
  htan _ _ _ _ := by simp
  hcont := by simp only [divZS_zero]; fun_prop

/-- **The cone of sheared generators**: every generator is the sheared coframe `wRay` (`u = 1`),
tested at impact zero (`b = 0`), with zero current. -/
def shearCone : ShearedSkyCone where
  a := 1
  ha := one_pos
  b := fun _ => 0
  hb := contDiff_const
  htan := fun _ _ => by simp
  hsub := fun _ _ => by simp [sqS, dc_pos one_pos]
  ζ := shearRay.ζr
  ray := fun _ => shearRay
  hra := fun _ => rfl
  hrd := fun _ => by simp [shearRay, sqS]
  hH := fun ω => (Hadapt_zero ω.1 ω.2).symm
  hu := continuousOn_const
  hri := continuousOn_const
  p0 := fun _ => 0
  hp0 := fun _ => le_rfl
  hp0c := continuousOn_const
  w := fun _ _ => 0
  wst := fun _ _ => 0
  re := fun _ _ => 0
  JmV := fun _ _ => 0
  jV := fun _ _ => 0
  hre := fun _ _ => le_rfl
  hcone := fun _ _ => by norm_num
  XLE := fun _ _ => 0
  linD := fun _ _ => 0
  Z := fun _ _ => 0
  hZ := skyFieldFamily_zero
  hZb := ⟨fun _ => 0, integrableOn_zero, fun s _ ω _ => by simp [divZS_zero]⟩
  hflat := by simp only [dotProduct_zero, add_zero]; fun_prop
  hflatb := ⟨fun _ => 0, integrableOn_zero, fun _ _ _ _ => by simp⟩
  iX := fun _ _ => integrableOn_zero
  iC := fun _ _ => by simp only [sub_self, dotProduct_zero, add_zero]; exact integrableOn_zero
  iR := fun _ _ => by simp only [dotProduct_zero, add_zero]; exact integrableOn_zero
  leibniz := fun _ _ s _ => by simp [divZS_zero]
  lin_eq := fun _ _ => by rw [shearRay_lin]; simp
  exchange := fun _ _ => by simp
  rho := fun _ _ => by rw [shearRay_Xi]; simp
  fit_mean := by
    have h : ∀ ω : ℝ × ℝ, intercept 1 (Real.sqrt (sqS (fun _ : V3 => (0 : V3)) ω.1 ω.2)) =
        shearRay.X.u := fun ω => by
      simp only [sqS, dotProduct_zero, Real.sqrt_zero, intercept_zero]; rfl
    simp only [h]
  fit_plus := fun _ => rfl

/-- **A solved cone of genuinely sheared generators**: every generator has nonzero shear
(`β(0) ≠ 0`), all fields of `SolvedNonzeroImpactCone` are derived, and `2𝓔_* ≥ a∘`. -/
theorem exists_sheared_cone_shear : ∃ C : ShearedSkyCone,
    (∀ ω, (C.ray ω).X.β 0 ≠ 0) ∧ C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 :=
  ⟨shearCone, fun _ => shearRay_β, shearCone.energy_ge⟩

/-- **The two witnesses together**: the sheared-cone structure is satisfied both by a cone of
genuinely sheared generators and by a cone at a nonzero impact field, with `2𝓔_* ≥ a∘` for each. -/
theorem exists_sheared_cones : (∃ C : ShearedSkyCone, (∀ ω, (C.ray ω).X.β 0 ≠ 0) ∧
      C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2) ∧
    ∃ C : ShearedSkyCone, (∃ x : V3, x ⬝ᵥ x = 1 ∧ C.b x ≠ 0) ∧
      C.toSolved.toFitted.aC ≤ C.toSolved.toFitted.Estar2 := by
  refine ⟨exists_sheared_cone_shear, ?_⟩
  obtain ⟨C, hb, -, he⟩ := exists_sheared_cone_b_ne_zero
  exact ⟨C, hb, he⟩

end

end NullPenrose.ShearedSkyTransport
