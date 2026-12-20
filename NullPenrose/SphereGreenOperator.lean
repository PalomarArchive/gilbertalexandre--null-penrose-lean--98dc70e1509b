module

public import NullPenrose.Theorem12Fit
public import NullPenrose.SphereMaximum

/-!
# The concrete compact tangent Green operator `G = ∂₊⁻¹` of the sky

`Theorem12Fit.thm_fit` takes the solution operator `G` of `∂₊` (the gradient part of the inverse
of `(div_S, curl_S)` on the sky) as an abstract compact operator `C⁰(𝕊²) → C⁰(𝕊², ℝ³)`. This
module constructs it from the explicit spherical Green kernel and proves everything that
`thm_fit` and the reading of its fixed point need, without postulating compactness.

* **Rotation invariance of the sky measure** (`RotFamily.measurePreserving`,
  `exists_skyRot`). The normalized round measure `skyMeasure = σ/(4π)` (the image of
  `SphereCalculus.skyProb`) is invariant under the rotation groups about the `y`- and `z`-axes:
  for `C¹` ambient functions by Stokes on `𝕊²` (`div_S(h A x) = Dh(A x)` for a skew `A`,
  `SphereCalculus.integral_divS_skyProb`) and differentiation under the integral, for continuous
  functions by Stone–Weierstrass, and as measures by uniqueness of finite Borel measures. Every
  sky point is `R_z(φ)R_y(θ) e₃`.
* **The kernel** `K(x, y) = ((x·y) x - y)/(1 - x·y)` (`gK`), the negative tangential gradient in
  `x` of the Green function `-log(1 - x·y)` of `-Δ_{𝕊²}` with respect to `σ/(4π)`: exactly
  tangent (`gK_tangent`), with `‖K‖ = √(1 - t²)/(1 - t)`, `t = x·y` (`norm_gK`), weakly singular,
  and rotation equivariant (`gK_equiv`). Equivariance moves every estimate to the north pole,
  where it is an explicit spherical-coordinate integral: `∫ ‖K(x, ·)‖ ≤ 4` and, for the cut-off
  kernel `K_δ = ((x·y) x - y)/max(1 - x·y, δ)`, `∫ ‖K - K_{δ(η)}‖ ≤ η` (`integral_norm_diff_le`).
* **The Green operator** `greenOp f (x) = ∫ f(y) K(x, y) dσ(y)/(4π)`, a continuous linear map
  `C⁰(𝕊²) → C⁰(𝕊², ℝ³)` with `‖G‖ ≤ 4`, **exactly tangent** at every point
  (`greenOp_tangent`) and **compact** (`greenOp_isCompact`): the cut-off operators are compact by
  Arzelà–Ascoli (`isCompactOperator_of_contKer`) and converge to `G` in operator norm.
* **Exact inverse of `div_S` on `ℓ = 1`** (`greenOp_linF`): `G(w·y)(x) = -½ (w - (w·x) x)` at every
  `x`, computed by spherical integration at the north pole and transported by equivariance; its
  ambient extension `B_w` is `C^∞`, tangent, with `div_S B_w = w·n` and `curl_S B_w = 0`
  (`divS_greenAmb`, `curlS_greenAmb`).
* **The tangent Hodge operator** `hodgeOp (f, g) = G f + x × G g`: compact, tangent, and on `ℓ = 1`
  the trace of `B_v - ½ x × w` with `div_S = v·n`, `curl_S = w·n` (`divS_curlS_hodgeAmb`).
* **Tangent fixed-point witnesses of `thm:fit`** (replacing the non-tangent rank-one witness).
  `smallApriori` discharges `Theorem12Fit.FitApriori` for every `G` with `‖G‖ ≤ ε_*` (the `t = 0`
  source is quadratic in the impact, `Sc_zero_le`, which forces uniqueness of the seed). For the
  datum `u = 1 + x₃/2`: `tangentWitness_thm_fit` uses the compact tangent zonal projection
  `G₁ f = -(3/2)⟨x₃ f⟩(e₃ - x₃ x)` (`zonalG`, the exact inverse of `div_S` on `span{x₃}`,
  `zonalG_x3`) and produces a fixed point with `b ≠ 0`, tangent, the trace of a `C^∞` tangent
  curl-free field; `greenWitness_thm_fit` instantiates `thm_fit` with the full concrete operator
  `(ε_*/4) G` and produces a tangent fixed point with `b ≠ 0`.

The full-strength `G` (not scaled) still needs the a priori bounds of Lemma 10 for its fixed points
(`FitApriori`), which `smallApriori` provides only for small `‖G‖`.
-/

@[expose] public section

namespace NullPenrose.SphereGreenOperator

noncomputable section

open Real MeasureTheory Set Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.Fit

/-! ## 1. Rotation invariance of the sky measure -/

/-- A one-parameter group of rotations `R α` of `ℝ³` with skew generator `A`:
`∂_α R α v = R α (A v)`, `⟨R α v, R α w⟩ = ⟨v, w⟩`, `⟨A v, w⟩ = -⟨v, A w⟩`. -/
structure RotFamily where
  R : ℝ → V3 →L[ℝ] V3
  A : V3 →L[ℝ] V3
  hR : ∀ α v, HasDerivAt (fun α => R α v) (R α (A v)) α
  hcont : Continuous fun p : ℝ × V3 => R p.1 p.2
  hdot : ∀ α v w, R α v ⬝ᵥ R α w = v ⬝ᵥ w
  hskew : ∀ v w, A v ⬝ᵥ w = -(v ⬝ᵥ A w)
  hR0 : ∀ v, R 0 v = v
  hinv : ∀ α v, R α (R (-α) v) = v

lemma skew_self {A : V3 →L[ℝ] V3} (hskew : ∀ v w, A v ⬝ᵥ w = -(v ⬝ᵥ A w)) (v : V3) :
    A v ⬝ᵥ v = 0 := by
  have := hskew v v
  rw [dotProduct_comm v] at this
  linarith

/-- `div_S (g A x) = Dg(n)(A n)` for a skew `A`: the divergence of the infinitesimal rotation
`A x` vanishes and `A n` is tangent. -/
lemma divS_smul_skew {g : V3 → ℝ} (hg : ContDiff ℝ 1 g) {A : V3 →L[ℝ] V3}
    (hskew : ∀ v w, A v ⬝ᵥ w = -(v ⬝ᵥ A w)) (θ φ : ℝ) :
    divS (fun x => g x • A x) θ φ = fderiv ℝ g (nVec θ φ) (A (nVec θ φ)) := by
  set n := nVec θ φ
  have hgd : HasFDerivAt g (fderiv ℝ g n) n :=
    ((hg.differentiable one_ne_zero) n).hasFDerivAt
  have hb : HasFDerivAt (fun x => g x • A x) (g n • A + (fderiv ℝ g n).smulRight (A n)) n :=
    hgd.smul A.hasFDerivAt
  unfold divS
  rw [hb.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have F := frameS θ φ
  have hdec := F.decomp (A n)
  have hAn : A n ⬝ᵥ n = 0 := skew_self hskew n
  rw [hAn, zero_smul, add_zero] at hdec
  have hlin : fderiv ℝ g n (A n) = (A n ⬝ᵥ eθ θ φ) * fderiv ℝ g n (eθ θ φ) +
      (A n ⬝ᵥ eφ θ φ) * fderiv ℝ g n (eφ θ φ) := by
    conv_lhs => rw [hdec]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hlin, skew_self hskew, skew_self hskew]
  ring

namespace RotFamily

variable (Rf : RotFamily)

lemma mem_S2 (α : ℝ) {x : V3} (hx : x ∈ SphereCalculus.S2) : Rf.R α x ∈ SphereCalculus.S2 := by
  show Rf.R α x ⬝ᵥ Rf.R α x = 1
  rw [Rf.hdot]; exact hx

lemma nVec_mem_S2 (θ φ : ℝ) : nVec θ φ ∈ SphereCalculus.S2 := nVec_dot_self θ φ

/-- **Infinitesimal invariance (Stokes).** -/
lemma integral_fderiv_rot {h : V3 → ℝ} (hh : ContDiff ℝ 1 h) (α : ℝ) :
    ∫ ω : ℝ × ℝ, fderiv ℝ h (Rf.R α (nVec ω.1 ω.2)) (Rf.R α (Rf.A (nVec ω.1 ω.2))) ∂skyProb =
      0 := by
  set g : V3 → ℝ := fun x => h (Rf.R α x)
  have hg : ContDiff ℝ 1 g := hh.comp (Rf.R α).contDiff
  have hb : ContDiff ℝ 1 fun x => g x • Rf.A x := hg.smul Rf.A.contDiff
  have htan : ∀ x : V3, x ⬝ᵥ x = 1 → (g x • Rf.A x) ⬝ᵥ x = 0 := fun x _ => by
    rw [smul_dotProduct, skew_self Rf.hskew, smul_zero]
  have key := integral_divS_skyProb hb htan
  rw [← key]
  congr 1
  funext ω
  rw [divS_smul_skew hg Rf.hskew]
  have hc : HasFDerivAt g ((fderiv ℝ h (Rf.R α (nVec ω.1 ω.2))).comp (Rf.R α))
      (nVec ω.1 ω.2) :=
    ((hh.differentiable one_ne_zero) _).hasFDerivAt.comp _ (Rf.R α).hasFDerivAt
  rw [hc.fderiv]
  rfl

lemma ae_skyDomain : ∀ᵐ ω ∂skyProb, ω ∈ skyDomain := by
  have h1 : ∀ᵐ ω ∂(volume.restrict skyDomain), ω ∈ skyDomain :=
    ae_restrict_mem measurableSet_skyDomain
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

/-- **Rotation invariance of the sky mean of `C¹` ambient functions.** -/
theorem integral_comp_rot {h : V3 → ℝ} (hh : ContDiff ℝ 1 h) (α : ℝ) :
    ∫ ω : ℝ × ℝ, h (Rf.R α (nVec ω.1 ω.2)) ∂skyProb = ∫ ω : ℝ × ℝ, h (nVec ω.1 ω.2) ∂skyProb := by
  set F : ℝ → ℝ := fun α => ∫ ω : ℝ × ℝ, h (Rf.R α (nVec ω.1 ω.2)) ∂skyProb
  have hhc : Continuous h := hh.continuous
  have hfd : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hRc := Rf.hcont
  have hjoint : Continuous fun p : ℝ × (ℝ × ℝ) =>
      fderiv ℝ h (Rf.R p.1 (nVec p.2.1 p.2.2)) (Rf.R p.1 (Rf.A (nVec p.2.1 p.2.2))) := by
    have h1 : Continuous fun p : ℝ × (ℝ × ℝ) => Rf.R p.1 (nVec p.2.1 p.2.2) :=
      hRc.comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))
    have h2 : Continuous fun p : ℝ × (ℝ × ℝ) => Rf.R p.1 (Rf.A (nVec p.2.1 p.2.2)) :=
      hRc.comp (continuous_fst.prodMk
        (Rf.A.continuous.comp (continuous_nVec.comp continuous_snd)))
    exact (hfd.comp h1).clm_apply h2
  have hderiv : ∀ α₀ : ℝ, HasDerivAt F 0 α₀ := by
    intro α₀
    obtain ⟨C, hC⟩ := (isCompact_closedBall α₀ 1 |>.prod isCompact_skyDomain).exists_bound_of_continuousOn
      hjoint.continuousOn
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := skyProb)
      (F := fun α ω => h (Rf.R α (nVec ω.1 ω.2)))
      (F' := fun α ω => fderiv ℝ h (Rf.R α (nVec ω.1 ω.2)) (Rf.R α (Rf.A (nVec ω.1 ω.2))))
      (bound := fun _ => C) (x₀ := α₀) (s := Metric.closedBall α₀ 1)
      (Metric.closedBall_mem_nhds α₀ one_pos)
      (Eventually.of_forall fun α => (hhc.comp (hRc.comp
        (continuous_const.prodMk continuous_nVec))).aestronglyMeasurable)
      (integrable_skyProb (hhc.comp (hRc.comp
        (continuous_const.prodMk continuous_nVec))).continuousOn)
      (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (ae_skyDomain.mono fun ω hω α hα => hC (α, ω) ⟨hα, hω⟩) (integrable_const C)
      (Eventually.of_forall fun ω α _ =>
        ((hh.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt α
          (Rf.hR α (nVec ω.1 ω.2)))
    have h2 := hmain.2
    rw [Rf.integral_fderiv_rot hh α₀] at h2
    exact h2
  have hF : ∀ α, F α = F 0 := fun α =>
    is_const_of_deriv_eq_zero (fun α => (hderiv α).differentiableAt)
      (fun α => (hderiv α).deriv) α 0
  have h0 : F 0 = ∫ ω : ℝ × ℝ, h (nVec ω.1 ω.2) ∂skyProb := by
    simp only [F, Rf.hR0]
  exact (hF α).trans h0

end RotFamily

/-! ### The rotations about the `y`- and `z`-axes -/

/-- A continuous linear endomorphism of `ℝ³` from an additive, homogeneous map. -/
def mkCLM (f : V3 → V3) (hadd : ∀ v w, f (v + w) = f v + f w)
    (hsmul : ∀ (c : ℝ) v, f (c • v) = c • f v) : V3 →L[ℝ] V3 :=
  LinearMap.toContinuousLinearMap ⟨⟨f, hadd⟩, hsmul⟩

/-- Rotation by `α` about the `y`-axis. -/
def rotYf (α : ℝ) (v : V3) : V3 := ![cos α * v 0 + sin α * v 2, v 1, -(sin α * v 0) + cos α * v 2]

/-- Rotation by `α` about the `z`-axis. -/
def rotZf (α : ℝ) (v : V3) : V3 := ![cos α * v 0 - sin α * v 1, sin α * v 0 + cos α * v 1, v 2]

/-- The generator of `rotYf`. -/
def genYf (v : V3) : V3 := ![v 2, 0, -v 0]

/-- The generator of `rotZf`. -/
def genZf (v : V3) : V3 := ![-v 1, v 0, 0]

lemma continuous_rotYf : Continuous fun p : ℝ × V3 => rotYf p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [rotYf] <;> fun_prop

lemma continuous_rotZf : Continuous fun p : ℝ × V3 => rotZf p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [rotZf] <;> fun_prop

/-- `rotYf α` as a continuous linear map. -/
def rotY (α : ℝ) : V3 →L[ℝ] V3 :=
  mkCLM (rotYf α) (fun v w => by ext i; fin_cases i <;> simp [rotYf] <;> ring)
    (fun c v => by ext i; fin_cases i <;> simp [rotYf] <;> ring)

/-- `rotZf α` as a continuous linear map. -/
def rotZ (α : ℝ) : V3 →L[ℝ] V3 :=
  mkCLM (rotZf α) (fun v w => by ext i; fin_cases i <;> simp [rotZf] <;> ring)
    (fun c v => by ext i; fin_cases i <;> simp [rotZf] <;> ring)

/-- The generator of `rotY`. -/
def genY : V3 →L[ℝ] V3 :=
  mkCLM genYf (fun v w => by ext i; fin_cases i <;> simp [genYf, add_comm])
    (fun c v => by ext i; fin_cases i <;> simp [genYf])

/-- The generator of `rotZ`. -/
def genZ : V3 →L[ℝ] V3 :=
  mkCLM genZf (fun v w => by ext i; fin_cases i <;> simp [genZf, add_comm])
    (fun c v => by ext i; fin_cases i <;> simp [genZf])

lemma rotY_apply (α : ℝ) (v : V3) : rotY α v = rotYf α v := rfl
lemma rotZ_apply (α : ℝ) (v : V3) : rotZ α v = rotZf α v := rfl
lemma genY_apply (v : V3) : genY v = genYf v := rfl
lemma genZ_apply (v : V3) : genZ v = genZf v := rfl

lemma rotY_hasDerivAt (α : ℝ) (v : V3) :
    HasDerivAt (fun α => rotY α v) (rotY α (genY v)) α := by
  refine hasDerivAt_pi.2 fun i => ?_
  simp only [rotY_apply, genY_apply]
  fin_cases i
  · show HasDerivAt (fun α => cos α * v 0 + sin α * v 2) (cos α * v 2 + sin α * -v 0) α
    exact (((hasDerivAt_cos α).mul_const (v 0)).add ((hasDerivAt_sin α).mul_const (v 2))).congr_deriv
      (by ring)
  · show HasDerivAt (fun _ => v 1) 0 α
    exact hasDerivAt_const α (v 1)
  · show HasDerivAt (fun α => -(sin α * v 0) + cos α * v 2) (-(sin α * v 2) + cos α * -v 0) α
    exact (((hasDerivAt_sin α).mul_const (v 0)).neg.add
      ((hasDerivAt_cos α).mul_const (v 2))).congr_deriv (by ring)

lemma rotZ_hasDerivAt (α : ℝ) (v : V3) :
    HasDerivAt (fun α => rotZ α v) (rotZ α (genZ v)) α := by
  refine hasDerivAt_pi.2 fun i => ?_
  simp only [rotZ_apply, genZ_apply]
  fin_cases i
  · show HasDerivAt (fun α => cos α * v 0 - sin α * v 1) (cos α * -v 1 - sin α * v 0) α
    exact (((hasDerivAt_cos α).mul_const (v 0)).sub ((hasDerivAt_sin α).mul_const (v 1))).congr_deriv
      (by ring)
  · show HasDerivAt (fun α => sin α * v 0 + cos α * v 1) (sin α * -v 1 + cos α * v 0) α
    exact (((hasDerivAt_sin α).mul_const (v 0)).add
      ((hasDerivAt_cos α).mul_const (v 1))).congr_deriv (by ring)
  · show HasDerivAt (fun _ => v 2) 0 α
    exact hasDerivAt_const α (v 2)

lemma rotY_dot (α : ℝ) (v w : V3) : rotY α v ⬝ᵥ rotY α w = v ⬝ᵥ w := by
  have e1 : rotY α v ⬝ᵥ rotY α w = (cos α * v 0 + sin α * v 2) * (cos α * w 0 + sin α * w 2) +
      v 1 * w 1 + (-(sin α * v 0) + cos α * v 2) * (-(sin α * w 0) + cos α * w 2) := by
    rw [dot3]; rfl
  rw [e1, dot3]
  linear_combination (v 0 * w 0 + v 2 * w 2) * sin_sq_add_cos_sq α

lemma rotZ_dot (α : ℝ) (v w : V3) : rotZ α v ⬝ᵥ rotZ α w = v ⬝ᵥ w := by
  have e1 : rotZ α v ⬝ᵥ rotZ α w = (cos α * v 0 - sin α * v 1) * (cos α * w 0 - sin α * w 1) +
      (sin α * v 0 + cos α * v 1) * (sin α * w 0 + cos α * w 1) + v 2 * w 2 := by
    rw [dot3]; rfl
  rw [e1, dot3]
  linear_combination (v 0 * w 0 + v 1 * w 1) * sin_sq_add_cos_sq α

lemma genY_skew (v w : V3) : genY v ⬝ᵥ w = -(v ⬝ᵥ genY w) := by
  have e1 : genY v ⬝ᵥ w = v 2 * w 0 + 0 * w 1 + -v 0 * w 2 := by rw [dot3]; rfl
  have e2 : v ⬝ᵥ genY w = v 0 * w 2 + v 1 * 0 + v 2 * -w 0 := by rw [dot3]; rfl
  rw [e1, e2]; ring

lemma genZ_skew (v w : V3) : genZ v ⬝ᵥ w = -(v ⬝ᵥ genZ w) := by
  have e1 : genZ v ⬝ᵥ w = -v 1 * w 0 + v 0 * w 1 + 0 * w 2 := by rw [dot3]; rfl
  have e2 : v ⬝ᵥ genZ w = v 0 * -w 1 + v 1 * w 0 + v 2 * 0 := by rw [dot3]; rfl
  rw [e1, e2]; ring

lemma rotY_zero (v : V3) : rotY 0 v = v := by
  ext i; fin_cases i <;> simp [rotY_apply, rotYf]

lemma rotZ_zero (v : V3) : rotZ 0 v = v := by
  ext i; fin_cases i <;> simp [rotZ_apply, rotZf]

lemma rotY_inv (α : ℝ) (v : V3) : rotY α (rotY (-α) v) = v := by
  ext i; fin_cases i
  · show cos α * (cos (-α) * v 0 + sin (-α) * v 2) +
      sin α * (-(sin (-α) * v 0) + cos (-α) * v 2) = v 0
    rw [cos_neg, sin_neg]; linear_combination v 0 * sin_sq_add_cos_sq α
  · rfl
  · show -(sin α * (cos (-α) * v 0 + sin (-α) * v 2)) +
      cos α * (-(sin (-α) * v 0) + cos (-α) * v 2) = v 2
    rw [cos_neg, sin_neg]; linear_combination v 2 * sin_sq_add_cos_sq α

lemma rotZ_inv (α : ℝ) (v : V3) : rotZ α (rotZ (-α) v) = v := by
  ext i; fin_cases i
  · show cos α * (cos (-α) * v 0 - sin (-α) * v 1) -
      sin α * (sin (-α) * v 0 + cos (-α) * v 1) = v 0
    rw [cos_neg, sin_neg]; linear_combination v 0 * sin_sq_add_cos_sq α
  · show sin α * (cos (-α) * v 0 - sin (-α) * v 1) +
      cos α * (sin (-α) * v 0 + cos (-α) * v 1) = v 1
    rw [cos_neg, sin_neg]; linear_combination v 1 * sin_sq_add_cos_sq α
  · rfl

/-- The rotation group about the `y`-axis. -/
def rotYFam : RotFamily where
  R := rotY
  A := genY
  hR := rotY_hasDerivAt
  hcont := continuous_rotYf
  hdot := rotY_dot
  hskew := genY_skew
  hR0 := rotY_zero
  hinv := rotY_inv

/-- The rotation group about the `z`-axis. -/
def rotZFam : RotFamily where
  R := rotZ
  A := genZ
  hR := rotZ_hasDerivAt
  hcont := continuous_rotZf
  hdot := rotZ_dot
  hskew := genZ_skew
  hR0 := rotZ_zero
  hinv := rotZ_inv

/-! ### Rotations of the sky -/

lemma norm_toLp_eq_one {v : V3} (hv : v ⬝ᵥ v = 1) : ‖(WithLp.toLp 2 v : Fit.E3)‖ = 1 := by
  have h := Theorem12Fit.norm_sq_toLp v
  rw [hv] at h
  have h0 := norm_nonneg (WithLp.toLp 2 v : Fit.E3)
  nlinarith

lemma ofLp_dot_self (x : Sph) : WithLp.ofLp (x : Fit.E3) ⬝ᵥ WithLp.ofLp (x : Fit.E3) = 1 := by
  rw [Theorem12Fit.dot_ofLp, mem_sphere_zero_iff_norm.1 x.2, one_pow]

/-- The map of the sky induced by a dot-preserving linear map of `ℝ³`. -/
def sphMap (R : V3 →L[ℝ] V3) (hR : ∀ v w, R v ⬝ᵥ R w = v ⬝ᵥ w) (x : Sph) : Sph :=
  ⟨WithLp.toLp 2 (R (WithLp.ofLp (x : Fit.E3))), mem_sphere_zero_iff_norm.2
    (norm_toLp_eq_one (by rw [hR]; exact ofLp_dot_self x))⟩

lemma sphMap_coe (R : V3 →L[ℝ] V3) (hR : ∀ v w, R v ⬝ᵥ R w = v ⬝ᵥ w) (x : Sph) :
    WithLp.ofLp ((sphMap R hR x : Sph) : Fit.E3) = R (WithLp.ofLp (x : Fit.E3)) := rfl

lemma continuous_sphMap (R : V3 →L[ℝ] V3) (hR : ∀ v w, R v ⬝ᵥ R w = v ⬝ᵥ w) :
    Continuous (sphMap R hR) :=
  ((PiLp.continuous_toLp 2 _).comp (R.continuous.comp
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))).subtype_mk _

/-- **The normalized round measure on the sky** `σ/(4π)`, the image of `skyProb`. -/
def skyMeasure : Measure Sph := skyProb.map skyPt

instance : IsProbabilityMeasure skyMeasure := by
  unfold skyMeasure; infer_instance

lemma integral_skyMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Sph → E}
    (hf : AEStronglyMeasurable f skyMeasure) :
    ∫ y, f y ∂skyMeasure = ∫ ω, f (skyPt ω) ∂skyProb :=
  integral_map continuous_skyPt.measurable.aemeasurable hf

/-- The subalgebra of sky functions that are traces of `C¹` ambient functions. -/
def c1Alg : Subalgebra ℝ C(Sph, ℝ) where
  carrier := {g | ∃ h : V3 → ℝ, ContDiff ℝ 1 h ∧ ∀ x : Sph, g x = h (WithLp.ofLp (x : Fit.E3))}
  mul_mem' := by
    rintro _ _ ⟨h1, hh1, e1⟩ ⟨h2, hh2, e2⟩
    exact ⟨fun v => h1 v * h2 v, hh1.mul hh2, fun x => by simp [e1, e2]⟩
  add_mem' := by
    rintro _ _ ⟨h1, hh1, e1⟩ ⟨h2, hh2, e2⟩
    exact ⟨fun v => h1 v + h2 v, hh1.add hh2, fun x => by simp [e1, e2]⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun x => rfl⟩

lemma c1Alg_separates : c1Alg.SeparatesPoints := by
  intro x y hxy
  have hne : WithLp.ofLp (x : Fit.E3) ≠ WithLp.ofLp (y : Fit.E3) := by
    intro h
    exact hxy (Subtype.ext (by
      have := congrArg (WithLp.toLp 2) h
      simpa using this))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  let c : C(Sph, ℝ) := ⟨fun z => WithLp.ofLp (z : Fit.E3) i,
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val⟩
  refine ⟨c, ⟨c, ⟨fun v => v i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff, fun z => rfl⟩, rfl⟩, hi⟩

lemma abs_integral_sky_le (g : C(Sph, ℝ)) (T : Sph → Sph) :
    |∫ ω, g (T (skyPt ω)) ∂skyProb| ≤ ‖g‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := skyProb) (f := fun ω => g (T (skyPt ω)))
    (C := ‖g‖) (Eventually.of_forall fun _ => g.norm_coe_le_norm _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

namespace RotFamily

variable (Rf : RotFamily)

/-- **Rotation invariance of the sky mean of continuous functions** (density of `C¹` traces,
Stone–Weierstrass). -/
theorem integral_sphMap (α : ℝ) (g : C(Sph, ℝ)) :
    ∫ ω, g (sphMap (Rf.R α) (Rf.hdot α) (skyPt ω)) ∂skyProb = ∫ ω, g (skyPt ω) ∂skyProb := by
  set T := sphMap (Rf.R α) (Rf.hdot α)
  have hT : Continuous T := continuous_sphMap _ _
  have hint : ∀ f : C(Sph, ℝ), Integrable (fun ω => f (T (skyPt ω))) skyProb := fun f =>
    integrable_skyProb (f.continuous.comp (hT.comp continuous_skyPt)).continuousOn
  have hint' : ∀ f : C(Sph, ℝ), Integrable (fun ω => f (skyPt ω)) skyProb := fun f =>
    integrable_skyProb (f.continuous.comp continuous_skyPt).continuousOn
  set Φ : C(Sph, ℝ) → ℝ := fun f =>
    (∫ ω, f (T (skyPt ω)) ∂skyProb) - ∫ ω, f (skyPt ω) ∂skyProb
  have hA : ∀ f ∈ c1Alg, Φ f = 0 := by
    rintro f ⟨h, hh, e⟩
    simp only [Φ, e]
    rw [sub_eq_zero]
    exact Rf.integral_comp_rot hh α
  have hsub : ∀ f f' : C(Sph, ℝ), Φ f - Φ f' = Φ (f - f') := fun f f' => by
    simp only [Φ, ContinuousMap.sub_apply]
    rw [integral_sub (hint f) (hint f'), integral_sub (hint' f) (hint' f')]
    ring
  have hbound : ∀ f : C(Sph, ℝ), |Φ f| ≤ 2 * ‖f‖ := fun f => by
    have h1 := abs_integral_sky_le f T
    have h2 := abs_integral_sky_le f id
    simp only [id] at h2
    calc |Φ f| ≤ |∫ ω, f (T (skyPt ω)) ∂skyProb| + |∫ ω, f (skyPt ω) ∂skyProb| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by linarith
  have key : Φ g = 0 := by
    by_contra hne
    have hδ : 0 < |Φ g| := abs_pos.2 hne
    obtain ⟨f, hfg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      c1Alg c1Alg_separates g g.continuous (|Φ g| / 4) (by positivity)
    have hn : ‖(f : C(Sph, ℝ)) - g‖ ≤ |Φ g| / 4 :=
      (ContinuousMap.norm_le _ (by positivity)).2 fun x => (hfg x).le
    have h1 := hbound ((f : C(Sph, ℝ)) - g)
    rw [← hsub, hA f f.2] at h1
    simp only [zero_sub, abs_neg] at h1
    linarith
  simp only [Φ, T] at key
  linarith

/-- **The sky measure is invariant under every rotation of the family.** -/
theorem measurePreserving (α : ℝ) :
    MeasurePreserving (sphMap (Rf.R α) (Rf.hdot α)) skyMeasure skyMeasure := by
  have hT := continuous_sphMap (Rf.R α) (Rf.hdot α)
  refine ⟨hT.measurable, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_skyMeasure (f := fun y => f (sphMap (Rf.R α) (Rf.hdot α) y))
      (f.continuous.comp hT).aestronglyMeasurable,
    integral_skyMeasure (f := fun y => f y) f.continuous.aestronglyMeasurable]
  exact Rf.integral_sphMap α f.toContinuousMap

end RotFamily

/-- A rotation of `ℝ³` preserving the sky measure, with a right inverse. -/
structure SkyRot where
  R : V3 →L[ℝ] V3
  Rinv : V3 →L[ℝ] V3
  hdot : ∀ v w, R v ⬝ᵥ R w = v ⬝ᵥ w
  hinv : ∀ v, R (Rinv v) = v
  hmp : MeasurePreserving (sphMap R hdot) skyMeasure skyMeasure

namespace SkyRot

/-- The rotation `R α` of a family. -/
def ofFam (Rf : RotFamily) (α : ℝ) : SkyRot where
  R := Rf.R α
  Rinv := Rf.R (-α)
  hdot := Rf.hdot α
  hinv := Rf.hinv α
  hmp := Rf.measurePreserving α

/-- Composition of sky rotations. -/
def comp (T₁ T₂ : SkyRot) : SkyRot where
  R := T₁.R.comp T₂.R
  Rinv := T₂.Rinv.comp T₁.Rinv
  hdot := fun v w => by simp only [ContinuousLinearMap.comp_apply]; rw [T₁.hdot, T₂.hdot]
  hinv := fun v => by simp only [ContinuousLinearMap.comp_apply]; rw [T₂.hinv, T₁.hinv]
  hmp := by
    have e : sphMap (T₁.R.comp T₂.R)
        (fun v w => by simp only [ContinuousLinearMap.comp_apply]; rw [T₁.hdot, T₂.hdot]) =
        sphMap T₁.R T₁.hdot ∘ sphMap T₂.R T₂.hdot := by
      funext x; rfl
    rw [e]
    exact T₁.hmp.comp T₂.hmp

variable (T : SkyRot)

/-- The sky map of `T`. -/
abbrev map : Sph → Sph := sphMap T.R T.hdot

lemma continuous_map : Continuous T.map := continuous_sphMap _ _

lemma measurableEmbedding_map : MeasurableEmbedding T.map := by
  have hinj : Function.Injective T.map := fun x y h => by
    have h1 := congrArg (fun z : Sph => WithLp.ofLp (z : Fit.E3)) h
    simp only [map, sphMap_coe] at h1
    have h2 : WithLp.ofLp (x : Fit.E3) = WithLp.ofLp (y : Fit.E3) := by
      have e : ∀ v : V3, v = v - 0 := fun v => (sub_zero v).symm
      have hd : (WithLp.ofLp (x : Fit.E3) - WithLp.ofLp (y : Fit.E3)) ⬝ᵥ
          (WithLp.ofLp (x : Fit.E3) - WithLp.ofLp (y : Fit.E3)) = 0 := by
        rw [← T.hdot, map_sub, h1, sub_self, dotProduct_zero]
      exact sub_eq_zero.1 (eq_zero_of_dot_self_le hd.le)
    exact Subtype.ext (by simpa using congrArg (WithLp.toLp 2) h2)
  exact (T.continuous_map.isClosedEmbedding hinj).measurableEmbedding

/-- Change of variables `y ↦ T y` in sky integrals. -/
lemma integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Sph → E) :
    ∫ y, f (T.map y) ∂skyMeasure = ∫ y, f y ∂skyMeasure :=
  T.hmp.integral_comp T.measurableEmbedding_map f

lemma integrable_comp_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Sph → E} :
    Integrable (f ∘ T.map) skyMeasure ↔ Integrable f skyMeasure :=
  T.hmp.integrable_comp_emb T.measurableEmbedding_map

end SkyRot

/-! ### Every sky point is a rotation of the north pole -/

/-- The north pole `e₃ = n(0, 0)`. -/
def north : Sph := skyPt (0, 0)

lemma north_coe : WithLp.ofLp (north : Fit.E3) = ![0, 0, 1] := by
  show nVec 0 0 = _
  ext i; fin_cases i <;> simp [nVec]

/-- **Spherical coordinates are onto the sphere.** -/
theorem exists_nVec_eq {v : V3} (hv : v ⬝ᵥ v = 1) : ∃ θ φ : ℝ, nVec θ φ = v := by
  rw [dot3] at hv
  set z : ℂ := ⟨v 0, v 1⟩
  have hz : ‖z‖ = Real.sqrt (1 - v 2 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1; linarith
  have h2 : v 2 ^ 2 ≤ 1 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  have hlo : -1 ≤ v 2 := by nlinarith
  have hhi : v 2 ≤ 1 := by nlinarith
  refine ⟨Real.arccos (v 2), Complex.arg z, ?_⟩
  have hs : sin (Real.arccos (v 2)) = ‖z‖ := by rw [Real.sin_arccos, hz]
  ext i; fin_cases i
  · show sin (Real.arccos (v 2)) * cos (Complex.arg z) = v 0
    rw [hs, Complex.norm_mul_cos_arg]
  · show sin (Real.arccos (v 2)) * sin (Complex.arg z) = v 1
    rw [hs, Complex.norm_mul_sin_arg]
  · show cos (Real.arccos (v 2)) = v 2
    exact Real.cos_arccos hlo hhi

lemma rotZ_rotY_north (θ φ : ℝ) : rotZ φ (rotY θ ![0, 0, 1]) = nVec θ φ := by
  ext i; fin_cases i <;> simp [rotZ_apply, rotY_apply, rotZf, rotYf, nVec] <;> ring

/-- **Every sky point is the image of the north pole under a sky rotation.** -/
theorem exists_skyRot (x : Sph) : ∃ T : SkyRot, T.map north = x := by
  obtain ⟨θ, φ, h⟩ := exists_nVec_eq (ofLp_dot_self x)
  refine ⟨(SkyRot.ofFam rotZFam φ).comp (SkyRot.ofFam rotYFam θ), Subtype.ext ?_⟩
  show WithLp.toLp 2 (rotZ φ (rotY θ (WithLp.ofLp (north : Fit.E3)))) = (x : Fit.E3)
  rw [north_coe, rotZ_rotY_north, h]

/-! ## 2. The Green kernel and its equivariance -/

/-- The Euclidean inner product of `ℝ³`, in coordinates. -/
def dotE (x y : Fit.E3) : ℝ := WithLp.ofLp x ⬝ᵥ WithLp.ofLp y

lemma dotE_self (x : Fit.E3) : dotE x x = ‖x‖ ^ 2 := Theorem12Fit.dot_ofLp x

lemma dotE_comm (x y : Fit.E3) : dotE x y = dotE y x := dotProduct_comm _ _

lemma dotE_sph (x : Sph) : dotE (x : Fit.E3) (x : Fit.E3) = 1 := ofLp_dot_self x

lemma norm_eq_sqrt_dotE (x : Fit.E3) : ‖x‖ = Real.sqrt (dotE x x) := by
  rw [dotE_self, Real.sqrt_sq (norm_nonneg _)]

/-- **The Green kernel of `div_S` on the sky** (with respect to `σ/(4π)`):
`K(x, y) = ((x·y) x - y)/(1 - x·y)`, the negative tangential gradient in `x` of the Green function
`4π Φ(x, y) = -log(1 - x·y)` of `-Δ_{𝕊²}`. On the diagonal the formula gives `0`. -/
def gK (x y : Fit.E3) : Fit.E3 := (1 - dotE x y)⁻¹ • (dotE x y • x - y)

/-- **The cut-off kernel** `K_δ(x, y) = ((x·y) x - y)/max(1 - x·y, δ)`: equal to `K` where
`1 - x·y ≥ δ`, and jointly continuous for `δ > 0`. -/
def gKc (δ : ℝ) (x y : Fit.E3) : Fit.E3 := (max (1 - dotE x y) δ)⁻¹ • (dotE x y • x - y)

lemma dotE_numer (x y : Fit.E3) (hx : dotE x x = 1) : dotE (dotE x y • x - y) x = 0 := by
  unfold dotE at *
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [hx, dotProduct_comm (WithLp.ofLp y)]
  ring

lemma dotE_smul_left (c : ℝ) (x y : Fit.E3) : dotE (c • x) y = c * dotE x y := by
  unfold dotE; simp [smul_dotProduct]

/-- **Exact tangency of the kernel**: `⟨K(x, y), x⟩ = 0` for every unit `x` and every `y`. -/
theorem gK_tangent (x y : Fit.E3) (hx : dotE x x = 1) : dotE (gK x y) x = 0 := by
  unfold gK; rw [dotE_smul_left, dotE_numer x y hx, mul_zero]

theorem gKc_tangent (δ : ℝ) (x y : Fit.E3) (hx : dotE x x = 1) : dotE (gKc δ x y) x = 0 := by
  unfold gKc; rw [dotE_smul_left, dotE_numer x y hx, mul_zero]

/-- `‖(x·y) x - y‖² = 1 - (x·y)²` for unit vectors. -/
lemma norm_numer_sq (x y : Fit.E3) (hx : dotE x x = 1) (hy : dotE y y = 1) :
    ‖dotE x y • x - y‖ ^ 2 = 1 - dotE x y ^ 2 := by
  rw [← dotE_self]
  unfold dotE at *
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hx, hy, dotProduct_comm (WithLp.ofLp y)]
  ring

/-- **The norm of the kernel**: `‖K(x, y)‖ = √(1 - t²)/(1 - t)`, `t = x·y`, i.e.
`√((1 + t)/(1 - t))`, a weakly singular `O(|x - y|⁻¹)` kernel. -/
theorem norm_gK (x y : Fit.E3) (hx : dotE x x = 1) (hy : dotE y y = 1) :
    ‖gK x y‖ = Real.sqrt (1 - dotE x y ^ 2) / (1 - dotE x y) := by
  have ht : dotE x y ≤ 1 := by
    have h := norm_numer_sq x y hx hy
    nlinarith [sq_nonneg ‖dotE x y • x - y‖, norm_nonneg (dotE x y • x - y),
      sq_nonneg (dotE x y - 1), sq_nonneg (dotE x y + 1)]
  unfold gK
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by linarith),
    ← Real.sqrt_sq (norm_nonneg (dotE x y • x - y)), norm_numer_sq x y hx hy, div_eq_inv_mul]

/-- The extension of a linear map of `V3` to `E3`. -/
def liftE (R : V3 →L[ℝ] V3) : Fit.E3 →L[ℝ] Fit.E3 :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun x => WithLp.toLp 2 (R (WithLp.ofLp x)), fun x y => by simp⟩, fun c x => by simp⟩

lemma ofLp_liftE (R : V3 →L[ℝ] V3) (x : Fit.E3) :
    WithLp.ofLp (liftE R x) = R (WithLp.ofLp x) := rfl

lemma dotE_liftE {R : V3 →L[ℝ] V3} (hR : ∀ v w, R v ⬝ᵥ R w = v ⬝ᵥ w) (x y : Fit.E3) :
    dotE (liftE R x) (liftE R y) = dotE x y := hR _ _

lemma norm_liftE {R : V3 →L[ℝ] V3} (hR : ∀ v w, R v ⬝ᵥ R w = v ⬝ᵥ w) (x : Fit.E3) :
    ‖liftE R x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_dotE, norm_eq_sqrt_dotE, dotE_liftE hR]

lemma SkyRot.map_coe (T : SkyRot) (y : Sph) : ((T.map y : Sph) : Fit.E3) = liftE T.R y := rfl

/-- **Rotation equivariance** of a kernel: `κ(Rx, Ry) = R κ(x, y)` for every rotation. -/
def KEquiv (κ : Fit.E3 → Fit.E3 → Fit.E3) : Prop :=
  ∀ R : V3 →L[ℝ] V3, (∀ v w, R v ⬝ᵥ R w = v ⬝ᵥ w) → ∀ x y,
    κ (liftE R x) (liftE R y) = liftE R (κ x y)

theorem gK_equiv : KEquiv gK := fun R hR x y => by
  unfold gK; rw [dotE_liftE hR, map_smul, map_sub, map_smul]

theorem gKc_equiv (δ : ℝ) : KEquiv (gKc δ) := fun R hR x y => by
  unfold gKc; rw [dotE_liftE hR, map_smul, map_sub, map_smul]

lemma KEquiv.sub {κ₁ κ₂ : Fit.E3 → Fit.E3 → Fit.E3} (h₁ : KEquiv κ₁) (h₂ : KEquiv κ₂) :
    KEquiv fun x y => κ₁ x y - κ₂ x y := fun R hR x y => by
  show κ₁ (liftE R x) (liftE R y) - κ₂ (liftE R x) (liftE R y) = liftE R (κ₁ x y - κ₂ x y)
  rw [h₁ R hR, h₂ R hR, map_sub]

/-! ### Kernel integral operators on the sky -/

/-- The kernel integral `(𝒦 f)(x) = ∫ f(y) κ(x, y) dσ(y)/(4π)`. -/
def kerFun (κ : Fit.E3 → Fit.E3 → Fit.E3) (f : Sph → ℝ) (x : Sph) : Fit.E3 :=
  ∫ y, f y • κ x y ∂skyMeasure

section Equivariant

variable {κ : Fit.E3 → Fit.E3 → Fit.E3}

/-- Integrability propagates from the north pole to every point. -/
theorem integrable_of_equiv (hκ : KEquiv κ)
    (h0 : Integrable (fun y : Sph => κ north y) skyMeasure) (x : Sph) :
    Integrable (fun y : Sph => κ x y) skyMeasure := by
  obtain ⟨T, rfl⟩ := exists_skyRot x
  rw [← T.integrable_comp_iff]
  have e : ((fun y : Sph => κ (T.map north : Fit.E3) y) ∘ T.map) =
      fun y : Sph => liftE T.R (κ north y) := by
    funext y; exact hκ T.R T.hdot (north : Fit.E3) y
  rw [e]
  exact (liftE T.R).integrable_comp h0

/-- The `L¹` norm of an equivariant kernel is independent of the point. -/
theorem integral_norm_of_equiv (hκ : KEquiv κ) (x : Sph) :
    ∫ y, ‖κ x y‖ ∂skyMeasure = ∫ y, ‖κ north y‖ ∂skyMeasure := by
  obtain ⟨T, rfl⟩ := exists_skyRot x
  rw [← T.integral_comp (fun y : Sph => ‖κ (T.map north : Fit.E3) y‖)]
  congr 1; funext y
  show ‖κ (liftE T.R north) (liftE T.R y)‖ = _
  rw [hκ T.R T.hdot, norm_liftE T.hdot]

lemma integrable_smul_kernel (f : C(Sph, ℝ)) {x : Sph}
    (hint : Integrable (fun y : Sph => κ x y) skyMeasure) :
    Integrable (fun y : Sph => f y • κ x y) skyMeasure :=
  hint.bdd_smul ‖f‖ f.continuous.aestronglyMeasurable
    (ae_of_all _ fun y => f.norm_coe_le_norm y)

lemma norm_kerFun_le (f : C(Sph, ℝ)) {x : Sph}
    (hint : Integrable (fun y : Sph => κ x y) skyMeasure) :
    ‖kerFun κ f x‖ ≤ ‖f‖ * ∫ y, ‖κ x y‖ ∂skyMeasure := by
  unfold kerFun
  calc ‖∫ y, f y • κ x y ∂skyMeasure‖ ≤ ∫ y, ‖f y • κ x y‖ ∂skyMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f‖ * ‖κ x y‖ ∂skyMeasure :=
        integral_mono (integrable_smul_kernel f hint).norm (hint.norm.const_mul _) fun y => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (norm_nonneg _)
    _ = ‖f‖ * ∫ y, ‖κ x y‖ ∂skyMeasure := integral_const_mul _ _

/-- **Equivariance of the kernel operator**: `(𝒦 f)(T x) = T (𝒦 (f ∘ T))(x)`. -/
theorem kerFun_map (hκ : KEquiv κ) (T : SkyRot) (f : C(Sph, ℝ)) (x : Sph)
    (hint : Integrable (fun y : Sph => κ x y) skyMeasure) :
    kerFun κ f (T.map x) = liftE T.R (kerFun κ (fun y => f (T.map y)) x) := by
  unfold kerFun
  rw [← T.integral_comp (fun y => f y • κ (T.map x : Fit.E3) y)]
  have hi : Integrable (fun y : Sph => f (T.map y) • κ x y) skyMeasure :=
    integrable_smul_kernel (f.comp ⟨T.map, T.continuous_map⟩) hint
  rw [← (liftE T.R).integral_comp_comm hi]
  congr 1; funext y
  show f (T.map y) • κ (liftE T.R x) (liftE T.R y) = liftE T.R (f (T.map y) • κ x y)
  rw [hκ T.R T.hdot, map_smul]

end Equivariant

/-! ## 3. The kernel at the north pole, in spherical coordinates -/

lemma ofLp_skyPt (ω : ℝ × ℝ) : WithLp.ofLp (skyPt ω : Fit.E3) = nVec ω.1 ω.2 := rfl

lemma dotE_north (ω : ℝ × ℝ) : dotE north (skyPt ω) = cos ω.1 := by
  unfold dotE; rw [north_coe, ofLp_skyPt, dot3]; simp [nVec]

lemma north_unit : dotE (north : Fit.E3) north = 1 := dotE_sph north

lemma skyPt_unit (ω : ℝ × ℝ) : dotE (skyPt ω : Fit.E3) (skyPt ω) = 1 := dotE_sph _

/-- `‖(x·y) x - y‖ = |sin θ|` at the north pole. -/
lemma norm_numer_north (ω : ℝ × ℝ) :
    ‖dotE north (skyPt ω) • (north : Fit.E3) - (skyPt ω : Fit.E3)‖ = |sin ω.1| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_numer_sq _ _ north_unit (skyPt_unit ω), dotE_north,
    ← Real.sqrt_sq_eq_abs, sin_sq]

lemma skyDens_coe_of_mem {p : ℝ × ℝ} (hp : p ∈ skyDomain) : (skyDens p : ℝ) = sin p.1 / (4 * π) :=
  skyDens_coe hp

lemma sin_nonneg_of_mem {p : ℝ × ℝ} (hp : p ∈ skyDomain) : 0 ≤ sin p.1 :=
  sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2

lemma cos_lt_one_of_mem {p : ℝ × ℝ} (hp : p ∈ skyDomain) (h0 : p.1 ≠ 0) : cos p.1 < 1 := by
  have hθ : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm h0)
  have h1 := cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.1.2 hθ
  rwa [cos_zero] at h1

lemma sin_eq_zero_of_cos_eq_one {θ : ℝ} (h : cos θ = 1) : sin θ = 0 := by
  have := sin_sq_add_cos_sq θ
  rw [h] at this
  nlinarith [sq_nonneg (sin θ)]

/-- `sin² θ/(1 - cos θ) = 1 + cos θ` (both sides read `0`-safe off the pole). -/
lemma sin_sq_div (θ : ℝ) (h : cos θ < 1) : sin θ ^ 2 / (1 - cos θ) = 1 + cos θ := by
  rw [div_eq_iff (by linarith), sin_sq]; ring

/-- **The weight of the kernel at the north pole**: `sin θ · ‖K(e₃, n)‖ ≤ 2`. -/
lemma sin_mul_norm_gK_north {p : ℝ × ℝ} (hp : p ∈ skyDomain) :
    sin p.1 * ‖gK north (skyPt p)‖ ≤ 2 := by
  unfold gK
  rw [norm_smul, norm_numer_north, Real.norm_eq_abs, dotE_north,
    abs_of_nonneg (sin_nonneg_of_mem hp)]
  rcases eq_or_lt_of_le (cos_le_one p.1) with h | h
  · rw [h, sub_self, _root_.inv_zero, abs_zero, zero_mul, mul_zero]; norm_num
  · rw [abs_of_pos (inv_pos.2 (sub_pos.2 h))]
    have e : sin p.1 * ((1 - cos p.1)⁻¹ * sin p.1) = sin p.1 ^ 2 / (1 - cos p.1) := by
      field_simp
    rw [e, sin_sq_div _ h]
    linarith [cos_le_one p.1]

/-- `1 - cos θ ≥ 2θ²/π²` on `[0, π]` (Jordan). -/
lemma one_sub_cos_ge {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 2 * (θ / π) ^ 2 ≤ 1 - cos θ := by
  have hj := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  have e : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
    have h1 := cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    have h2 := sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [e]
  have hπ0 := Real.pi_pos
  have h1 : θ / π ≤ sin (θ / 2) := by
    calc θ / π = 2 / π * (θ / 2) := by field_simp
      _ ≤ sin (θ / 2) := hj
  have h2 : 0 ≤ θ / π := by positivity
  nlinarith

/-- The cut-off parameter `δ(η) = η²/8` for the angular cut-off `η`. -/
def cutδ (η : ℝ) : ℝ := η ^ 2 / 8

/-- Off the polar cap `θ < η` the cut-off is inactive at the north pole. -/
lemma cut_inactive {p : ℝ × ℝ} (hp : p ∈ skyDomain) {η : ℝ} (hη : 0 ≤ η) (hθ : η ≤ p.1) :
    cutδ η ≤ 1 - cos p.1 := by
  have h := one_sub_cos_ge hp.1.1 hp.1.2
  have hπ := Real.pi_le_four
  have hπ0 := Real.pi_pos
  unfold cutδ
  have h1 : η / π ≤ p.1 / π := div_le_div_of_nonneg_right hθ hπ0.le
  have h2 : η / 4 ≤ η / π := div_le_div_of_nonneg_left hη hπ0 hπ
  have h3 : 0 ≤ η / 4 := by positivity
  have h4 : (η / 4) ^ 2 ≤ (p.1 / π) ^ 2 := pow_le_pow_left₀ h3 (h2.trans h1) 2
  nlinarith

/-- **The cut-off error at the north pole**: `sin θ ‖K - K_δ‖ ≤ 2`, and it vanishes for `θ ≥ η`. -/
lemma sin_mul_norm_diff_north {p : ℝ × ℝ} (hp : p ∈ skyDomain) {η : ℝ} (hη : 0 < η) :
    sin p.1 * ‖gK north (skyPt p) - gKc (cutδ η) north (skyPt p)‖ ≤ 2 ∧
      (η ≤ p.1 → gK north (skyPt p) - gKc (cutδ η) north (skyPt p) = 0) := by
  have hδ : 0 < cutδ η := by unfold cutδ; positivity
  have e : gK north (skyPt p) - gKc (cutδ η) north (skyPt p) =
      ((1 - cos p.1)⁻¹ - (max (1 - cos p.1) (cutδ η))⁻¹) •
        (dotE north (skyPt p) • (north : Fit.E3) - (skyPt p : Fit.E3)) := by
    unfold gK gKc; rw [dotE_north, sub_smul]
  refine ⟨?_, fun hθ => ?_⟩
  · rw [e, norm_smul, norm_numer_north, Real.norm_eq_abs, abs_of_nonneg (sin_nonneg_of_mem hp)]
    rcases eq_or_lt_of_le (cos_le_one p.1) with h | h
    · rw [sin_eq_zero_of_cos_eq_one h]; norm_num
    · have hc : 0 < 1 - cos p.1 := sub_pos.2 h
      have hle : (max (1 - cos p.1) (cutδ η))⁻¹ ≤ (1 - cos p.1)⁻¹ :=
        inv_anti₀ hc (le_max_left _ _)
      have hpos : 0 ≤ (max (1 - cos p.1) (cutδ η))⁻¹ :=
        inv_nonneg.2 (le_trans hc.le (le_max_left _ _))
      rw [abs_of_nonneg (by linarith)]
      have hs := sin_nonneg_of_mem hp
      calc sin p.1 * (((1 - cos p.1)⁻¹ - (max (1 - cos p.1) (cutδ η))⁻¹) * sin p.1)
          ≤ sin p.1 * ((1 - cos p.1)⁻¹ * sin p.1) := by
            apply mul_le_mul_of_nonneg_left _ hs
            exact mul_le_mul_of_nonneg_right (by linarith) hs
        _ = sin p.1 ^ 2 / (1 - cos p.1) := by field_simp
        _ = 1 + cos p.1 := sin_sq_div _ h
        _ ≤ 2 := by linarith [cos_le_one p.1]
  · have hc := cut_inactive hp hη.le hθ
    rw [e, max_eq_left hc, sub_self, zero_smul]

/-! ### Sky integrals in coordinates -/

lemma integral_skyProb_eq (F : ℝ × ℝ → ℝ) :
    ∫ ω, F ω ∂skyProb = ∫ p in skyDomain, (skyDens p : ℝ) * F p := by
  rw [skyProb, integral_withDensity_eq_integral_smul measurable_skyDens]
  simp only [NNReal.smul_def, smul_eq_mul]

lemma volume_fst_eq_zero : volume {p : ℝ × ℝ | p.1 = 0} = 0 := by
  have e : {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by ext; simp
  rw [e, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- **Sky means of functions with an integrable `sin θ` weight**: if `sin θ · F = G` off the
pole `θ = 0`, with `G` continuous, then `⟨F⟩ = (4π)⁻¹ ∫∫ G`. -/
theorem integral_skyProb_of_sin_mul {F G : ℝ × ℝ → ℝ} (hG : Continuous G)
    (h : ∀ p ∈ skyDomain, p.1 ≠ 0 → sin p.1 * F p = G p) :
    ∫ ω, F ω ∂skyProb = (4 * π)⁻¹ * ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, G (θ, φ) := by
  rw [integral_skyProb_eq]
  have hae : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ skyDomain →
      (skyDens p : ℝ) * F p = (4 * π)⁻¹ * G p := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 volume_fst_eq_zero] with p hp hdom
    have h0 : p.1 ≠ 0 := hp
    rw [skyDens_coe hdom, ← h p hdom h0]
    ring
  rw [setIntegral_congr_ae measurableSet_skyDomain hae, MeasureTheory.integral_const_mul,
    setIntegral_skyDomain hG.continuousOn]

/-- **Integrability and `L¹` bound** from a bound on the `sin θ`-weighted norm. -/
theorem integrable_skyProb_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : AEStronglyMeasurable F (volume.restrict skyDomain))
    {C : ℝ} (hb : ∀ p ∈ skyDomain, sin p.1 * ‖F p‖ ≤ C) : Integrable F skyProb := by
  rw [skyProb, integrable_withDensity_iff_integrable_smul measurable_skyDens]
  have hmeas : AEStronglyMeasurable (fun p => skyDens p • F p) (volume.restrict skyDomain) :=
    (measurable_skyDens.aestronglyMeasurable).smul hF
  refine Integrable.mono' (g := fun _ => C / (4 * π))
    (integrableOn_const isCompact_skyDomain.measure_lt_top.ne) hmeas
    ((ae_restrict_mem measurableSet_skyDomain).mono fun p hp => ?_)
  rw [NNReal.smul_def, norm_smul, Real.norm_eq_abs, NNReal.abs_eq, skyDens_coe hp,
    div_mul_eq_mul_div, mul_comm]
  have := hb p hp
  have hπ := Real.pi_pos
  rw [mul_comm] at this
  exact div_le_div_of_nonneg_right this (by positivity)

lemma measurable_gK_skyPt (x : Fit.E3) : Measurable fun ω : ℝ × ℝ => gK x (skyPt ω) := by
  have hc : Continuous fun ω : ℝ × ℝ => dotE x (skyPt ω) :=
    continuous_const.dotProduct ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_skyPt))
  unfold gK
  exact ((continuous_const.sub hc).measurable.inv).smul
    ((hc.smul continuous_const).sub (continuous_subtype_val.comp continuous_skyPt)).measurable

lemma measurable_gK (x : Fit.E3) : Measurable fun y : Sph => gK x y := by
  have hc : Continuous fun y : Sph => dotE x y :=
    continuous_const.dotProduct ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  unfold gK
  exact ((continuous_const.sub hc).measurable.inv).smul
    ((hc.smul continuous_const).sub continuous_subtype_val).measurable

lemma continuous_gKc {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : Fit.E3 × Fit.E3 => gKc δ p.1 p.2 := by
  have hc : Continuous fun p : Fit.E3 × Fit.E3 => dotE p.1 p.2 :=
    ((PiLp.continuous_ofLp 2 _).comp continuous_fst).dotProduct
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  unfold gKc
  refine ((continuous_const.sub hc).max continuous_const).inv₀ (fun p => ?_) |>.smul
    ((hc.smul continuous_fst).sub continuous_snd)
  exact (lt_of_lt_of_le hδ (le_max_right _ _)).ne'

/-- **The kernel is integrable at the north pole**, with `∫ ‖K(e₃, y)‖ ≤ π`. -/
theorem integrable_gK_north : Integrable (fun y : Sph => gK north y) skyMeasure := by
  rw [skyMeasure, integrable_map_measure (measurable_gK _).aestronglyMeasurable
    continuous_skyPt.measurable.aemeasurable]
  exact integrable_skyProb_of_bound (measurable_gK_skyPt _).aestronglyMeasurable
    fun p hp => sin_mul_norm_gK_north hp

/-! ## 4. Polar-cap estimates -/

/-- **Sky means of functions supported in a polar cap**: if `sin θ |F| ≤ 2` on the coordinate
rectangle and `F = 0` for `θ ≥ η`, then `|⟨F⟩| ≤ η`. -/
theorem abs_integral_skyProb_le_of_cap {F : ℝ × ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hb : ∀ p ∈ skyDomain, sin p.1 * |F p| ≤ 2) (hz : ∀ p ∈ skyDomain, η ≤ p.1 → F p = 0) :
    |∫ ω, F ω ∂skyProb| ≤ η := by
  rw [integral_skyProb_eq]
  set s' := skyDomain ∩ {p : ℝ × ℝ | p.1 < η}
  have hs' : s' ⊆ skyDomain := inter_subset_left
  have e := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    (f := fun p => (skyDens p : ℝ) * F p) measurableSet_skyDomain hs' (fun p hp => by
      have h1 : η ≤ p.1 := not_lt.1 fun h => hp.2 ⟨hp.1, h⟩
      simp only [hz p hp.1 h1, mul_zero])
  rw [e]
  have hbox : s' ⊆ Icc (0:ℝ) η ×ˢ Icc (0:ℝ) (2 * π) := fun p hp =>
    ⟨⟨hp.1.1.1, hp.2.le⟩, hp.1.2⟩
  have hv : volume (Icc (0:ℝ) η ×ˢ Icc (0:ℝ) (2 * π)) =
      ENNReal.ofReal η * ENNReal.ofReal (2 * π) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
      sub_zero]
  have hfin : volume (Icc (0:ℝ) η ×ˢ Icc (0:ℝ) (2 * π)) ≠ ⊤ := by
    rw [hv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hreal : volume.real s' ≤ η * (2 * π) := by
    refine (measureReal_mono hbox hfin).trans (le_of_eq ?_)
    rw [Measure.real, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη,
      ENNReal.toReal_ofReal (by positivity)]
  have hπ := Real.pi_pos
  have hC : ∀ p ∈ s', ‖(skyDens p : ℝ) * F p‖ ≤ 1 / (2 * π) := fun p hp => by
    rw [Real.norm_eq_abs, abs_mul, skyDens_coe hp.1, abs_div,
      abs_of_nonneg (sin_nonneg_of_mem hp.1), abs_of_pos (by positivity : (0:ℝ) < 4 * π),
      div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hb p hp.1]
  have h := norm_setIntegral_le_of_norm_le_const (lt_of_le_of_lt (measure_mono hbox)
    (lt_top_iff_ne_top.2 hfin)) hC
  rw [Real.norm_eq_abs] at h
  calc |∫ p in s', (skyDens p : ℝ) * F p| ≤ 1 / (2 * π) * volume.real s' := h
    _ ≤ 1 / (2 * π) * (η * (2 * π)) := by gcongr
    _ = η := by field_simp

lemma measurable_norm_skyPt {g : ℝ × ℝ → Fit.E3} (hg : Measurable g) :
    AEStronglyMeasurable (fun ω => ‖g ω‖) skyProb := hg.norm.aestronglyMeasurable

/-- **`∫ ‖K(e₃, y)‖ ≤ 4`.** -/
theorem integral_norm_gK_north_le : ∫ y, ‖gK north y‖ ∂skyMeasure ≤ 4 := by
  rw [integral_skyMeasure (f := fun y : Sph => ‖gK north y‖)
    (measurable_gK _).norm.aestronglyMeasurable]
  have h := abs_integral_skyProb_le_of_cap (F := fun ω => ‖gK north (skyPt ω)‖)
    (η := 4) (by norm_num) (fun p hp => by rw [abs_norm]; exact sin_mul_norm_gK_north hp)
    (fun p hp h4 => absurd (lt_of_le_of_lt hp.1.2 (lt_of_lt_of_le Real.pi_lt_four h4))
      (lt_irrefl _))
  exact (le_abs_self _).trans h

lemma measurable_gKc_skyPt (δ : ℝ) (x : Fit.E3) :
    Measurable fun ω : ℝ × ℝ => gKc δ x (skyPt ω) := by
  have hc : Continuous fun ω : ℝ × ℝ => dotE x (skyPt ω) :=
    continuous_const.dotProduct ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_skyPt))
  unfold gKc
  exact (((continuous_const.sub hc).max continuous_const).measurable.inv).smul
    ((hc.smul continuous_const).sub (continuous_subtype_val.comp continuous_skyPt)).measurable

lemma measurable_gKc (δ : ℝ) (x : Fit.E3) : Measurable fun y : Sph => gKc δ x y := by
  have hc : Continuous fun y : Sph => dotE x y :=
    continuous_const.dotProduct ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  unfold gKc
  exact (((continuous_const.sub hc).max continuous_const).measurable.inv).smul
    ((hc.smul continuous_const).sub continuous_subtype_val).measurable

lemma integrable_gKc {δ : ℝ} (hδ : 0 < δ) (x : Fit.E3) :
    Integrable (fun y : Sph => gKc δ x y) skyMeasure := by
  have hc : Continuous fun y : Sph => gKc δ x y :=
    (continuous_gKc hδ).comp (continuous_const.prodMk continuous_subtype_val)
  exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)

/-- **The cut-off error**: `∫ ‖K(e₃, y) - K_{δ(η)}(e₃, y)‖ ≤ η`. -/
theorem integral_norm_diff_north_le {η : ℝ} (hη : 0 < η) :
    ∫ y, ‖gK north y - gKc (cutδ η) north y‖ ∂skyMeasure ≤ η := by
  rw [integral_skyMeasure (f := fun y : Sph => ‖gK north y - gKc (cutδ η) north y‖)
    ((measurable_gK _).sub (measurable_gKc _ _)).norm.aestronglyMeasurable]
  have h := abs_integral_skyProb_le_of_cap
    (F := fun ω => ‖gK north (skyPt ω) - gKc (cutδ η) north (skyPt ω)‖) hη.le
    (fun p hp => by rw [abs_norm]; exact (sin_mul_norm_diff_north hp hη).1)
    (fun p hp h => by simp only [(sin_mul_norm_diff_north hp hη).2 h, norm_zero])
  exact (le_abs_self _).trans h

/-! ## 5. Integral operators with continuous kernels are compact (Arzelà–Ascoli) -/

section ContKernel

variable {κ : Sph → Sph → Fit.E3}

lemma integrable_contKer (hκ : Continuous (uncurry κ)) (f : SF) (x : Sph) :
    Integrable (fun y => f y • κ x y) skyMeasure := by
  have hc : Continuous fun y => f y • κ x y :=
    f.continuous.smul (hκ.comp (continuous_const.prodMk continuous_id))
  exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)

lemma exists_bound_contKer (hκ : Continuous (uncurry κ)) :
    ∃ M, 0 ≤ M ∧ ∀ x y, ‖κ x y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Sph × Sph)).exists_bound_of_continuousOn
    hκ.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun x y => (hM (x, y) (mem_univ _)).trans (le_max_left _ _)⟩

lemma norm_contKer_le {M : ℝ} (hM : ∀ x y, ‖κ x y‖ ≤ M) (f : SF)
    (x : Sph) : ‖∫ y, f y • κ x y ∂skyMeasure‖ ≤ ‖f‖ * M := by
  have h := norm_integral_le_of_norm_le_const (μ := skyMeasure) (f := fun y => f y • κ x y)
    (C := ‖f‖ * M) (Eventually.of_forall fun y => by
      rw [norm_smul]
      exact mul_le_mul (f.norm_coe_le_norm y) (hM x y) (norm_nonneg _) (norm_nonneg _))
  rwa [probReal_univ, mul_one] at h

lemma dist_contKer_le (hκ : Continuous (uncurry κ)) {ε : ℝ} {x x' : Sph}
    (hε : ∀ y, dist (κ x y) (κ x' y) < ε) (f : SF) :
    dist (∫ y, f y • κ x y ∂skyMeasure) (∫ y, f y • κ x' y ∂skyMeasure) ≤ ‖f‖ * ε := by
  rw [dist_eq_norm, ← integral_sub (integrable_contKer hκ f x) (integrable_contKer hκ f x')]
  have h := norm_integral_le_of_norm_le_const (μ := skyMeasure)
    (f := fun y => f y • κ x y - f y • κ x' y) (C := ‖f‖ * ε) (Eventually.of_forall fun y => by
      rw [← smul_sub, norm_smul, ← dist_eq_norm]
      exact mul_le_mul (f.norm_coe_le_norm y) (hε y).le dist_nonneg (norm_nonneg _))
  rwa [probReal_univ, mul_one] at h

/-- **Arzelà–Ascoli**: an operator `C⁰(𝕊²) → C⁰(𝕊², ℝ³)` given by a jointly continuous kernel maps
the unit ball into a compact set. -/
theorem isCompactOperator_of_contKer (hκ : Continuous (uncurry κ)) (G : SF →L[ℝ] Fld)
    (hG : ∀ f x, G f x = ∫ y, f y • κ x y ∂skyMeasure) : IsCompactOperator G := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_contKer hκ
  set e := ContinuousMap.isometryEquivBoundedOfCompact Sph Fit.E3
  set A : Set (BoundedContinuousFunction Sph Fit.E3) := e '' (G '' Metric.closedBall 0 1)
  have hcoe : ∀ g : Fld, ∀ x, e g x = g x := fun g x => rfl
  have in_s : ∀ (g : BoundedContinuousFunction Sph Fit.E3) (x : Sph), g ∈ A → g x ∈ Metric.closedBall (0 : Fit.E3) M := by
    rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [hcoe, hG, mem_closedBall_zero_iff]
    refine (norm_contKer_le hM f x).trans ?_
    have : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.1 hf
    nlinarith
  have hunif : UniformContinuous (uncurry κ) := CompactSpace.uniformContinuous_of_continuous hκ
  have H : Equicontinuous ((↑) : A → Sph → Fit.E3) := by
    refine (Metric.uniformEquicontinuous_iff.2 fun ε hε => ?_).equicontinuous
    obtain ⟨ρ, hρ, hρκ⟩ := Metric.uniformContinuous_iff.1 hunif (ε / 2) (by positivity)
    refine ⟨ρ, hρ, fun x x' hxx' g => ?_⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, hg⟩ := g.2
    have hfn : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.1 hf
    show dist ((g : BoundedContinuousFunction Sph Fit.E3) x)
      ((g : BoundedContinuousFunction Sph Fit.E3) x') < ε
    rw [← hg, hcoe, hcoe, hG, hG]
    have hy : ∀ y, dist (κ x y) (κ x' y) < ε / 2 := fun y => by
      have := hρκ (a := (x, y)) (b := (x', y)) (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hxx')
      exact this
    calc dist (∫ y, f y • κ x y ∂skyMeasure) (∫ y, f y • κ x' y ∂skyMeasure) ≤ ‖f‖ * (ε / 2) :=
          dist_contKer_le hκ hy f
      _ ≤ 1 * (ε / 2) := by gcongr
      _ < ε := by linarith
  have hcpt : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall _ _) A in_s H
  refine ⟨e.symm '' closure A, hcpt.image e.symm.continuous, ?_⟩
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun f hf => ?_
  exact ⟨e (G f), subset_closure ⟨G f, ⟨f, hf, rfl⟩, rfl⟩, e.symm_apply_apply _⟩

end ContKernel

/-! ## 6. The cut-off operators and the Green operator -/

/-- The integral `(G f)(x) = ∫ f(y) K(x, y) dσ(y)/(4π)`. -/
def greenFun (f : SF) (x : Sph) : Fit.E3 := kerFun gK f x

/-- The cut-off integral `(G_η f)(x) = ∫ f(y) K_{δ(η)}(x, y) dσ(y)/(4π)`. -/
def cutFun (η : ℝ) (f : SF) (x : Sph) : Fit.E3 := kerFun (gKc (cutδ η)) f x

lemma integrable_gK (x : Sph) : Integrable (fun y : Sph => gK x y) skyMeasure :=
  integrable_of_equiv gK_equiv integrable_gK_north x

lemma integral_norm_gK_le (x : Sph) : ∫ y, ‖gK x y‖ ∂skyMeasure ≤ 4 := by
  rw [integral_norm_of_equiv gK_equiv x]; exact integral_norm_gK_north_le

lemma cutδ_pos {η : ℝ} (hη : 0 < η) : 0 < cutδ η := by unfold cutδ; positivity

lemma integrable_diff (η : ℝ) (hη : 0 < η) (x : Sph) :
    Integrable (fun y : Sph => gK x y - gKc (cutδ η) x y) skyMeasure :=
  (integrable_gK x).sub (integrable_gKc (cutδ_pos hη) _)

lemma integral_norm_diff_le {η : ℝ} (hη : 0 < η) (x : Sph) :
    ∫ y, ‖gK x y - gKc (cutδ η) x y‖ ∂skyMeasure ≤ η := by
  rw [integral_norm_of_equiv (gK_equiv.sub (gKc_equiv (cutδ η))) x]
  exact integral_norm_diff_north_le hη

lemma norm_greenFun_le (f : SF) (x : Sph) : ‖greenFun f x‖ ≤ 4 * ‖f‖ := by
  have h := norm_kerFun_le f (integrable_gK x)
  have h4 := integral_norm_gK_le x
  unfold greenFun
  nlinarith [norm_nonneg f]

lemma greenFun_sub_cutFun (η : ℝ) (hη : 0 < η) (f : SF) (x : Sph) :
    greenFun f x - cutFun η f x = kerFun (fun x y => gK x y - gKc (cutδ η) x y) f x := by
  unfold greenFun cutFun kerFun
  rw [← integral_sub (integrable_smul_kernel f (integrable_gK x))
    (integrable_smul_kernel f (integrable_gKc (cutδ_pos hη) _))]
  congr 1; funext y; rw [smul_sub]

/-- **Uniform approximation by the cut-off operators**: `|G f - G_η f| ≤ η ‖f‖`. -/
theorem norm_greenFun_sub_cutFun_le {η : ℝ} (hη : 0 < η) (f : SF) (x : Sph) :
    ‖greenFun f x - cutFun η f x‖ ≤ η * ‖f‖ := by
  rw [greenFun_sub_cutFun η hη]
  have h := norm_kerFun_le (κ := fun x y => gK x y - gKc (cutδ η) x y) f (integrable_diff η hη x)
  have h2 := integral_norm_diff_le hη x
  nlinarith [norm_nonneg f]

lemma continuous_cutFun {η : ℝ} (hη : 0 < η) (f : SF) : Continuous (cutFun η f) := by
  have hκ : Continuous (uncurry fun (x y : Sph) => f y • gKc (cutδ η) x y) :=
    (f.continuous.comp continuous_snd).smul ((continuous_gKc (cutδ_pos hη)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  have h := continuous_parametric_integral_of_continuous (μ := skyMeasure) hκ
    (isCompact_univ (X := Sph))
  simp only [Measure.restrict_univ] at h
  exact h

/-- **Continuity of the Green integral**, as a uniform limit of the cut-off integrals. -/
theorem continuous_greenFun (f : SF) : Continuous (greenFun f) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  set η := ε / (‖f‖ + 1)
  have hη : 0 < η := by positivity
  refine ⟨cutFun η f, continuous_cutFun hη f, fun x => hεu ?_⟩
  rw [dist_eq_norm]
  calc ‖greenFun f x - cutFun η f x‖ ≤ η * ‖f‖ := norm_greenFun_sub_cutFun_le hη f x
    _ < ε := by
        simp only [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg f]

lemma greenFun_add (f g : SF) (x : Sph) : greenFun (f + g) x = greenFun f x + greenFun g x := by
  unfold greenFun kerFun
  rw [← integral_add (integrable_smul_kernel f (integrable_gK x))
    (integrable_smul_kernel g (integrable_gK x))]
  congr 1; funext y; rw [ContinuousMap.add_apply, add_smul]

lemma greenFun_smul (c : ℝ) (f : SF) (x : Sph) : greenFun (c • f) x = c • greenFun f x := by
  unfold greenFun kerFun
  rw [← integral_smul]
  congr 1; funext y; rw [ContinuousMap.smul_apply, smul_eq_mul, mul_smul]

lemma cutFun_add {η : ℝ} (hη : 0 < η) (f g : SF) (x : Sph) :
    cutFun η (f + g) x = cutFun η f x + cutFun η g x := by
  unfold cutFun kerFun
  rw [← integral_add (integrable_smul_kernel f (integrable_gKc (cutδ_pos hη) _))
    (integrable_smul_kernel g (integrable_gKc (cutδ_pos hη) _))]
  congr 1; funext y; rw [ContinuousMap.add_apply, add_smul]

lemma cutFun_smul (η c : ℝ) (f : SF) (x : Sph) : cutFun η (c • f) x = c • cutFun η f x := by
  unfold cutFun kerFun
  rw [← integral_smul]
  congr 1; funext y; rw [ContinuousMap.smul_apply, smul_eq_mul, mul_smul]

/-- **The Green operator `G = ∂₊⁻¹` (gradient part) of the sky**:
`(G f)(x) = ∫ f(y) ((x·y) x - y)/(1 - x·y) dσ(y)/(4π)`, a bounded linear operator
`C⁰(𝕊²) → C⁰(𝕊², ℝ³)` with `‖G‖ ≤ 4`. -/
def greenOp : SF →L[ℝ] Fld :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨greenFun f, continuous_greenFun f⟩
      map_add' := fun f g => by ext1 x; exact greenFun_add f g x
      map_smul' := fun c f => by ext1 x; exact greenFun_smul c f x } 4
    fun f => (ContinuousMap.norm_le _ (by positivity)).2 fun x => norm_greenFun_le f x

lemma greenOp_apply (f : SF) (x : Sph) :
    greenOp f x = ∫ y, f y • gK x y ∂skyMeasure := rfl

theorem norm_greenOp_le : ‖greenOp‖ ≤ 4 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => norm_greenFun_le f x

/-- The cut-off operator `G_η`, `η > 0`. -/
def cutOp (η : ℝ) (hη : 0 < η) : SF →L[ℝ] Fld :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨cutFun η f, continuous_cutFun hη f⟩
      map_add' := fun f g => by ext1 x; exact cutFun_add hη f g x
      map_smul' := fun c f => by ext1 x; exact cutFun_smul η c f x } (4 + η)
    fun f => (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      show ‖cutFun η f x‖ ≤ (4 + η) * ‖f‖
      have h1 := norm_greenFun_le f x
      have h2 := norm_greenFun_sub_cutFun_le hη f x
      have h3 := norm_sub_norm_le (cutFun η f x) (greenFun f x)
      rw [norm_sub_rev] at h3
      linarith

lemma cutOp_apply {η : ℝ} (hη : 0 < η) (f : SF) (x : Sph) : cutOp η hη f x = cutFun η f x := rfl

theorem isCompactOperator_cutOp {η : ℝ} (hη : 0 < η) : IsCompactOperator (cutOp η hη) :=
  isCompactOperator_of_contKer (κ := fun x y : Sph => gKc (cutδ η) x y)
    ((continuous_gKc (cutδ_pos hη)).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))) (cutOp η hη) fun _ _ => rfl

theorem norm_greenOp_sub_cutOp_le {η : ℝ} (hη : 0 < η) : ‖greenOp - cutOp η hη‖ ≤ η :=
  ContinuousLinearMap.opNorm_le_bound _ hη.le fun f =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      show ‖greenFun f x - cutFun η f x‖ ≤ η * ‖f‖
      exact norm_greenFun_sub_cutFun_le hη f x

/-- **The Green operator is compact** (`greenOp_isCompact`): the norm limit of the compact cut-off
operators `G_η`, `η → 0`. -/
theorem greenOp_isCompact : IsCompactOperator greenOp := by
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun n : ℕ => cutOp (1 / ((n : ℝ) + 1)) (by positivity))
    ?_ (Eventually.of_forall fun n => isCompactOperator_cutOp _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]
  exact norm_greenOp_sub_cutOp_le _

/-- The coordinate functional `v ↦ v i` on `E3`. -/
def coordL (i : Fin 3) : Fit.E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun v => WithLp.ofLp v i, fun v w => by simp⟩,
    fun c v => by simp⟩

/-- The functional `v ↦ ⟨v, x⟩` on `E3`. -/
def dotL (x : Fit.E3) : Fit.E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun v => dotE v x, fun v w => by
    unfold dotE; simp [add_dotProduct]⟩, fun c v => by unfold dotE; simp [smul_dotProduct]⟩

/-- **Exact tangency of the Green operator**: `⟨(G f)(x), x⟩ = 0` at every sky point. -/
theorem greenOp_tangent (f : SF) (x : Sph) : dotE (greenOp f x) x = 0 := by
  rw [greenOp_apply]
  have h := (dotL (x : Fit.E3)).integral_comp_comm (integrable_smul_kernel f (integrable_gK x))
  change dotL (x : Fit.E3) (∫ y, f y • gK x y ∂skyMeasure) = 0
  rw [← h]
  have h0 : ∀ y : Sph, dotL (x : Fit.E3) (f y • gK x y) = 0 := fun y => by
    show dotE (f y • gK x y) x = 0
    rw [dotE_smul_left, gK_tangent _ _ (dotE_sph x), mul_zero]
  simp only [h0, integral_zero]

/-! ## 7. The action on `ℓ = 1` harmonics -/

/-- The linear sky function `y ↦ w·y`, an `ℓ = 1` spherical harmonic of mean zero. -/
def linF (w : V3) : SF :=
  ⟨fun y => w ⬝ᵥ WithLp.ofLp (y : Fit.E3),
    continuous_const.dotProduct ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)⟩

lemma linF_apply (w : V3) (y : Sph) : linF w y = w ⬝ᵥ WithLp.ofLp (y : Fit.E3) := rfl

/-- The tangential projection `P_x w = w - (w·x) x`. -/
def tanProj (w x : V3) : V3 := w - (w ⬝ᵥ x) • x

/-- `e₃ = (0, 0, 1)`. -/
def e3v : V3 := ![0, 0, 1]

lemma ofLp_gK_north (ω : ℝ × ℝ) : WithLp.ofLp (gK north (skyPt ω)) =
    (1 - cos ω.1)⁻¹ • ![-(sin ω.1 * cos ω.2), -(sin ω.1 * sin ω.2), 0] := by
  unfold gK
  rw [dotE_north]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, north_coe, ofLp_skyPt]
  congr 1
  ext i; fin_cases i <;> simp [nVec]

lemma int_phi_cos (a b c : ℝ) :
    ∫ φ in (0:ℝ)..2 * π, (a * cos φ ^ 2 + b * (sin φ * cos φ) + c * cos φ) = a * π := by
  have h1 : IntervalIntegrable (fun φ => a * cos φ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ => a * cos φ ^ 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun φ => b * (sin φ * cos φ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ => b * (sin φ * cos φ)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun φ => c * cos φ) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ => c * cos φ).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_mul_cos₁, integral_cos]
  simp

lemma int_phi_sin (a b c : ℝ) :
    ∫ φ in (0:ℝ)..2 * π, (a * sin φ ^ 2 + b * (sin φ * cos φ) + c * sin φ) = a * π := by
  have h1 : IntervalIntegrable (fun φ => a * sin φ ^ 2) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ => a * sin φ ^ 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun φ => b * (sin φ * cos φ)) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ => b * (sin φ * cos φ)).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun φ => c * sin φ) volume 0 (2 * π) :=
    (by fun_prop : Continuous fun φ => c * sin φ).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin_sq, integral_sin_mul_cos₁, integral_sin]
  simp

lemma int_theta (k : ℝ) : ∫ θ in (0:ℝ)..π, (-(1 + cos θ) * k * sin θ) * π = -(2 * π * k) := by
  have e : (fun θ => (-(1 + cos θ) * k * sin θ) * π) =
      fun θ => (-(π * k)) * sin θ + (-(π * k)) * (sin θ * cos θ) := funext fun θ => by ring
  rw [e, intervalIntegral.integral_add (f := fun θ => -(π * k) * sin θ)
    (g := fun θ => -(π * k) * (sin θ * cos θ))
    ((continuous_const.mul continuous_sin).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_sin.mul continuous_cos)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin,
    Theorem12Fit.integral_sin_mul_cos]
  simp; ring

lemma dot_nVec (w : V3) (θ φ : ℝ) :
    w ⬝ᵥ nVec θ φ = w 0 * (sin θ * cos φ) + w 1 * (sin θ * sin φ) + w 2 * cos θ := by
  rw [dot3]; simp [nVec]

lemma coord_greenOp (f : SF) (x : Sph) (i : Fin 3) :
    WithLp.ofLp (greenOp f x) i = ∫ ω, f (skyPt ω) * WithLp.ofLp (gK x (skyPt ω)) i ∂skyProb := by
  have hint := integrable_smul_kernel f (integrable_gK x)
  have h := (coordL i).integral_comp_comm hint
  change coordL i (∫ y, f y • gK x y ∂skyMeasure) = _
  rw [← h, integral_skyMeasure (f := fun y : Sph => coordL i (f y • gK x y))
    ((coordL i).continuous.comp_aestronglyMeasurable hint.aestronglyMeasurable)]
  rfl

lemma ofLp_inj {v w : Fit.E3} (h : ∀ i, WithLp.ofLp v i = WithLp.ofLp w i) : v = w := by
  have : WithLp.ofLp v = WithLp.ofLp w := funext h
  simpa using congrArg (WithLp.toLp 2) this

/-- **`G(w·y)` at the north pole**, by explicit spherical integration:
`G(w·y)(e₃) = -½ (w₁, w₂, 0) = -½ P_{e₃} w`. -/
theorem greenOp_linF_north (w : V3) :
    WithLp.ofLp (greenOp (linF w) north) = (-(1 / 2 : ℝ)) • tanProj w e3v := by
  ext i
  rw [coord_greenOp]
  simp only [linF_apply, ofLp_skyPt, ofLp_gK_north]
  have hπ := Real.pi_pos
  fin_cases i
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_skyProb_of_sin_mul (G := fun p => (w ⬝ᵥ nVec p.1 p.2) * (-(1 + cos p.1) * cos p.2))
      ((continuous_const.dotProduct continuous_nVec).mul (by fun_prop)) (fun p hp h0 => by
        have hc := cos_lt_one_of_mem hp h0
        show sin p.1 * ((w ⬝ᵥ nVec p.1 p.2) * ((1 - cos p.1)⁻¹ * -(sin p.1 * cos p.2))) = _
        rw [← sin_sq_div _ hc]
        field_simp)]
    have hin : ∀ θ, ∫ φ in (0:ℝ)..2 * π, (w ⬝ᵥ nVec θ φ) * (-(1 + cos θ) * cos φ) =
        (-(1 + cos θ) * w 0 * sin θ) * π := fun θ => by
      have e : (fun φ => (w ⬝ᵥ nVec θ φ) * (-(1 + cos θ) * cos φ)) = fun φ =>
          (-(1 + cos θ) * w 0 * sin θ) * cos φ ^ 2 + (-(1 + cos θ) * w 1 * sin θ) *
            (sin φ * cos φ) + (-(1 + cos θ) * w 2 * cos θ) * cos φ := funext fun φ => by
        rw [dot_nVec]; ring
      rw [e, int_phi_cos]
    simp only [hin, int_theta]
    simp [tanProj, e3v]
    field_simp
    ring
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_skyProb_of_sin_mul (G := fun p => (w ⬝ᵥ nVec p.1 p.2) * (-(1 + cos p.1) * sin p.2))
      ((continuous_const.dotProduct continuous_nVec).mul (by fun_prop)) (fun p hp h0 => by
        have hc := cos_lt_one_of_mem hp h0
        show sin p.1 * ((w ⬝ᵥ nVec p.1 p.2) * ((1 - cos p.1)⁻¹ * -(sin p.1 * sin p.2))) = _
        rw [← sin_sq_div _ hc]
        field_simp)]
    have hin : ∀ θ, ∫ φ in (0:ℝ)..2 * π, (w ⬝ᵥ nVec θ φ) * (-(1 + cos θ) * sin φ) =
        (-(1 + cos θ) * w 1 * sin θ) * π := fun θ => by
      have e : (fun φ => (w ⬝ᵥ nVec θ φ) * (-(1 + cos θ) * sin φ)) = fun φ =>
          (-(1 + cos θ) * w 1 * sin θ) * sin φ ^ 2 + (-(1 + cos θ) * w 0 * sin θ) *
            (sin φ * cos φ) + (-(1 + cos θ) * w 2 * cos θ) * sin φ := funext fun φ => by
        rw [dot_nVec]; ring
      rw [e, int_phi_sin]
    simp only [hin, int_theta]
    simp [tanProj, e3v]
    field_simp
    ring
  · simp [tanProj, e3v, dot3]

lemma linF_comp_map (T : SkyRot) (w : V3) :
    (fun y => linF w (T.map y)) = fun y => linF (T.Rinv w) y := by
  funext y
  simp only [linF_apply, SkyRot.map, sphMap_coe]
  rw [← T.hinv w, T.hdot, T.hinv]

/-- **`G(w·y) = -½ P_x w` at every sky point**: the exact inverse of `div_S` on the `ℓ = 1`
harmonics (by rotation equivariance from the north pole). -/
theorem greenOp_linF (w : V3) (x : Sph) :
    WithLp.ofLp (greenOp (linF w) x) = (-(1 / 2 : ℝ)) • tanProj w (WithLp.ofLp (x : Fit.E3)) := by
  obtain ⟨T, rfl⟩ := exists_skyRot x
  have h := kerFun_map gK_equiv T (linF w) north (integrable_gK north)
  rw [linF_comp_map] at h
  change WithLp.ofLp (kerFun gK (linF w) (T.map north)) = _
  rw [h, ofLp_liftE]
  change T.R (WithLp.ofLp (greenOp (linF (T.Rinv w)) north)) = _
  rw [greenOp_linF_north, map_smul]
  congr 1
  simp only [tanProj, map_sub, map_smul, T.hinv]
  have hc : T.Rinv w ⬝ᵥ e3v = w ⬝ᵥ T.R e3v := by rw [← T.hdot, T.hinv]
  rw [hc, sphMap_coe, north_coe]
  rfl

/-! ### The ambient fields: `div_S G(w·y) = w·y`, `curl_S G(w·y) = 0` -/

/-- The ambient extension `B_w(x) = -½ (w - (w·x) x)` of `G(w·y)`. -/
def greenAmb (w : V3) (x : V3) : V3 := (-(1 / 2 : ℝ)) • tanProj w x

/-- The dot product with `w` as a continuous linear functional. -/
def dotLV (w : V3) : V3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ⟨⟨fun v => w ⬝ᵥ v, fun v v' => dotProduct_add w v v'⟩,
    fun c v => by simp [dotProduct_smul]⟩

lemma hasFDerivAt_greenAmb (w x : V3) :
    HasFDerivAt (greenAmb w)
      ((-(1 / 2 : ℝ)) • (-((w ⬝ᵥ x) • ContinuousLinearMap.id ℝ V3 + (dotLV w).smulRight x))) x := by
  have h1 : HasFDerivAt (fun x : V3 => (w ⬝ᵥ x) • x)
      ((w ⬝ᵥ x) • ContinuousLinearMap.id ℝ V3 + (dotLV w).smulRight x) x :=
    (dotLV w).hasFDerivAt.smul (hasFDerivAt_id x)
  have h2 := (h1.const_sub w).const_smul (-(1 / 2 : ℝ))
  simpa [greenAmb, tanProj, zero_sub] using h2

lemma fderiv_greenAmb (w x v : V3) :
    fderiv ℝ (greenAmb w) x v = (1 / 2 : ℝ) • ((w ⬝ᵥ x) • v + (w ⬝ᵥ v) • x) := by
  rw [(hasFDerivAt_greenAmb w x).fderiv]
  simp [dotLV, smul_add]
  abel

theorem contDiff_greenAmb (w : V3) : ContDiff ℝ ⊤ (greenAmb w) := by
  have h : ContDiff ℝ ⊤ fun x : V3 => (dotLV w x) • x := (dotLV w).contDiff.smul contDiff_id
  exact (contDiff_const.sub h).const_smul _

/-- `B_w` is tangent to the unit sphere. -/
theorem greenAmb_tangent (w x : V3) (hx : x ⬝ᵥ x = 1) : greenAmb w x ⬝ᵥ x = 0 := by
  simp [greenAmb, tanProj, smul_dotProduct, sub_dotProduct, hx]

/-- **`div_S B_w = w·n`**: `G` inverts the spherical divergence on `ℓ = 1`. -/
theorem divS_greenAmb (w : V3) (θ φ : ℝ) : divS (greenAmb w) θ φ = w ⬝ᵥ nVec θ φ := by
  unfold divS
  rw [fderiv_greenAmb, fderiv_greenAmb]
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul, eθ_dot_self, eφ_dot_self,
    nVec_dot_eθ, nVec_dot_eφ]
  ring

/-- **`curl_S B_w = 0`**: `G` produces gradient fields. -/
theorem curlS_greenAmb (w : V3) (θ φ : ℝ) : curlS (greenAmb w) θ φ = 0 := by
  unfold curlS
  rw [fderiv_greenAmb, fderiv_greenAmb]
  simp only [smul_dotProduct, add_dotProduct, smul_eq_mul, nVec_dot_eθ, nVec_dot_eφ]
  rw [eθ_dot_eφ, dotProduct_comm (eφ θ φ), eθ_dot_eφ]
  ring

/-- `G(w·y)` is the trace of `B_w`. -/
theorem greenOp_linF_eq_amb (w : V3) (x : Sph) :
    greenOp (linF w) x = WithLp.toLp 2 (greenAmb w (WithLp.ofLp (x : Fit.E3))) := by
  apply ofLp_inj; intro i
  rw [greenOp_linF]; rfl

/-! ## 8. The tangent Hodge operator `(f, g) ↦ G f + x × G g` -/

lemma continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → V3} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => f x ⨯₃ g x := by
  simp only [cross_apply]
  refine continuous_pi fun i => ?_
  have hf' := continuous_pi_iff.1 hf
  have hg' := continuous_pi_iff.1 hg
  fin_cases i <;> simp <;> fun_prop

/-- The cross product `x × v` in `E3`. -/
def crossE (x v : Fit.E3) : Fit.E3 := WithLp.toLp 2 (WithLp.ofLp x ⨯₃ WithLp.ofLp v)

lemma norm_crossE_le (x : Sph) (v : Fit.E3) : ‖crossE x v‖ ≤ ‖v‖ := by
  rw [norm_eq_sqrt_dotE, norm_eq_sqrt_dotE]
  apply Real.sqrt_le_sqrt
  unfold crossE dotE
  rw [cross_dot_cross]
  have hx := ofLp_dot_self x
  rw [hx, one_mul, dotProduct_comm (WithLp.ofLp v) (WithLp.ofLp (x : Fit.E3))]
  nlinarith [sq_nonneg (WithLp.ofLp (x : Fit.E3) ⬝ᵥ WithLp.ofLp v)]

/-- The rotation `b ↦ x × b` of sky fields. -/
def rotFun (b : Fld) (x : Sph) : Fit.E3 := crossE x (b x)

lemma continuous_rotFun (b : Fld) : Continuous (rotFun b) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_cross
    ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    ((PiLp.continuous_ofLp 2 _).comp b.continuous))

/-- The rotation `J b = x × b`, an isometry of the tangent fields. -/
def rotOp : Fld →L[ℝ] Fld :=
  LinearMap.mkContinuous
    { toFun := fun b => ⟨rotFun b, continuous_rotFun b⟩
      map_add' := fun b c => by
        ext1 x
        show crossE x (b x + c x) = crossE x (b x) + crossE x (c x)
        unfold crossE; simp [map_add]
      map_smul' := fun r b => by
        ext1 x
        show crossE x (r • b x) = r • crossE x (b x)
        unfold crossE; simp [map_smul] } 1
    fun b => (ContinuousMap.norm_le _ (by positivity)).2 fun x => by
      show ‖crossE x (b x)‖ ≤ 1 * ‖b‖
      rw [one_mul]; exact (norm_crossE_le x (b x)).trans (b.norm_coe_le_norm x)

lemma rotOp_apply (b : Fld) (x : Sph) : rotOp b x = crossE x (b x) := rfl

/-- **The tangent Hodge operator** `H(f, g) = G f + x × G g`. -/
def hodgeOp : SF × SF →L[ℝ] Fld :=
  greenOp.comp (ContinuousLinearMap.fst ℝ SF SF) +
    rotOp.comp (greenOp.comp (ContinuousLinearMap.snd ℝ SF SF))

lemma hodgeOp_apply (f g : SF) (x : Sph) :
    hodgeOp (f, g) x = greenOp f x + crossE x (greenOp g x) := rfl

/-- **The Hodge operator is compact.** -/
theorem hodgeOp_isCompact : IsCompactOperator hodgeOp :=
  (greenOp_isCompact.comp_clm _).add ((greenOp_isCompact.comp_clm _).clm_comp rotOp)

/-- **The Hodge operator is tangent.** -/
theorem hodgeOp_tangent (f g : SF) (x : Sph) : dotE (hodgeOp (f, g) x) x = 0 := by
  rw [hodgeOp_apply]
  have h1 := greenOp_tangent f x
  have h2 : dotE (crossE x (greenOp g x)) x = 0 := by
    unfold crossE dotE
    rw [dotProduct_comm]
    exact dot_self_cross _ _
  unfold dotE at *
  rw [WithLp.ofLp_add, add_dotProduct, h1, h2, add_zero]

/-- The ambient extension `B_v - ½ x × w` of `H(v·y, w·y)`. -/
def hodgeAmb (v w : V3) (x : V3) : V3 := greenAmb v x - (1 / 2 : ℝ) • (x ⨯₃ w)

lemma cross_greenAmb (w x : V3) : x ⨯₃ greenAmb w x = -((1 / 2 : ℝ) • (x ⨯₃ w)) := by
  simp [greenAmb, tanProj, map_smul, cross_self, smul_sub]

theorem hodgeOp_linF (v w : V3) (x : Sph) :
    hodgeOp (linF v, linF w) x = WithLp.toLp 2 (hodgeAmb v w (WithLp.ofLp (x : Fit.E3))) := by
  rw [hodgeOp_apply, greenOp_linF_eq_amb, greenOp_linF_eq_amb]
  apply ofLp_inj; intro i
  simp only [crossE, WithLp.ofLp_add, cross_greenAmb, hodgeAmb]
  simp [sub_eq_add_neg]

/-- The derivative of `x ↦ x × w`. -/
def crossL (w : V3) : V3 →L[ℝ] V3 :=
  LinearMap.toContinuousLinearMap ⟨⟨fun x => x ⨯₃ w, fun x y => LinearMap.map_add₂ crossProduct x y w⟩,
    fun c x => LinearMap.map_smul₂ crossProduct c x w⟩

lemma fderiv_hodgeAmb (v w x u : V3) :
    fderiv ℝ (hodgeAmb v w) x u = fderiv ℝ (greenAmb v) x u - (1 / 2 : ℝ) • (u ⨯₃ w) := by
  have h : HasFDerivAt (fun x => greenAmb v x - (1 / 2 : ℝ) • crossL w x)
      (fderiv ℝ (greenAmb v) x - (1 / 2 : ℝ) • crossL w) x :=
    (hasFDerivAt_greenAmb v x).differentiableAt.hasFDerivAt.sub
      ((crossL w).hasFDerivAt.const_smul (1 / 2 : ℝ))
  have e : hodgeAmb v w = fun x => greenAmb v x - (1 / 2 : ℝ) • crossL w x := rfl
  rw [e, h.fderiv]
  rfl

lemma triple_frame_w (w : V3) (θ φ : ℝ) : triple (eθ θ φ) (eφ θ φ) w = w ⬝ᵥ nVec θ φ := by
  rw [← eθ_cross_eφ]
  simp only [triple_apply, dot3, cross_apply]
  simp
  ring

/-- **`div_S H = v·n` and `curl_S H = w·n` on `ℓ = 1`**: the Hodge operator inverts
`(div_S, curl_S)` on the linear harmonics. -/
theorem divS_curlS_hodgeAmb (v w : V3) (θ φ : ℝ) :
    divS (hodgeAmb v w) θ φ = v ⬝ᵥ nVec θ φ ∧ curlS (hodgeAmb v w) θ φ = w ⬝ᵥ nVec θ φ := by
  have hd : divS (greenAmb v) θ φ = v ⬝ᵥ nVec θ φ := divS_greenAmb v θ φ
  have hc : curlS (greenAmb v) θ φ = 0 := curlS_greenAmb v θ φ
  unfold divS curlS at *
  simp only [fderiv_hodgeAmb, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have h1 : (eθ θ φ ⨯₃ w) ⬝ᵥ eθ θ φ = 0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have h2 : (eφ θ φ ⨯₃ w) ⬝ᵥ eφ θ φ = 0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have h3 : (eθ θ φ ⨯₃ w) ⬝ᵥ eφ θ φ = -(w ⬝ᵥ nVec θ φ) := by
    rw [dotProduct_comm, ← triple_frame_w]
    show triple (eφ θ φ) (eθ θ φ) w = _
    rw [triple_swap12]
  have h4 : (eφ θ φ ⨯₃ w) ⬝ᵥ eθ θ φ = w ⬝ᵥ nVec θ φ := by
    rw [dotProduct_comm, ← triple_frame_w]; rfl
  rw [h1, h2, h3, h4]
  constructor <;> linarith

theorem contDiff_hodgeAmb (v w : V3) : ContDiff ℝ ⊤ (hodgeAmb v w) :=
  (contDiff_greenAmb v).sub ((crossL w).contDiff.const_smul _)

theorem hodgeAmb_tangent (v w x : V3) (hx : x ⬝ᵥ x = 1) : hodgeAmb v w x ⬝ᵥ x = 0 := by
  unfold hodgeAmb
  rw [sub_dotProduct, greenAmb_tangent v x hx, smul_dotProduct, dotProduct_comm,
    dot_self_cross, smul_zero, sub_zero]

open NullPenrose.Schwarzschild NullPenrose.DelayAndDegree NullPenrose.Theorem12Fit

/-! ## 9. Tangent fixed-point witnesses of `thm:fit` -/

/-- **The `t = 0` source is quadratic in the impact** (`lem:degree`): for `3ū/4 < a ≤ 5ū/4` and
`‖b‖ ≤ ū/4`, `‖𝒮_0(a, b)‖ ≤ (272/(3ū²)) ‖b‖² (5ū/2)`. -/
theorem Sc_zero_le (X : FitData) {a : ℝ} {b : Fld} (ha3 : 3 * X.ub / 4 < a)
    (ha5 : a ≤ 5 * X.ub / 4) (hb1 : ‖b‖ ≤ X.ub / 4) :
    ‖X.Sc (0, a, b)‖ ≤ 272 / (3 * X.ub ^ 2) * ‖b‖ ^ 2 * (5 * X.ub / 2) := by
  have hub := X.hub
  have ha0 : 0 < a := by linarith
  have haC : X.aC a = a := X.aC_eq (by linarith)
  set B := ‖b‖ with hBdef
  have hB0 : 0 ≤ B := norm_nonneg _
  have hd : ∀ x, X.dC a (b x) ≤ B := fun x =>
    (X.dC_le_norm a (b x)).trans (b.norm_coe_le_norm x)
  have hda : ∀ x, X.dC a (b x) ≤ a := fun x => by linarith [hd x]
  have hS : ∀ x, Subcrit a (X.dC a (b x)) := fun x => by
    have := X.subcrit_clamp a (b x); rwa [haC] at this
  set T₀ := 1 + (X.ub - a) / (2 * a) with hT₀
  set Cτ := 272 / (3 * X.ub ^ 2)
  have hτ : ∀ x, 0 ≤ X.Tpt ((0, a, b), x) - T₀ ∧
      X.Tpt ((0, a, b), x) - T₀ ≤ Cτ * B ^ 2 := fun x => by
    unfold FitData.Tpt FitData.TK FitData.ut
    simp only [zero_mul, add_zero, haC]
    have h := T0plus_sub_le (hS x) (hda x) hub.le
    rw [T0plus_zero, roundT_eq ha0] at h
    refine ⟨h.1, h.2.trans ?_⟩
    have hdd : X.dC a (b x) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (X.dC_nonneg a (b x)) (hd x) 2
    have hk : 39 / a ^ 2 + 9 * X.ub / a ^ 3 ≤ Cτ := by
      have e1 : 39 / a ^ 2 ≤ 39 / (3 * X.ub / 4) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) ha3.le 2)
      have e2 : 9 * X.ub / a ^ 3 ≤ 9 * X.ub / (3 * X.ub / 4) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) ha3.le 3)
      have e3 : 39 / (3 * X.ub / 4) ^ 2 + 9 * X.ub / (3 * X.ub / 4) ^ 3 = Cτ := by
        simp only [Cτ]; field_simp; ring
      linarith
    calc X.dC a (b x) ^ 2 * (39 / a ^ 2 + 9 * X.ub / a ^ 3) ≤ B ^ 2 * Cτ :=
          mul_le_mul hdd hk (by positivity) (by positivity)
      _ = Cτ * B ^ 2 := mul_comm _ _
  have hζ : 0 ≤ X.zeta (0, a, b) - (T₀ - 1) ∧ X.zeta (0, a, b) - (T₀ - 1) ≤ Cτ * B ^ 2 := by
    have hpos := X.avg_ILc_pos (0, a, b)
    have hm := X.zeta_mul (0, a, b)
    have hsplit : X.QTc (0, a, b) = (T₀ - 1) • X.ILc (0, a, b) +
        (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) := by abel
    have hτL : ∀ x, 0 ≤ (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) x ∧
        (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) x ≤ (Cτ * B ^ 2) * X.ILc (0, a, b) x :=
      fun x => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        FitData.QTc_apply, FitData.ILc_apply, FitData.QTpt, FitData.ILpt]
      have hL := X.Lpt_pos ((0, a, b), x)
      have e : (X.Tpt ((0, a, b), x) - 1) / X.Lpt ((0, a, b), x) -
          (T₀ - 1) * (1 / X.Lpt ((0, a, b), x)) =
          (X.Tpt ((0, a, b), x) - T₀) * (1 / X.Lpt ((0, a, b), x)) := by field_simp; ring
      rw [e]
      have hp : 0 < 1 / X.Lpt ((0, a, b), x) := one_div_pos.2 hL
      exact ⟨mul_nonneg (hτ x).1 hp.le, mul_le_mul_of_nonneg_right (hτ x).2 hp.le⟩
    have hA1 : 0 ≤ avg (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) :=
      le_avg_of_le fun x => (hτL x).1
    have hA2 : avg (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) ≤
        (Cτ * B ^ 2) * avg (X.ILc (0, a, b)) := by
      rw [← avg_smul]
      exact avg_mono fun x => by
        rw [ContinuousMap.smul_apply, smul_eq_mul]; exact (hτL x).2
    have hQ : avg (X.QTc (0, a, b)) = (T₀ - 1) * avg (X.ILc (0, a, b)) +
        avg (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) := by
      conv_lhs => rw [hsplit]
      rw [avg_add, avg_smul]
    have key : (X.zeta (0, a, b) - (T₀ - 1)) * avg (X.ILc (0, a, b)) =
        avg (X.QTc (0, a, b) - (T₀ - 1) • X.ILc (0, a, b)) := by
      rw [sub_mul, hm, hQ]; ring
    constructor
    · by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg hpos
      linarith
    · by_contra hneg
      push Not at hneg
      have := mul_lt_mul_of_pos_right hneg hpos
      linarith
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  rw [Real.norm_eq_abs, FitData.Sc_apply]
  unfold FitData.Spt
  have hL := X.Lpt_pos ((0, a, b), x)
  have hinv : 1 / X.Lpt ((0, a, b), x) ≤ 5 * X.ub / 2 := by
    have := X.inv_LK_le a (b x)
    rw [haC] at this
    unfold FitData.Lpt
    linarith
  have e : 1 + X.zeta (0, a, b) - X.Tpt ((0, a, b), x) =
      (X.zeta (0, a, b) - (T₀ - 1)) - (X.Tpt ((0, a, b), x) - T₀) := by ring
  rw [e, abs_div, abs_of_pos hL, div_eq_mul_one_div]
  have hab : |(X.zeta (0, a, b) - (T₀ - 1)) - (X.Tpt ((0, a, b), x) - T₀)| ≤ Cτ * B ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hζ.1, hζ.2, (hτ x).1, (hτ x).2]
  exact mul_le_mul hab hinv (by positivity) (by positivity)

/-- The smallness threshold `ε_*` for `‖G‖`. -/
def epsSmall (X : FitData) : ℝ :=
  min (κsOf X * X.ub / (2 * (msOf X + 1))) (min (X.ub / (8 * (msOf X + 1))) (1 / 400))

lemma epsSmall_pos (X : FitData) : 0 < epsSmall X := by
  have := κsOf_pos X; have := X.hub; have := (msOf_spec X).1
  unfold epsSmall
  exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))

lemma epsSmall_le1 (X : FitData) : epsSmall X ≤ κsOf X * X.ub / (2 * (msOf X + 1)) :=
  min_le_left _ _

lemma epsSmall_le2 (X : FitData) : epsSmall X ≤ X.ub / (8 * (msOf X + 1)) :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma epsSmall_le3 (X : FitData) : epsSmall X ≤ 1 / 400 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- **`FitApriori` for every compact `G` of norm at most `ε_*`**, whenever `2ū ≤ A_*`: a fixed
point has `|b| ≤ ‖G‖ 2M_S ≤ κ_* ū`, hence `a ≤ 2ū ≤ A_*` as in `perturbedApriori`; at `t = 0`
the source is quadratic in `b` (`Sc_zero_le`), so `‖b‖ ≤ ‖b‖/2` and the seed is unique. -/
def smallApriori (X : FitData) (G : SF →L[ℝ] Fld) (hG : ‖G‖ ≤ epsSmall X)
    (hA2 : 2 * X.ub ≤ X.A) : FitApriori X G where
  κs := κsOf X
  hκs0 := (κsOf_pos X).le
  hκs := κsOf_lt X
  upper := fun t ht p hp hfix => by
    have hub := X.hub
    have ha := X.ub_le_of_fixed hp hfix
    have ha0 : 0 < p.1 := by linarith
    have hS := (msOf_spec X).2 _ (X.mem_ParBox ht hp)
    have hMS := (msOf_spec X).1
    have hκ := κsOf_pos X
    have he := epsSmall_pos X
    have hb : p.2 = G ((2 : ℝ) • X.Sc (t, p.1, p.2)) := (congrArg Prod.snd hfix).symm
    have key : epsSmall X * (2 * msOf X) ≤ κsOf X * X.ub := by
      have h1 := epsSmall_le1 X
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    have hnorm : ‖p.2‖ ≤ κsOf X * p.1 := by
      rw [hb]
      calc ‖G ((2 : ℝ) • X.Sc (t, p.1, p.2))‖ ≤ ‖G‖ * ‖(2 : ℝ) • X.Sc (t, p.1, p.2)‖ :=
            G.le_opNorm _
        _ ≤ epsSmall X * (2 * msOf X) := by
            rw [norm_smul, Real.norm_two]
            exact mul_le_mul hG (by linarith) (by positivity) he.le
        _ ≤ κsOf X * X.ub := key
        _ ≤ κsOf X * p.1 := by gcongr
    have h1 := congrArg Prod.fst hfix
    simp only [FitData.Hom] at h1
    have hc : avg (X.Cc (t, p.1, p.2)) = X.ub := by linarith
    have hp' : (p.1, p.2) ∈ closure X.O := hp
    have hlow : ∀ x, p.1 / 2 ≤ X.Cc (t, p.1, p.2) x := fun x => by
      rw [FitData.Cc_apply]
      unfold FitData.cpt FitData.cK
      rw [(X.clamp_eq hp' x).1, (X.clamp_eq hp' x).2]
      have hd0 := norm_nonneg (p.2 x)
      have hd2 : ‖p.2 x‖ ≤ p.1 / 2 := ((p.2.norm_coe_le_norm x).trans hnorm).trans
        (by nlinarith [κsOf_le X])
      have hq := (X.subcrit_of_closure hp' x).delay_quadratic (by linarith)
      have : 2 * ‖p.2 x‖ ^ 2 / p.1 ≤ p.1 / 2 := by
        rw [div_le_iff₀ ha0]
        nlinarith [mul_le_mul hd2 hd2 hd0 (by linarith)]
      linarith
    have := le_avg_of_le hlow
    exact ⟨by linarith, hnorm⟩
  uniq := fun p hp hfix => by
    have hub := X.hub
    have hcl : p ∈ closure X.O := subset_closure hp
    have ha := X.ub_le_of_fixed hcl hfix
    have hMS := (msOf_spec X).1
    have hS := (msOf_spec X).2 _ (X.mem_ParBox ⟨le_rfl, zero_le_one⟩ hcl)
    have he := epsSmall_pos X
    have hb : p.2 = G ((2 : ℝ) • X.Sc (0, p.1, p.2)) := (congrArg Prod.snd hfix).symm
    have hGS : ∀ f : SF, ‖G f‖ ≤ epsSmall X * ‖f‖ := fun f =>
      (G.le_opNorm f).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
    have hB1 : ‖p.2‖ ≤ X.ub / 4 := by
      rw [hb]
      refine (hGS _).trans ?_
      rw [norm_smul, Real.norm_two]
      have h2 := epsSmall_le2 X
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    have h1 := congrArg Prod.fst hfix
    simp only [FitData.Hom] at h1
    have hc : avg (X.Cc (0, p.1, p.2)) = X.ub := by linarith
    have hp' : (p.1, p.2) ∈ closure X.O := hcl
    have hlow : ∀ x, p.1 - X.ub / 8 ≤ X.Cc (0, p.1, p.2) x := fun x => by
      rw [FitData.Cc_apply]
      unfold FitData.cpt FitData.cK
      rw [(X.clamp_eq hp' x).1, (X.clamp_eq hp' x).2]
      have hd0 := norm_nonneg (p.2 x)
      have hd : ‖p.2 x‖ ≤ X.ub / 4 := (p.2.norm_coe_le_norm x).trans hB1
      have hq := (X.subcrit_of_closure hp' x).delay_quadratic (by linarith)
      have : 2 * ‖p.2 x‖ ^ 2 / p.1 ≤ X.ub / 8 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul hd hd hd0 (by linarith)]
      linarith
    have := le_avg_of_le hlow
    have ha5 : p.1 ≤ 5 * X.ub / 4 := by linarith
    have hSq := Sc_zero_le X (by linarith : 3 * X.ub / 4 < p.1) ha5 hB1
    set B := ‖p.2‖ with hBd
    have hB0 : 0 ≤ B := norm_nonneg _
    have hCt : 272 / (3 * X.ub ^ 2) * B ^ 2 * (5 * X.ub / 2) = 680 / (3 * X.ub) * B * B := by
      field_simp; ring
    have hk : 680 / (3 * X.ub) * B ≤ 57 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hk0 : 0 ≤ 680 / (3 * X.ub) * B := by positivity
    have hB : B ≤ B / 2 := by
      calc B = ‖G ((2 : ℝ) • X.Sc (0, p.1, p.2))‖ := by rw [hBd, ← hb]
        _ ≤ epsSmall X * ‖(2 : ℝ) • X.Sc (0, p.1, p.2)‖ := hGS _
        _ = epsSmall X * (2 * ‖X.Sc (0, p.1, p.2)‖) := by rw [norm_smul, Real.norm_two]
        _ ≤ epsSmall X * (2 * (680 / (3 * X.ub) * B * B)) := by
            rw [← hCt]; gcongr
        _ ≤ 1 / 400 * (2 * (57 * B)) :=
            mul_le_mul (epsSmall_le3 X) (by nlinarith [mul_le_mul_of_nonneg_right hk hB0])
              (by positivity) (by norm_num)
        _ ≤ B / 2 := by linarith
    have hb0 : p.2 = 0 := norm_eq_zero.1 (by linarith)
    have hp0 : (p.1, (0 : Fld)) ∈ closure X.O := by rw [← hb0]; exact hcl
    have hfix0 : X.Hom G 0 (p.1, 0) = (p.1, 0) := by rw [← hb0]; exact hfix
    exact Prod.ext (fst_eq_of_fixed_zero X hp0 hfix0) hb0

/-! ### The zonal `ℓ = 1` Green projection -/

lemma abs_coord_le (x : Sph) (i : Fin 3) : |WithLp.ofLp (x : Fit.E3) i| ≤ 1 := by
  have h := ofLp_dot_self x
  rw [dot3] at h
  rw [abs_le_one_iff_mul_self_le_one]
  fin_cases i
  · show WithLp.ofLp (x : Fit.E3) 0 * WithLp.ofLp (x : Fit.E3) 0 ≤ 1
    nlinarith [mul_self_nonneg (WithLp.ofLp (x : Fit.E3) 1),
      mul_self_nonneg (WithLp.ofLp (x : Fit.E3) 2)]
  · show WithLp.ofLp (x : Fit.E3) 1 * WithLp.ofLp (x : Fit.E3) 1 ≤ 1
    nlinarith [mul_self_nonneg (WithLp.ofLp (x : Fit.E3) 0),
      mul_self_nonneg (WithLp.ofLp (x : Fit.E3) 2)]
  · show WithLp.ofLp (x : Fit.E3) 2 * WithLp.ofLp (x : Fit.E3) 2 ≤ 1
    nlinarith [mul_self_nonneg (WithLp.ofLp (x : Fit.E3) 0),
      mul_self_nonneg (WithLp.ofLp (x : Fit.E3) 1)]

lemma linF_e3v_apply (y : Sph) : linF e3v y = WithLp.ofLp (y : Fit.E3) 2 := by
  rw [linF_apply, e3v, dot3]; simp

lemma x3_eq_linF : x3 = linF e3v := by
  ext y; rw [linF_e3v_apply]; rfl

lemma norm_linF_e3v_le : ‖linF e3v‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).2 fun y => by
    rw [linF_e3v_apply, Real.norm_eq_abs]; exact abs_coord_le y 2

/-- `⟨x₃²⟩ = 1/3`. -/
lemma avg_x3_sq : avg (x3 * x3) = 1 / 3 := by
  unfold avg
  have e : (fun ω => (x3 * x3) (skyPt ω)) = fun ω => (fun θ => cos θ ^ 2) ω.1 := by
    funext ω; simp only [ContinuousMap.mul_apply, x3_skyPt]; ring
  rw [e, integral_skyProb_θ (g := fun θ => cos θ ^ 2) (by fun_prop),
    Theorem12Fit.integral_sin_mul_cos_sq]
  norm_num

/-- **The zonal Green projection** `G₁ f = 3⟨x₃ f⟩ G(x₃) = -(3/2)⟨x₃ f⟩(e₃ - x₃ x)`. -/
def zonalG : SF →L[ℝ] Fld := rankOne x3 ((3 : ℝ) • greenOp (linF e3v))

lemma zonalG_apply (f : SF) (x : Sph) :
    zonalG f x = (3 * avg (x3 * f)) • greenOp (linF e3v) x := by
  rw [zonalG, rankOne_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_smul,
    mul_comm]

/-- `G₁ f(x) = -(3/2)⟨x₃ f⟩(e₃ - x₃ x)`. -/
theorem zonalG_formula (f : SF) (x : Sph) :
    WithLp.ofLp (zonalG f x) = (-(3 / 2 : ℝ) * avg (x3 * f)) • tanProj e3v (WithLp.ofLp (x : Fit.E3)) := by
  rw [zonalG_apply, WithLp.ofLp_smul, greenOp_linF, smul_smul]
  congr 1; ring

theorem zonalG_tangent (f : SF) (x : Sph) : dotE (zonalG f x) x = 0 := by
  rw [zonalG_apply, dotE_smul_left, greenOp_tangent, mul_zero]

theorem zonalG_isCompact : IsCompactOperator zonalG := isCompactOperator_rankOne _ _

/-- **`G₁` inverts `div_S` on `span{x₃}`**: `G₁(c x₃) = G(c x₃)`, the trace of the curl-free field
`B_{c e₃}` with `div_S B_{c e₃} = c x₃`. -/
theorem zonalG_x3 (c : ℝ) : zonalG (c • x3) = greenOp (c • x3) := by
  ext1 x
  rw [zonalG_apply, mul_smul_comm, avg_smul, avg_x3_sq, map_smul, ContinuousMap.smul_apply,
    x3_eq_linF]
  congr 1; ring

lemma greenAmb_smul (c : ℝ) (w x : V3) : greenAmb (c • w) x = c • greenAmb w x := by
  simp only [greenAmb, tanProj, smul_dotProduct, smul_eq_mul, mul_smul, smul_sub]
  module

theorem norm_zonalG_le : ‖zonalG‖ ≤ 12 := by
  have hx3 : ‖x3‖ ≤ 1 := by rw [x3_eq_linF]; exact norm_linF_e3v_le
  have h2 : ‖greenOp (linF e3v)‖ ≤ 4 := by
    have h := greenOp.le_opNorm (linF e3v)
    have h3 := norm_greenOp_le
    have h4 := norm_linF_e3v_le
    have h5 := norm_nonneg (linF e3v)
    nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
  have h1 : |avg (x3 * f)| ≤ ‖f‖ := by
    refine (abs_avg_le _).trans ((norm_mul_le _ _).trans ?_)
    nlinarith [norm_nonneg f, norm_nonneg x3]
  have e : ‖zonalG f‖ = |avg (x3 * f)| * (3 * ‖greenOp (linF e3v)‖) := by
    rw [zonalG, rankOne_apply, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg
      (by norm_num : (0:ℝ) ≤ 3)]
  rw [e]
  have h6 := abs_nonneg (avg (x3 * f))
  have h7 := norm_nonneg (greenOp (linF e3v))
  nlinarith

/-- The equator point `(1, 0, 0)`. -/
def equator : Sph := skyPt (π / 2, 0)

theorem greenOp_linF_e3v_ne_zero : greenOp (linF e3v) ≠ 0 := by
  intro h
  have h1 := congrArg (fun g : Fld => WithLp.ofLp (g equator) 2) h
  simp only [ContinuousMap.zero_apply] at h1
  rw [greenOp_linF] at h1
  simp [equator, ofLp_skyPt, tanProj, e3v, nVec] at h1

/-! ### The perturbed datum `u = 1 + x₃/2` -/

/-- The `t = 1` source at the seed: `𝒮_1(1, 0) = -x₃/(4L(1, 0))`. -/
theorem perturbed_Sc (x : Sph) :
    perturbedDatum.toFitData.Sc (1, 1, 0) x = -(1 / (4 * Lker 1 0)) * x3 x := by
  set X := perturbedDatum.toFitData
  have hub : X.ub = 1 := perturbed_ub
  have haC : X.aC 1 = 1 := X.aC_eq (by rw [hub]; norm_num)
  have hdC : X.dC 1 0 = 0 := by
    unfold FitData.dC; rw [norm_zero, haC, min_eq_left (by have := X.hκ0; positivity)]
  have hT : ∀ x, X.Tpt ((1, 1, 0), x) = 1 + (X.u x - 1) / 2 := fun x => by
    unfold FitData.Tpt FitData.TK
    rw [ut_one, ContinuousMap.zero_apply, haC, hdC, T0plus_zero, roundT_eq one_pos]
    ring
  have hL : ∀ x, X.Lpt ((1, 1, 0), x) = Lker 1 0 := fun x => by
    unfold FitData.Lpt FitData.LK
    rw [ContinuousMap.zero_apply, haC, hdC]
  have hL0 : 0 < Lker 1 0 := by
    have := X.Lpt_pos ((1, 1, 0), skyPt (0, 0)); rwa [hL] at this
  have hQT : X.QTc (1, 1, 0) = (1 / (2 * Lker 1 0)) • (X.u - ContinuousMap.const Sph 1) := by
    ext x
    rw [FitData.QTc_apply]; unfold FitData.QTpt; rw [hT, hL]
    simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply,
      smul_eq_mul]
    field_simp
    ring
  have hIL : X.ILc (1, 1, 0) = ContinuousMap.const Sph (1 / Lker 1 0) := by
    ext x; rw [FitData.ILc_apply]; unfold FitData.ILpt; rw [hL]; rfl
  have hζ : X.zeta (1, 1, 0) = 0 := by
    unfold FitData.zeta
    rw [hQT, hIL, avg_smul, avg_sub, avg_const, avg_const, X.havg, hub]
    simp
  have hu : X.u x = 1 + x3 x / 2 := rfl
  rw [FitData.Sc_apply]; unfold FitData.Spt; rw [hT, hL, hζ, hu]
  field_simp
  ring

lemma perturbed_two_Sc :
    (2 : ℝ) • perturbedDatum.toFitData.Sc (1, 1, 0) = (-(1 / (2 * Lker 1 0))) • linF e3v := by
  ext x
  rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, perturbed_Sc, ← x3_eq_linF,
    smul_eq_mul, smul_eq_mul]
  have hL0 : 0 < Lker 1 0 := (⟨one_pos, le_rfl, dc_pos one_pos⟩ : Subcrit 1 0).Lker_pos
  field_simp
  ring

lemma perturbed_avg :
    avg (x3 * ((2 : ℝ) • perturbedDatum.toFitData.Sc (1, 1, 0))) = -(1 / (6 * Lker 1 0)) := by
  have h2 := congrArg Prod.snd perturbed_Hom_one_seed
  simp only [FitData.Hom, Gpert, rankOne_apply] at h2
  exact smul_left_injective ℝ (Vof_ne_zero _ _) h2

lemma perturbed_hA2 : 2 * perturbedDatum.toFitData.ub ≤ perturbedDatum.toFitData.A := by
  rw [perturbed_ub]; show (2 : ℝ) * 1 ≤ 2; norm_num

/-- If `b = 0` at a fixed point of `𝓕_1` for the perturbed datum, then `G(2𝒮_1(1, 0)) = 0`. -/
lemma perturbed_seed_of_zero {G : SF →L[ℝ] Fld} {a : ℝ}
    (hp : (a, (0 : Fld)) ∈ perturbedDatum.toFitData.O)
    (hfix : perturbedDatum.toFitData.Hom G 1 (a, 0) = (a, 0)) :
    G ((2 : ℝ) • perturbedDatum.toFitData.Sc (1, 1, 0)) = 0 := by
  have ha : a = 1 := by
    rw [← perturbed_ub]; exact fst_eq_of_fixed_zero _ (subset_closure hp) hfix
  subst ha
  exact congrArg Prod.snd hfix

/-- The tangent zonal witness operator `ε_*/12 · G₁`. -/
def zonalWG : SF →L[ℝ] Fld := (epsSmall perturbedDatum.toFitData / 12) • zonalG

lemma norm_zonalWG_le : ‖zonalWG‖ ≤ epsSmall perturbedDatum.toFitData := by
  have he := epsSmall_pos perturbedDatum.toFitData
  rw [zonalWG, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc epsSmall perturbedDatum.toFitData / 12 * ‖zonalG‖
      ≤ epsSmall perturbedDatum.toFitData / 12 * 12 := by gcongr; exact norm_zonalG_le
    _ = epsSmall perturbedDatum.toFitData := by ring

/-- **A genuinely tangent, smooth, nonzero fixed point of `thm:fit`** (closes the non-tangent
rank-one witness): for `u = 1 + x₃/2` and the compact tangent zonal Green projection
`G = (ε_*/12) G₁`, `thm_fit` gives `(a, b) ∈ 𝒪_*` with `𝓕_1(a, b) = (a, b)`, `b ≠ 0`, `b`
tangent to `𝕊²`, and `b` the trace of the `C^∞` tangent field `B_{c e₃} = -(c/2)(e₃ - x₃ x)`,
`c ≠ 0`, with `div_S B = c x₃` and `curl_S B = 0`. -/
theorem tangentWitness_thm_fit :
    ∃ a : ℝ, ∃ b : Fld, (a, b) ∈ perturbedDatum.toFitData.O ∧
      perturbedDatum.toFitData.Hom zonalWG 1 (a, b) = (a, b) ∧ b ≠ 0 ∧
      (∀ x : Sph, dotE (b x) x = 0) ∧
      ∃ c : ℝ, c ≠ 0 ∧
        (∀ x : Sph, b x = WithLp.toLp 2 (greenAmb (c • e3v) (WithLp.ofLp (x : Fit.E3)))) ∧
        ContDiff ℝ ⊤ (greenAmb (c • e3v)) ∧
        (∀ v : V3, v ⬝ᵥ v = 1 → greenAmb (c • e3v) v ⬝ᵥ v = 0) ∧
        (∀ θ φ : ℝ, divS (greenAmb (c • e3v)) θ φ = c * cos θ) ∧
        ∀ θ φ : ℝ, curlS (greenAmb (c • e3v)) θ φ = 0 := by
  set X := perturbedDatum.toFitData
  set ε := epsSmall X
  have he : 0 < ε := epsSmall_pos X
  have hK : IsCompactOperator zonalWG := by
    have e : (⇑zonalWG : SF → Fld) = (epsSmall perturbedDatum.toFitData / 12) • ⇑zonalG := rfl
    rw [e]; exact zonalG_isCompact.smul _
  obtain ⟨a, b, hp, hfix⟩ := thm_fit X (G := zonalWG) hK
    (smallApriori X zonalWG norm_zonalWG_le perturbed_hA2)
  have hb : b = zonalWG ((2 : ℝ) • X.Sc (1, a, b)) := (congrArg Prod.snd hfix).symm
  set c := ε / 12 * (3 * avg (x3 * ((2 : ℝ) • X.Sc (1, a, b))))
  have hbx : ∀ x : Sph, b x = c • greenOp (linF e3v) x := fun x => by
    rw [hb, zonalWG, smul_apply, ContinuousMap.smul_apply, zonalG_apply,
      smul_smul]
  have hbne : b ≠ 0 := by
    intro hb0
    subst hb0
    have h0 := perturbed_seed_of_zero hp hfix
    rw [zonalWG, smul_apply] at h0
    have h1 : zonalG ((2 : ℝ) • X.Sc (1, 1, 0)) =
        (3 * -(1 / (6 * Lker 1 0))) • greenOp (linF e3v) := by
      ext1 x; rw [zonalG_apply, perturbed_avg, ContinuousMap.smul_apply]
    rw [h1, smul_smul] at h0
    have hL0 : 0 < Lker 1 0 := (⟨one_pos, le_rfl, dc_pos one_pos⟩ : Subcrit 1 0).Lker_pos
    refine smul_ne_zero ?_ greenOp_linF_e3v_ne_zero h0
    have : ε / 12 * (3 * -(1 / (6 * Lker 1 0))) < 0 := by
      have : 0 < 1 / (6 * Lker 1 0) := by positivity
      nlinarith
    exact this.ne
  have hc : c ≠ 0 := by
    intro hc0
    apply hbne
    ext1 x
    rw [hbx, hc0, zero_smul, ContinuousMap.zero_apply]
  refine ⟨a, b, hp, hfix, hbne, fun x => ?_, c, hc, fun x => ?_, contDiff_greenAmb _,
    fun v hv => greenAmb_tangent _ v hv, fun θ φ => ?_, fun θ φ => curlS_greenAmb _ θ φ⟩
  · rw [hbx, dotE_smul_left, greenOp_tangent, mul_zero]
  · rw [hbx, greenOp_linF_eq_amb, greenAmb_smul]
    apply ofLp_inj; intro i; rfl
  · rw [divS_greenAmb, dot_nVec]
    simp [e3v]

/-- The witness operator `ε_*/4 · G` built from the full Green operator. -/
def greenWG : SF →L[ℝ] Fld := (epsSmall perturbedDatum.toFitData / 4) • greenOp

lemma norm_greenWG_le : ‖greenWG‖ ≤ epsSmall perturbedDatum.toFitData := by
  have he := epsSmall_pos perturbedDatum.toFitData
  rw [greenWG, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc epsSmall perturbedDatum.toFitData / 4 * ‖greenOp‖
      ≤ epsSmall perturbedDatum.toFitData / 4 * 4 := by gcongr; exact norm_greenOp_le
    _ = epsSmall perturbedDatum.toFitData := by ring

/-- **`thm:fit` with the concrete compact tangent Green operator** (no compact `G` postulated):
for `u = 1 + x₃/2` and `G = (ε_*/4) ∂₊⁻¹`, `thm_fit` gives a fixed point `(a, b) ∈ 𝒪_*` with
`b ≠ 0` tangent to `𝕊²` at every point. -/
theorem greenWitness_thm_fit :
    ∃ a : ℝ, ∃ b : Fld, (a, b) ∈ perturbedDatum.toFitData.O ∧
      perturbedDatum.toFitData.Hom greenWG 1 (a, b) = (a, b) ∧ b ≠ 0 ∧
      ∀ x : Sph, dotE (b x) x = 0 := by
  set X := perturbedDatum.toFitData
  have he : 0 < epsSmall X := epsSmall_pos X
  have hK : IsCompactOperator greenWG := by
    have e : (⇑greenWG : SF → Fld) = (epsSmall perturbedDatum.toFitData / 4) • ⇑greenOp := rfl
    rw [e]; exact greenOp_isCompact.smul _
  obtain ⟨a, b, hp, hfix⟩ := thm_fit X (G := greenWG) hK
    (smallApriori X greenWG norm_greenWG_le perturbed_hA2)
  have hb : b = greenWG ((2 : ℝ) • X.Sc (1, a, b)) := (congrArg Prod.snd hfix).symm
  refine ⟨a, b, hp, hfix, fun hb0 => ?_, fun x => ?_⟩
  · subst hb0
    have h0 := perturbed_seed_of_zero hp hfix
    rw [greenWG, smul_apply, perturbed_two_Sc, map_smul, smul_smul] at h0
    have hL0 : 0 < Lker 1 0 := (⟨one_pos, le_rfl, dc_pos one_pos⟩ : Subcrit 1 0).Lker_pos
    refine smul_ne_zero ?_ greenOp_linF_e3v_ne_zero h0
    have : epsSmall X / 4 * -(1 / (2 * Lker 1 0)) < 0 := by
      have : 0 < 1 / (2 * Lker 1 0) := by positivity
      nlinarith
    exact this.ne
  · rw [hb, greenWG, smul_apply, ContinuousMap.smul_apply, dotE_smul_left,
      greenOp_tangent, mul_zero]

end

end NullPenrose.SphereGreenOperator
