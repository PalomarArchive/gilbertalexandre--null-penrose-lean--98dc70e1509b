module

public import NullPenrose.ShearedComplete.ShearedWitness

/-!
# The momentum equation of the fitted sheared witness

On the standard spherical chart write `σ = s + u`, `h = σ - μ(1-s)₊²`. The metric is
`h² dθ² + (σ sin θ)² dφ²`. The two eigenvalues of the optical tensor are `A = h'/h` and
`B = 1/σ`. For this diagonal tensor the components of `d tr B - div_q B` in the coordinate
coframe are `∂θ B + (B-A) ∂θ log(σ sin θ)` and `∂φ A + (A-B) ∂φ log h`. The physical
connection is obtained from the normalized current by `w = Eᵀ 𝔴 / r`. We differentiate
`r² w` and check both components, also at the break. Ambient formulas give a continuous
extension across the poles, where the shear and the current vanish.
-/

@[expose] public section

namespace NullPenrose.ShearedComplete.ShearedWitness

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport
open NullPenrose.ShearedComplete.Diag
open NullPenrose.NonzeroImpactWitness (bε e3 hx Yb Yb_nVec Yb_le Yb_lt Yb_nonneg
  contDiff_hx sqS_bε htan_bε nVec_two)

/-! ## The ambient fields -/

/-- Project the ambient differential to the tangent plane. -/
def skyGradient (u : V3 → ℝ) (x : V3) : V3 :=
  fun i => fderiv ℝ u x (Pi.single i 1 - x i • x)

lemma skyGradient_nVec (u : V3 → ℝ) (θ φ : ℝ) :
    skyGradient u (nVec θ φ) = gradS u θ φ := by
  funext i
  have he := (frameS θ φ).decomp (Pi.single i (1 : ℝ))
  simp only [single_dotProduct, one_mul] at he
  have hd := eq_sub_of_add_eq he.symm
  rw [skyGradient, ← hd]
  simp only [gradS, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma continuous_skyGradient {u : V3 → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (skyGradient u) := by
  refine continuous_pi fun i => ?_
  exact (hu.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const.sub ((continuous_apply i).smul continuous_id))

/-- The profile coefficient as a function of the ambient direction. -/
def κSky (x : V3) : ℝ := κ0 / Ap 1 (Yb (1 / 4) x)

lemma κSky_nVec (θ φ : ℝ) : κSky (nVec θ φ) = κW (θ, φ) := by
  rw [κSky, Yb_nVec]
  rfl

lemma continuous_κSky : Continuous κSky := by
  have hY : Continuous (Yb (1 / 4)) := by
    unfold Yb
    exact continuous_const.mul (continuous_const.sub (contDiff_hx.continuous.pow 2))
  exact continuous_const.div (continuous_Ap_comp hY Yb_YD)
    fun x => (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 24)
      (Ap_ge (Yb_nonneg _ x) (Yb_lt hε x))).ne'

/-- Eigenvalue defect divided by the radial profile. -/
def μSky (x : V3) : ℝ := κSky x * (bW x ⬝ᵥ bW x)

lemma μSky_nVec (θ φ : ℝ) : μSky (nVec θ φ) = κW (θ, φ) * sqS bW θ φ := by
  rw [μSky, κSky_nVec]
  rfl

lemma continuous_μSky : Continuous μSky :=
  continuous_κSky.mul (hb1.continuous.dotProduct hb1.continuous)

/-- A global rank-one perturbation of the round coframe. -/
def coframeSky (s : ℝ) (x v : V3) : V3 :=
  (s + uW x) • v - (pp s * κSky x * (bW x ⬝ᵥ v)) • bW x

lemma continuous_coframeSky (s : ℝ) (v : V3) : Continuous (fun x => coframeSky s x v) :=
  (continuous_const.add contDiff_uW.continuous).smul continuous_const |>.sub
    (((continuous_const.mul continuous_κSky).mul (hb1.continuous.dotProduct continuous_const)).smul
      hb1.continuous)

lemma coframeSky_tangent (s : ℝ) {x v : V3} (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ x = 0) :
    coframeSky s x v ⬝ᵥ x = 0 := by
  simp [coframeSky, sub_dotProduct, smul_dotProduct, hv, bW, htan_bε _ _ hx]

lemma coframeSky_eθ (s θ φ : ℝ) :
    coframeSky s (nVec θ φ) (eθ θ φ) =
      ph (uW (nVec θ φ)) (μSky (nVec θ φ)) s • eθ θ φ := by
  have hb := (frameS θ φ).decomp (bW (nVec θ φ))
  rw [bW_dot_eφ, show bW (nVec θ φ) ⬝ᵥ nVec θ φ = 0 from
    htan_bε _ _ (nVec_dot_self _ _), zero_smul, zero_smul, add_zero, add_zero] at hb
  simp only [coframeSky, μSky, ph]
  conv_lhs =>
    arg 2
    arg 2
    rw [hb]
  have hy : bW (nVec θ φ) ⬝ᵥ bW (nVec θ φ) = (bW (nVec θ φ) ⬝ᵥ eθ θ φ) ^ 2 := by
    conv_lhs => rhs; rw [hb]
    rw [dotProduct_smul, smul_eq_mul, sq]
  rw [smul_smul, hy, sub_smul]
  congr 2
  ring

lemma coframeSky_eφ (s θ φ : ℝ) :
    coframeSky s (nVec θ φ) (eφ θ φ) = (s + uW (nVec θ φ)) • eφ θ φ := by
  simp [coframeSky, bW_dot_eφ]

/-- The normalized current as a single field, including the poles. -/
def currentSky (s : ℝ) (x : V3) : V3 :=
  let h := ph (uW x) (μSky x)
  let Λ := (κSky x * -(1 / 4 * x 2)) • bW x
  (Real.sqrt (h s * (s + uW x)) * h s)⁻¹ •
    (bW x + (2 * h 0 - h s) • skyGradient uW x + (h s * pp s - 2 * P2 (μSky x) s) • Λ)

lemma currentSky_nVec (s θ φ : ℝ) : currentSky s (nVec θ φ) = witness.w s (θ, φ) := by
  rw [witness.w_eq]
  simp only [currentSky, μSky_nVec, nVec_two, skyGradient_nVec, κSky_nVec, witness_u,
    witness_κ, witness_b, witness_Cv, ExplicitShearedSkyCone.Λ, Hadapt11]

lemma phSky_pos {s : ℝ} (hs : 0 ≤ s) {x : V3} (hx : x ⬝ᵥ x = 1) :
    0 < ph (uW x) (μSky x) s ∧ 0 < s + uW x := by
  obtain ⟨ω, -, rfl⟩ := exists_skyDomain_nVec hx
  rw [μSky_nVec]
  exact ⟨(witness.isDiag ω).φ_pos hs, add_pos_of_nonneg_of_pos hs (uW_pos _ _)⟩

lemma currentSky_continuous {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (currentSky s) {x | x ⬝ᵥ x = 1} := by
  have ch : ∀ t, Continuous fun x => ph (uW x) (μSky x) t := fun t =>
    (continuous_const.add contDiff_uW.continuous).sub (continuous_μSky.mul continuous_const)
  have cΛ : Continuous fun x => (κSky x * -(1 / 4 * x 2)) • bW x :=
    (continuous_κSky.mul (continuous_const.mul (continuous_apply 2)).neg).smul hb1.continuous
  have cP : Continuous fun x => P2 (μSky x) s :=
    continuous_const.add ((continuous_μSky.mul continuous_const).div_const 2)
  have cD : Continuous fun x => Real.sqrt (ph (uW x) (μSky x) s * (s + uW x)) *
      ph (uW x) (μSky x) s := (Real.continuous_sqrt.comp ((ch s).mul
    (continuous_const.add contDiff_uW.continuous))).mul (ch s)
  have hpos : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < Real.sqrt (ph (uW x) (μSky x) s *
      (s + uW x)) * ph (uW x) (μSky x) s := fun _ hx => by
    obtain ⟨hp, hu⟩ := phSky_pos hs hx
    positivity
  exact (cD.continuousOn.inv₀ fun x hx => (hpos x hx).ne').smul
    ((hb1.continuous.add (((continuous_const.mul (ch 0)).sub (ch s)).smul
      (continuous_skyGradient contDiff_uW))).add (((((ch s).mul continuous_const).sub
          (continuous_const.mul cP))).smul cΛ)).continuousOn

lemma currentSky_tangent (s : ℝ) {x : V3} (hx : x ⬝ᵥ x = 1) :
    currentSky s x ⬝ᵥ x = 0 := by
  obtain ⟨ω, -, rfl⟩ := exists_skyDomain_nVec hx
  rw [currentSky_nVec]
  exact witness_w_tangent s ω

/-- Parallel composition of the fitted delay with the height coordinate. -/
def fittedHeight (z : ℝ) : ℝ :=
  let y := (1 / 4 : ℝ) ^ 2 * (1 - z ^ 2)
  NonzeroImpactWitness.cK 1 y + 1 / 4 * z + (ζW + κ0 / 2 * y) / NonzeroImpactWitness.LY 1 y

lemma fittedHeight_differentiable (x : V3) :
    DifferentiableAt ℝ fittedHeight (hx x) := by
  have hY : DifferentiableAt ℝ (fun z : ℝ => (1 / 4 : ℝ) ^ 2 * (1 - z ^ 2)) (hx x) := by fun_prop
  have hc := (NonzeroImpactWitness.contDiffOn_cK one_pos).differentiableOn one_ne_zero
    _ (Yb_lt hε x : Yb (1 / 4) x ∈ Iio _)
  have hL := (NonzeroImpactWitness.contDiffOn_LY one_pos).differentiableOn one_ne_zero _ (Yb_YD x)
  have hc' : DifferentiableAt ℝ (fun z => NonzeroImpactWitness.cK 1
      ((1 / 4 : ℝ) ^ 2 * (1 - z ^ 2))) (hx x) :=
    (hc.differentiableAt (isOpen_Iio.mem_nhds (Yb_lt hε x))).comp
      (g := NonzeroImpactWitness.cK 1) (f := fun z : ℝ => (1 / 4 : ℝ) ^ 2 * (1 - z ^ 2))
      (hx x) hY
  have hL' : DifferentiableAt ℝ (fun z => NonzeroImpactWitness.LY 1
      ((1 / 4 : ℝ) ^ 2 * (1 - z ^ 2))) (hx x) :=
    (hL.differentiableAt ((RayFamily.isOpen_YD _).mem_nhds (Yb_YD x))).comp
      (g := NonzeroImpactWitness.LY 1) (f := fun z : ℝ => (1 / 4 : ℝ) ^ 2 * (1 - z ^ 2))
      (hx x) hY
  exact (hc'.add ((differentiableAt_const (1 / 4 : ℝ)).mul differentiableAt_id)).add
    (((differentiableAt_const ζW).add ((differentiableAt_const (κ0 / 2)).mul hY)).div
      hL' (LY_pos x).ne')

lemma hasDerivAt_hx_tangent {x v : V3} (hunit : x ⬝ᵥ x = 1) (ht : v ⬝ᵥ x = 0) :
    HasDerivAt (fun t : ℝ => hx (x + t • v)) (v 2) 0 := by
  have idot : (fun t : ℝ => hx (x + t • v)) =
      fun t => 2 * (x 2 + t * v 2) / (1 + (1 + t ^ 2 * (v ⬝ᵥ v))) := by
    funext t
    have he : (x + t • v) ⬝ᵥ (x + t • v) = 1 + t ^ 2 * (v ⬝ᵥ v) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        dotProduct_comm x v, hunit, ht, smul_eq_mul]
      ring
    rw [dot3] at he
    simp only [hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq] at *
    rw [he]
  rw [idot]
  have hd := (((hasDerivAt_id' (0:ℝ)).mul_const (v 2)).const_add (x 2) |>.const_mul 2).div
      (((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (v ⬝ᵥ v)).const_add 1).const_add 1)
      (by norm_num)
  exact hd.congr_deriv (by norm_num; ring)

lemma fderiv_uW_angular {x v : V3} (hunit : x ⬝ᵥ x = 1) (ht : v ⬝ᵥ x = 0) :
    fderiv ℝ uW x v = v 2 * deriv fittedHeight (hx x) := by
  have hline := hasDerivAt_hx_tangent hunit ht
  have hd := ((fittedHeight_differentiable x).hasDerivAt.comp_of_eq (0:ℝ) hline
    (by simp))
  have hxv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hxv' := (((contDiff_uW.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hxv (by simp))
  exact (hxv'.unique hd).trans (mul_comm _ _)

lemma gradS_uW_axis (θ φ : ℝ) :
    gradS uW θ φ = (4 * deriv fittedHeight (hx (nVec θ φ))) • bW (nVec θ φ) := by
  have hd := (frameS θ φ).decomp (bW (nVec θ φ))
  rw [bW_dot_eθ, bW_dot_eφ,
    show bW (nVec θ φ) ⬝ᵥ nVec θ φ = 0 from htan_bε _ _ (nVec_dot_self _ _),
    zero_smul, zero_smul, add_zero, add_zero] at hd
  have hθ : eθ θ φ 2 = -sin θ := by simp [eθ]
  rw [gradS, fderiv_uW_angular (nVec_dot_self θ φ)
      (by rw [dotProduct_comm]; exact nVec_dot_eθ _ _),
    fderiv_uW_angular (nVec_dot_self θ φ) (by rw [dotProduct_comm]; exact nVec_dot_eφ _ _),
    hθ, eφ_two, zero_mul, zero_smul, add_zero, hd, smul_smul]
  congr 1
  ring

lemma witness_poles {θ : ℝ} (hθ : sin θ = 0) (φ s : ℝ) :
    μSky (nVec θ φ) = 0 ∧ witness.w s (θ, φ) = 0 := by
  have hd := (frameS θ φ).decomp (bW (nVec θ φ))
  rw [bW_dot_eθ, bW_dot_eφ,
    show bW (nVec θ φ) ⬝ᵥ nVec θ φ = 0 from htan_bε _ _ (nVec_dot_self _ _), hθ] at hd
  simp only [neg_zero, zero_div, zero_smul, add_zero] at hd
  rw [← currentSky_nVec]
  simp [μSky, currentSky, skyGradient_nVec, gradS_uW_axis, hd]

/-! ## Coordinate momentum -/

def h (ω : ℝ × ℝ) (s : ℝ) : ℝ := ph (uW (nVec ω.1 ω.2)) (μSky (nVec ω.1 ω.2)) s
def σ (ω : ℝ × ℝ) (s : ℝ) : ℝ := s + uW (nVec ω.1 ω.2)
def h₁ (ω : ℝ × ℝ) (s : ℝ) : ℝ := ph₁ (μSky (nVec ω.1 ω.2)) s
def A (ω : ℝ × ℝ) (s : ℝ) : ℝ := h₁ ω s / h ω s
def B (ω : ℝ × ℝ) (s : ℝ) : ℝ := 1 / σ ω s
def g (ω : ℝ × ℝ) : ℝ := fderiv ℝ uW (nVec ω.1 ω.2) (eθ ω.1 ω.2)

lemma h_pos (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 < h ω s :=
  (phSky_pos hs (nVec_dot_self ω.1 ω.2)).1

lemma σ_pos (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 < σ ω s :=
  (phSky_pos hs (nVec_dot_self ω.1 ω.2)).2

lemma Λ_eθ (θ φ : ℝ) (ht : sin θ ≠ 0) :
    witness.Λ (θ, φ) ⬝ᵥ eθ θ φ = μSky (nVec θ φ) * (cos θ / sin θ) := by
  rw [ExplicitShearedSkyCone.Λ, witness_κ, witness_b, μSky_nVec]
  simp only [Hadapt11, smul_dotProduct, smul_eq_mul, bW_dot_eθ, bW, sqS_bε]
  field_simp
  linear_combination (κW (θ, φ) * cos θ) * sin_sq_add_cos_sq θ

lemma w_eφ (s θ φ : ℝ) : witness.w s (θ, φ) ⬝ᵥ eφ θ φ = 0 := by
  simp only [ExplicitShearedSkyCone.w, wv, wn, gradS_uW_axis, witness_Cv, witness_b,
    witness_u, ExplicitShearedSkyCone.Λ, smul_dotProduct, add_dotProduct,
    smul_eq_mul, bW_dot_eφ]
  ring

/-- Components of the physical connection in the coordinate coframe. -/
def wθ (ω : ℝ × ℝ) (s : ℝ) : ℝ :=
  h ω s / (witness.ray ω).X.r s * (witness.w s ω ⬝ᵥ eθ ω.1 ω.2)
def wφ (ω : ℝ × ℝ) (s : ℝ) : ℝ :=
  σ ω s * sin ω.1 / (witness.ray ω).X.r s * (witness.w s ω ⬝ᵥ eφ ω.1 ω.2)

lemma wφ_zero (ω : ℝ × ℝ) (s : ℝ) : wφ ω s = 0 := by
  rw [wφ, w_eφ, mul_zero]

lemma ray_sq (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (witness.ray ω).X.r s ^ 2 = h ω s * σ ω s := by
  rw [(witness.isDiag ω).r_sq hs, h, σ, μSky_nVec]
  rfl

lemma wθ_flux (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (witness.ray ω).X.r s ^ 2 * wθ ω s =
      -sin ω.1 / 4 + (2 * h ω 0 - h ω s) * g ω +
      (h ω s * pp s - 2 * P2 (μSky (nVec ω.1 ω.2)) s) * (witness.Λ ω ⬝ᵥ eθ ω.1 ω.2) := by
  have hr := (witness.ray ω).X.r_pos hs
  have hp := h_pos ω hs
  have hgrad : gradS uW ω.1 ω.2 ⬝ᵥ eθ ω.1 ω.2 = g ω := by
    simp only [g, gradS, add_dotProduct, smul_dotProduct, smul_eq_mul, eθ_dot_self,
      dotProduct_comm (eφ _ _) (eθ _ _), eθ_dot_eφ]
    ring
  have he (t : ℝ) : ph (witness.ray ω).X.u (witness.κ ω * sqS witness.b ω.1 ω.2) t =
      h ω t := by rw [h, μSky_nVec]; rfl
  have hm : witness.κ ω * sqS witness.b ω.1 ω.2 = μSky (nVec ω.1 ω.2) :=
    (μSky_nVec _ _).symm
  simp only [wθ, ExplicitShearedSkyCone.w, wv, wn, add_dotProduct, smul_dotProduct,
    smul_eq_mul, witness_Cv, witness_u, bW_dot_eθ, hgrad, he]
  rw [hm]
  field_simp

lemma wθ_flux_deriv (ω : ℝ × ℝ) {s : ℝ} (hs : 0 < s) (ht : sin ω.1 ≠ 0) :
    HasDerivAt (fun t => (witness.ray ω).X.r t ^ 2 * wθ ω t)
      (-h₁ ω s * g ω - (h₁ ω s * σ ω s - h ω s) * (cos ω.1 / sin ω.1)) s := by
  let μ := μSky (nVec ω.1 ω.2)
  have hp : HasDerivAt (h ω) (h₁ ω s) s := hasDerivAt_ph _ _ _
  have hpp : HasDerivAt pp (-2 * ZeroImpact.hm s) s := ZeroImpact.hasDerivAt_hm_sq s
  have hd := ((((hp.const_sub (2 * h ω 0)).mul_const (g ω)).const_add (-sin ω.1 / 4))).add
    (((hp.mul hpp).sub ((hasDerivAt_P2 μ s).const_mul 2)).mul_const
      (witness.Λ ω ⬝ᵥ eθ ω.1 ω.2))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Λ_eθ _ _ ht]
    simp only [h, h₁, σ, μ, ph, ph₁, pp]
    ring
  · filter_upwards [Ioi_mem_nhds hs] with t (ht' : 0 < t)
    exact wθ_flux ω ht'.le

lemma const_on_parallel (θ φ : ℝ) :
    μSky (nVec θ φ) = μSky (nVec θ 0) := by
  simp only [μSky_nVec, κW, bW, sqS_bε]

lemma axisymmetric (θ φ s : ℝ) :
    HasDerivAt (fun v => h (θ, v) s) 0 φ ∧ HasDerivAt (fun v => A (θ, v) s) 0 φ := by
  have he : ∀ v, h (θ, v) s = h (θ, 0) s := fun v => by
    simp only [h]
    rw [const_on_parallel θ v, uW_const_φ θ v]
  have ha : ∀ v, A (θ, v) s = A (θ, 0) s := fun v => by
    rw [A, A, he v, h₁, h₁]
    rw [const_on_parallel θ v]
  rw [funext he, funext ha]
  exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

/-- Both components of `(r²w)' = r²(d tr B - div_q B)` on the nonsingular chart, including
the break `s = 1`. All angular derivatives in the coordinate divergence are certified. -/
theorem witness_momentum (ω : ℝ × ℝ) {s : ℝ} (hs : 0 < s) (ht : sin ω.1 ≠ 0) :
    let bθ := fun t => B (t, ω.2) s
    let vθ := fun t => σ (t, ω.2) s * sin t
    let aφ := fun t => A (ω.1, t) s
    let hφ := fun t => h (ω.1, t) s
    let D := (witness.ray ω).X.r s ^ 2
    0 < h ω s ∧ 0 < σ ω s ∧ vθ ω.1 ≠ 0 ∧
    DifferentiableAt ℝ bθ ω.1 ∧ DifferentiableAt ℝ vθ ω.1 ∧
    DifferentiableAt ℝ aφ ω.2 ∧ DifferentiableAt ℝ hφ ω.2 ∧
    HasDerivAt (fun t => (witness.ray ω).X.r t ^ 2 * wθ ω t)
      (D * (deriv bθ ω.1 + (B ω s - A ω s) * (deriv vθ ω.1 / vθ ω.1))) s ∧
    HasDerivAt (fun t => (witness.ray ω).X.r t ^ 2 * wφ ω t)
      (D * (deriv aφ ω.2 + (A ω s - B ω s) * (deriv hφ ω.2 / hφ ω.2))) s := by
  have hh := h_pos ω hs.le
  have hσ := σ_pos ω hs.le
  have hd : HasDerivAt (fun t => σ (t, ω.2) s) (g ω) ω.1 :=
    (uW_deriv_θ ω.1 ω.2).const_add s
  have hb : HasDerivAt (fun t => B (t, ω.2) s) (-g ω / σ ω s ^ 2) ω.1 := by
    exact ((hasDerivAt_const _ (1:ℝ)).div hd hσ.ne').congr_deriv (by simp)
  have hv := hd.fun_mul (hasDerivAt_sin ω.1)
  obtain ⟨hhφ, haφ⟩ := axisymmetric ω.1 ω.2 s
  refine ⟨hh, hσ, mul_ne_zero hσ.ne' ht, hb.differentiableAt, hv.differentiableAt,
    haφ.differentiableAt, hhφ.differentiableAt, ?_, ?_⟩
  · refine (wθ_flux_deriv ω hs ht).congr_deriv ?_
    rw [ray_sq ω hs.le, hb.deriv, hv.deriv]
    simp only [A, B, Prod.mk.eta]
    field_simp
    ring
  · rw [haφ.deriv, hhφ.deriv]
    simp only [wφ_zero, zero_div, mul_zero, add_zero]
    exact hasDerivAt_const _ _

/-- The same strictly subextremal example has a global tangent current and shear tensor.
The current and the shear vanish at the poles, though each is nonzero at the equator. -/
theorem witness_global :
    (∃ F : ℝ → V3 → V3, (∀ s, 0 ≤ s → ContinuousOn (F s) {x | x ⬝ᵥ x = 1}) ∧
      (∀ s x, x ⬝ᵥ x = 1 → F s x ⬝ᵥ x = 0) ∧
      (∀ s ω, witness.w s ω = F s (nVec ω.1 ω.2))) ∧
    (∀ θ φ s, sin θ = 0 → μSky (nVec θ φ) = 0 ∧ witness.w s (θ, φ) = 0) ∧
    (witness.ray (π / 2, 0)).X.β 0 ≠ 0 ∧ witness.w 0 (π / 2, 0) ≠ 0 ∧
    witness.toSolved.toFitted.aC < witness.toSolved.toFitted.Estar2 :=
  ⟨⟨currentSky, fun _ hs => currentSky_continuous hs, fun s _ hx => currentSky_tangent s hx,
    fun _ _ => (currentSky_nVec _ _ _).symm⟩, fun _ φ s ht => witness_poles ht φ s,
    witness_shear, witness_w_ne, witness.aC_lt_Estar2 witness_ζ_ne⟩

end

end NullPenrose.ShearedComplete.ShearedWitness
