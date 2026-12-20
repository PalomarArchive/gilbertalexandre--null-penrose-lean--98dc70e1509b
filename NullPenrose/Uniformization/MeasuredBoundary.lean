module

public import NullPenrose.Uniformization.BondiAndAdSLimits

/-!
# From cut measurements to the Fefferman–Graham charge

The expansion of the observed scalar is a conclusion. Its inputs are the
compactified angular trace, the timelike mean curvature, the intrinsic
curvature and the two connection terms. Neither the charge limit nor a
combined estimate on the observed scalar is assumed. All angular quantities,
including the uniformizing radius, may vary over the sky.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Real Set MeasureTheory Filter Topology
open NullPenrose.FiniteInequality

/-- Cubing the radius estimate in `thm:ads`. Here `R = z r / L`. -/
lemma scaled_radius_cube {R z C : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (hR : |R - (1 - z ^ 2 / 4)| ≤ C * z ^ 3) :
    |R ^ 3 - 1| ≤ (C + 1) * ((C + 2) ^ 2 + (C + 2) + 1) * z ^ 2 := by
  have h1 : |R - 1| ≤ (C + 1) * z ^ 2 := by
    have hz3 := pow_le_pow_of_le_one hz hz1 (show 2 ≤ (3:ℕ) by decide)
    rw [abs_le] at hR ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hz3 hC]
  have h2 : |R| ≤ C + 2 := by
    have hle : (C + 1) * z ^ 2 ≤ C + 1 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz hz1)
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  have h3 : |R ^ 2 + R + 1| ≤ (C + 2) ^ 2 + (C + 2) + 1 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at hsq
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (R + 1)])]
    linarith [le_abs_self R]
  rw [show R ^ 3 - 1 = (R - 1) * (R ^ 2 + R + 1) by ring, abs_mul]
  exact (mul_le_mul h1 h3 (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- In an orthonormal angular frame, expanding the compact inverse metric
and the differentiated angular metric gives the trace of `∂_z g_z` along
the graph. The inverse entries differ from the identity by `O(z²)`. -/
theorem angular_trace_expansion {z C h₁ h₂ h₃ a b c u v w : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C)
    (h₁b : |h₁| ≤ C) (h₂b : |h₂| ≤ C) (h₃b : |h₃| ≤ C)
    (ha : |a - 1| ≤ C * z ^ 2) (hb : |b| ≤ C * z ^ 2) (hc : |c - 1| ≤ C * z ^ 2)
    (hu : |u - (-z + 3 * z ^ 2 * h₁)| ≤ C * z ^ 3)
    (hv : |v - 3 * z ^ 2 * h₂| ≤ C * z ^ 3)
    (hw : |w - (-z + 3 * z ^ 2 * h₃)| ≤ C * z ^ 3) :
    |a * u + 2 * b * v + c * w - (-2 * z + 3 * z ^ 2 * (h₁ + h₃))| ≤
      (2 * C + 4 * C * (1 + 4 * C)) * z ^ 3 := by
  have entry {x y h : ℝ} (hx : |x - (y + 3 * z ^ 2 * h)| ≤ C * z ^ 3)
      (hy : |y| ≤ z) (hh : |h| ≤ C) : |x| ≤ (1 + 4 * C) * z := by
    have he : |3 * z ^ 2 * h| ≤ 3 * z ^ 2 * C := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * z ^ 2)]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    have hz2 : z ^ 2 ≤ z := by nlinarith
    have hz3 : z ^ 3 ≤ z := by simpa using pow_le_pow_of_le_one hz hz1 (by decide : 1 ≤ (3:ℕ))
    rw [abs_le] at hx hy he ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_left hz2 hC, mul_le_mul_of_nonneg_left hz3 hC]
  have err {A x : ℝ} (hA : |A| ≤ C * z ^ 2) (hx : |x| ≤ (1 + 4 * C) * z) :
      |A * x| ≤ C * (1 + 4 * C) * z ^ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hA hx (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h₁e := err ha (entry hu (by rw [abs_neg, abs_of_nonneg hz]) h₁b)
  have h₂e := err hb (entry (y := 0) (by simpa using hv) (by simpa using hz) h₂b)
  have h₃e := err hc (entry hw (by rw [abs_neg, abs_of_nonneg hz]) h₃b)
  rw [abs_le] at h₁e h₂e h₃e hu hw ⊢
  constructor <;> linarith

/-- The measured scalar times `L²`, with `T` the angular trace and
`U, K, D, Z` denoting `L H_U, L² K_q, L² div_q Z, L² |Z|²_q`.
The dimensionless outward mean curvature is `2 - zT/2`. -/
def fgFlux (τ z T U K D Z : ℝ) : ℝ :=
  K + (U ^ 2 - (2 - z / 2 * T) ^ 2) / 4 + D + τ * Z + 1

theorem fgFlux_bound {τ z C M T U K D Z h : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hM : |h| ≤ M)
    (hT : |T - (-2 * z + 3 * z ^ 2 * h)| ≤ C * z ^ 3)
    (hU : |U| ≤ C * z ^ 3) (hK : |K - z ^ 2| ≤ C * z ^ 4)
    (hD : |D| ≤ C * z ^ 4) (hZ : |Z| ≤ C * z ^ 4) :
    |fgFlux τ z T U K D Z - 3 / 2 * z ^ 3 * h| ≤ fConst C M τ * z ^ 4 := by
  have hN := meanCurv_expansion hz hT
  have hf := F_expansion (τ := τ) hz hz1 hC hM
    (hN.trans (mul_le_mul_of_nonneg_right (by linarith : C / 2 ≤ C) (by positivity)))
    hU hK hD hZ
  unfold fgFlux
  convert hf using 2
  ring

/-- Measured cut quantities in aligned angular coordinates. `scale = z r/L`.
The trace estimate follows from `angular_trace_expansion` in any orthonormal
angular frame with the displayed differentiated expansion. -/
structure FGCuts (Ω : Type*) [TopologicalSpace Ω] where
  L : ℝ
  z₀ : ℝ
  C : ℝ
  Htt : C(Ω, ℝ)
  scale : ℝ → C(Ω, ℝ)
  T : ℝ → C(Ω, ℝ)
  U : ℝ → C(Ω, ℝ)
  K : ℝ → C(Ω, ℝ)
  D : ℝ → C(Ω, ℝ)
  Z : ℝ → C(Ω, ℝ)
  hL : 0 < L
  hz₀ : 0 < z₀
  hz₀1 : z₀ ≤ 1
  hC : 0 ≤ C
  hscale : ∀ z ∈ Ioo 0 z₀, ∀ x, 0 < scale z x ∧ |scale z x - (1 - z ^ 2 / 4)| ≤ C * z ^ 3
  hT : ∀ z ∈ Ioo 0 z₀, ∀ x, |T z x - (-2 * z + 3 * z ^ 2 * Htt x)| ≤ C * z ^ 3
  hU : ∀ z ∈ Ioo 0 z₀, ∀ x, |U z x| ≤ C * z ^ 3
  hK : ∀ z ∈ Ioo 0 z₀, ∀ x, |K z x - z ^ 2| ≤ C * z ^ 4
  hD : ∀ z ∈ Ioo 0 z₀, ∀ x, |D z x| ≤ C * z ^ 4
  hZ : ∀ z ∈ Ioo 0 z₀, ∀ x, 0 ≤ Z z x ∧ Z z x ≤ C * z ^ 4

namespace FGCuts

variable {Ω : Type*} [TopologicalSpace Ω] (X : FGCuts Ω)

/-- Physical value of `F_τ + ν` with `ν = 1/L²`. -/
def flux (τ z : ℝ) (x : Ω) : ℝ :=
  fgFlux τ z (X.T z x) (X.U z x) (X.K z x) (X.D z x) (X.Z z x) / X.L ^ 2

lemma continuous_flux (τ z : ℝ) : Continuous (X.flux τ z) := by
  unfold flux fgFlux
  fun_prop

variable [CompactSpace Ω]

theorem flux_expansion (τ : ℝ) {z : ℝ} (hz : z ∈ Ioo 0 X.z₀) (x : Ω) :
    |X.L ^ 2 * X.flux τ z x - 3 / 2 * z ^ 3 * X.Htt x| ≤ fConst X.C ‖X.Htt‖ τ * z ^ 4 := by
  unfold flux
  rw [mul_div_cancel₀ _ (pow_ne_zero _ X.hL.ne')]
  have hM : |X.Htt x| ≤ ‖X.Htt‖ := X.Htt.norm_coe_le_norm x
  exact fgFlux_bound hz.1.le (hz.2.le.trans X.hz₀1) X.hC hM
    (X.hT z hz x) (X.hU z hz x) (X.hK z hz x) (X.hD z hz x)
    (by rw [abs_of_nonneg (X.hZ z hz x).1]; exact (X.hZ z hz x).2)

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- The uncharged and charged limit theory now applies to the measured
fields for **any fixed real** `τ`. -/
def toFGEnd (n : C(Ω, E3)) (hn : ∀ x, ‖n x‖ ≤ 1) (τ : ℝ) : FGEnd Ω where
  P := P
  L := X.L
  z₀ := X.z₀
  C := max ((X.C + 1) * ((X.C + 2) ^ 2 + (X.C + 2) + 1)) (fConst X.C ‖X.Htt‖ τ)
  M := ‖X.Htt‖
  q := fun z x => X.scale z x ^ 3
  F := X.flux τ
  Htt := X.Htt
  n := n
  hL := X.hL
  hz₀ := X.hz₀
  hz₀1 := X.hz₀1
  hC := le_trans (by have := X.hC; positivity) (le_max_left _ _)
  hq := fun z hz x => (scaled_radius_cube hz.1.le (hz.2.le.trans X.hz₀1)
    X.hC (X.hscale z hz x).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  hqpos := fun z hz x => pow_pos (X.hscale z hz x).1 _
  hqm := fun z _ => ((X.scale z).continuous.pow 3).aestronglyMeasurable
  hF := fun z hz x => (X.flux_expansion τ hz x).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  hM := fun x => X.Htt.norm_coe_le_norm x
  hFi := fun z _ => (X.continuous_flux τ z).integrable_of_hasCompactSupport (.of_compactSpace _)
  hHi := X.Htt.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  hn := n.continuous.aestronglyMeasurable
  hnb := hn

/-- The mass density computed from the uniformized areal radius and the
measurement formula. -/
def density (τ z : ℝ) (x : Ω) : ℝ :=
  (X.L * X.scale z x / z) ^ 3 * X.flux τ z x

lemma density_eq (n : C(Ω, E3)) (hn : ∀ x, ‖n x‖ ≤ 1) (τ z : ℝ) :
    X.density τ z = (X.toFGEnd P n hn τ).dens z := by
  funext x
  unfold density
  rw [div_pow, mul_pow]
  rfl

lemma integrable_density (τ z : ℝ) : Integrable (X.density τ z) P := by
  have h : Continuous (X.density τ z) :=
    (((continuous_const.mul (X.scale z).continuous).div_const z).pow 3).mul (X.continuous_flux τ z)
  exact h.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Both components of `eq:boundary`, with the same boundary values for all
connection coefficients `τ`. The finite observables are computed on each cut. -/
theorem boundary_charge (n : C(Ω, E3)) (hn : ∀ x, ‖n x‖ ≤ 1) (τ : ℝ) :
    Tendsto (fun z => (1/2 : ℝ) * ∫ x, X.density τ z x ∂P) (𝓝[>] 0)
      (𝓝 (3 * X.L / 4 * ∫ x, X.Htt x ∂P)) ∧
    Tendsto (fun z => (1/2 : ℝ) • ∫ x, X.density τ z x • n x ∂P) (𝓝[>] 0)
      (𝓝 ((3 * X.L / 4) • ∫ x, X.Htt x • n x ∂P)) := by
  simp_rw [X.density_eq P n hn τ]
  exact ⟨(X.toFGEnd P n hn τ).tendsto_energy, (X.toFGEnd P n hn τ).tendsto_dipole⟩

/-- The uncharged boundary inequality uses only the finite inequality at `τ = 1/3`.
The cosmological constant and the clock scale are tied by `ν = 1/L²`. -/
theorem boundary_penrose (n : C(Ω, E3)) (hn : ∀ x, ‖n x‖ ≤ 1) {a : ℝ}
    (hfin : ∀ᶠ z in 𝓝[>] 0,
      √(‖(1/2 : ℝ) • ∫ x, X.density (1/3) z x • n x ∂P‖ ^ 2 + (mν (1/X.L^2) a) ^ 2) ≤
        1/2 * ∫ x, X.density (1/3) z x ∂P) :
    √(‖(3 * X.L / 4) • ∫ x, X.Htt x • n x ∂P‖ ^ 2 + (mν (1/X.L^2) a) ^ 2) ≤
      3 * X.L / 4 * ∫ x, X.Htt x ∂P := by
  obtain ⟨hE, hD⟩ := X.boundary_charge P n hn (1/3)
  exact le_of_tendsto_of_tendsto ((hD.norm.pow 2).add_const _).sqrt hE hfin

end FGCuts

/-! ## Round Schwarzschild–AdS cuts with nonzero mass -/

/-- The curvature along the round sections with `r/L = (1-z²/4)/z`. -/
def roundK (z : ℝ) : ℝ := z ^ 2 / (1 - z ^ 2 / 4) ^ 2

/-- For `2m = L` the dimensionless square `(L H_N)²/4` is `1 + roundX z`. -/
def roundX (z : ℝ) : ℝ := roundK z - z ^ 3 / (1 - z ^ 2 / 4) ^ 3

lemma roundX_estimates {z : ℝ} (hz : 0 < z) (hz1 : z < 1/2) :
    |roundK z - z ^ 2| ≤ 2 * z ^ 4 ∧ 0 ≤ roundX z ∧ roundX z ≤ 2 * z ^ 2 ∧
      |roundX z - (z ^ 2 - z ^ 3)| ≤ 4 * z ^ 4 := by
  let p := 1 - z ^ 2 / 4
  have hp : 9/10 ≤ p := by unfold p; nlinarith
  have hp1 : p ≤ 1 := by unfold p; nlinarith
  have hp0 : 0 < p := by linarith
  have hp2 : 1/2 ≤ p ^ 2 := by nlinarith
  have hp3 : 1/2 ≤ p ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10) hp 3]
  have hk : |roundK z - z ^ 2| ≤ 2 * z ^ 4 := by
    have e : roundK z - z ^ 2 = z ^ 4 * (1 + p) / (4 * p ^ 2) := by
      change z ^ 2 / p ^ 2 - _ = _
      field_simp
      unfold p
      ring
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp1 (pow_nonneg hz.le 4),
      mul_le_mul_of_nonneg_left hp2 (pow_nonneg hz.le 4)]
  have hr : |z ^ 3 / p ^ 3 - z ^ 3| ≤ 2 * z ^ 4 := by
    have e : z ^ 3 / p ^ 3 - z ^ 3 = z ^ 4 * (z * (1 + p + p ^ 2)) / (4 * p ^ 3) := by
      field_simp
      unfold p
      ring
    have hsum : 1 + p + p ^ 2 ≤ 3 := by nlinarith
    have hzsum := mul_le_mul hz1.le hsum (by positivity) (by norm_num)
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hzsum (pow_nonneg hz.le 4),
      mul_le_mul_of_nonneg_left hp3 (pow_nonneg hz.le 4)]
  refine ⟨hk, ?_, ?_, ?_⟩
  · unfold roundX roundK
    change 0 ≤ z ^ 2 / p ^ 2 - z ^ 3 / p ^ 3
    field_simp
    linarith [mul_nonneg (sq_nonneg z) (show 0 ≤ p - z by linarith)]
  · unfold roundX roundK
    change z ^ 2 / p ^ 2 - z ^ 3 / p ^ 3 ≤ _
    refine (sub_le_self _ (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg z)]
  · change |roundK z - z ^ 3 / p ^ 3 - (z ^ 2 - z ^ 3)| ≤ _
    rw [abs_le] at hk hr ⊢
    constructor <;> linarith

/-- The trace variable recovered from the true outward curvature
`L H_N = 2√(1 + L²/r² - L³/r³)`. This parameter labels areal radii
and need not be the exact geodesic defining function. -/
def roundT (z : ℝ) := 4 * (1 - √(1 + roundX z)) / z

lemma roundT_estimate {z : ℝ} (hz : 0 < z) (hz1 : z < 1/2) :
    |roundT z - (-2 * z + 3 * z ^ 2 * (2/3))| ≤ 16 * z ^ 3 := by
  obtain ⟨-, hx, hx2, hxp⟩ := roundX_estimates hz hz1
  have hs := Real.sq_sqrt (show 0 ≤ 1 + roundX z by linarith)
  have h1 : 1 ≤ √(1 + roundX z) := by
    nlinarith [Real.sqrt_nonneg (1 + roundX z)]
  have h2 : √(1 + roundX z) - 1 ≤ roundX z := by
    nlinarith [sq_nonneg (√(1 + roundX z) - 1)]
  have hs2 := pow_le_pow_left₀ (sub_nonneg.mpr h1) (h2.trans hx2) 2
  unfold roundT
  rw [abs_le] at hxp ⊢
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hz]
    linarith [sq_nonneg (√(1 + roundX z) - 1)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hz]
    nlinarith [sq_nonneg (√(1 + roundX z) - 1)]

/-- Round Schwarzschild–AdS measurements, in every direction of a compact sky.
The mass equals `L/2`. -/
def roundFGCuts (Ω : Type*) [TopologicalSpace Ω] {L : ℝ} (hL : 0 < L) : FGCuts Ω where
  L := L
  z₀ := 1/2
  C := 16
  Htt := ContinuousMap.const _ (2/3)
  scale := fun z => ContinuousMap.const _ (1 - z ^ 2 / 4)
  T := fun z => ContinuousMap.const _ (roundT z)
  U := fun _ => 0
  K := fun z => ContinuousMap.const _ (roundK z)
  D := fun _ => 0
  Z := fun _ => 0
  hL := hL
  hz₀ := by norm_num
  hz₀1 := by norm_num
  hC := by norm_num
  hscale := fun z hz _ => by
    change 0 < 1 - z ^ 2 / 4 ∧ |1 - z ^ 2 / 4 - (1 - z ^ 2 / 4)| ≤ _
    constructor
    · nlinarith [hz.1, hz.2]
    rw [sub_self, abs_zero]; have := hz.1; positivity
  hT := fun z hz _ => roundT_estimate hz.1 hz.2
  hU := fun z hz _ => by change |(0:ℝ)| ≤ _; rw [abs_zero]; have := hz.1; positivity
  hK := fun z hz _ => (roundX_estimates hz.1 hz.2).1.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  hD := fun z _ _ => by change |(0:ℝ)| ≤ _; rw [abs_zero]; positivity
  hZ := fun z _ _ => ⟨le_rfl, by positivity⟩

/-- The computed density actually equals `2m = L` on every observed cut. -/
theorem roundFGCuts_density {Ω : Type*} [TopologicalSpace Ω] {L : ℝ}
    (hL : 0 < L) (τ : ℝ) {z : ℝ} (hz : z ∈ Ioo (0:ℝ) (1/2)) (x : Ω) :
    (roundFGCuts Ω hL).density τ z x = L := by
  obtain ⟨-, hx, -, -⟩ := roundX_estimates hz.1 hz.2
  have hs := Real.sq_sqrt (show 0 ≤ 1 + roundX z by linarith)
  have hs' : 2 - z / 2 * roundT z = 2 * √(1 + roundX z) := by
    unfold roundT
    have := hz.1.ne'
    field_simp
    ring
  change (L * (1 - z ^ 2 / 4) / z) ^ 3 * (fgFlux τ z (roundT z) 0 (roundK z) 0 0 / L ^ 2) = L
  have hf : fgFlux τ z (roundT z) 0 (roundK z) 0 0 = z ^ 3 / (1 - z ^ 2 / 4) ^ 3 := by
    unfold fgFlux
    rw [hs', mul_pow, hs]
    unfold roundX
    ring
  rw [hf]
  have hp : 0 < 4 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have := hz.1.ne'
  field_simp

end

end NullPenrose.Uniformization
