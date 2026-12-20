module

public import NullPenrose.Characteristic.SkyFields
public import NullPenrose.SphereGreenOperator

/-!
# Zonal caps on the sky

Tools for the general-`N` cap construction of `prop:chresolution`.

* **Zonal means about any center** (`zonal_mean`): for a unit vector `c` and continuous `F`,
  `⟨F(n·c)⟩ = ½∫₋₁¹ F(z) dz`, by rotating `c` to the north pole (`SphereGreenOperator.SkyRot`).
* **Integration by parts on the sky** (`sky_ibp`): `⟨f Δ_S u⟩ = -⟨∇_S f · ∇_S u⟩` for ambient
  `f ∈ C¹`, `u ∈ C²`; in particular `⟨Δ_S u⟩ = 0` (`mean_lapS`).
* **Tchakaloff quadrature** (`exists_sky_quadrature`): finitely many continuous test functions
  are integrated exactly by a finite set of distinct sky points with non-negative weights
  summing to one (the convex hull of a compact set of `ℝᴷ` is compact, Carathéodory).
* **Smooth cap profiles**: the logarithmic capacitary cutoff `capκ δ` (`= 1` for `1 - z ≤ δ²`,
  `= 0` for `1 - z ≥ δ`) and the inner charge bump `capβ δ` (supported in `1 - z < δ²/2`), with
  the zonal estimates `⟨κ⟩ ≤ δ/2`, `⟨κ'²(1 - z²)⟩ ≤ B²(log 3 + 2|log δ|)/|log δ|²` and
  `⟨β⟩ ≥ c₀δ²`.
-/

@[expose] public section

namespace NullPenrose.Characteristic.ZonalCaps

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance NullPenrose.Characteristic
open NullPenrose.SphereGreenOperator

/-- The sky average `⟨f⟩` of an ambient function. -/
def smean (f : V3 → ℝ) : ℝ := ∫ ω, f (nVec ω.1 ω.2) ∂skyProb

lemma integrable_comp {f : V3 → ℝ} (hf : Continuous f) :
    Integrable (fun ω : ℝ × ℝ => f (nVec ω.1 ω.2)) skyProb :=
  integrable_skyProb (hf.comp continuous_nVec).continuousOn

/-! ## 1. Zonal means -/

lemma integral_sin_mul_comp_cos {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ θ in (0:ℝ)..π, sin θ * F (cos θ) = ∫ z in (-1:ℝ)..1, F z := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := cos)
    (f' := fun θ => -sin θ) (g := F) (fun θ _ => hasDerivAt_cos θ)
    continuous_sin.neg.continuousOn hF
  simp only [Function.comp, cos_zero, cos_pi] at h
  have h2 : ∫ z in (1:ℝ)..(-1), F z = -∫ z in (-1:ℝ)..1, F z := intervalIntegral.integral_symm _ _
  have h3 : ∫ θ in (0:ℝ)..π, sin θ * F (cos θ) = -∫ θ in (0:ℝ)..π, F (cos θ) * -sin θ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [h3, h, h2, neg_neg]

/-- The sky mean of a function of the height `z = cos θ`. -/
lemma zonal_mean_north {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ ω, F (cos ω.1) ∂skyProb = (1 / 2) * ∫ z in (-1:ℝ)..1, F z := by
  rw [integral_skyProb (F := fun ω : ℝ × ℝ => F (cos ω.1))
    (hF.comp (continuous_cos.comp continuous_fst)).continuousOn]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [show (fun θ => 2 * π * (sin θ * F (cos θ))) = fun θ => (2 * π) * (sin θ * F (cos θ)) from rfl,
    intervalIntegral.integral_const_mul, integral_sin_mul_comp_cos hF]
  field_simp
  ring

/-- **Zonal means about any center**: `⟨F(n·c)⟩ = ½∫₋₁¹ F` for a unit vector `c`. -/
theorem zonal_mean {c : V3} (hc : c ⬝ᵥ c = 1) {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ ω, F (nVec ω.1 ω.2 ⬝ᵥ c) ∂skyProb = (1 / 2) * ∫ z in (-1:ℝ)..1, F z := by
  set cS : Fit.Sph := ⟨WithLp.toLp 2 c, mem_sphere_zero_iff_norm.2 (norm_toLp_eq_one hc)⟩
  obtain ⟨T, hT⟩ := exists_skyRot cS
  set g : Fit.Sph → ℝ := fun y => F (WithLp.ofLp (y : Fit.E3) ⬝ᵥ c)
  have hg : Continuous g := hF.comp
    (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).dotProduct continuous_const)
  have hcT : c = T.R ![0, 0, 1] := by
    have h := congrArg (fun y : Fit.Sph => WithLp.ofLp (y : Fit.E3)) hT
    simp only [sphMap_coe, north_coe] at h
    rw [h]
  have e1 : ∫ ω, F (nVec ω.1 ω.2 ⬝ᵥ c) ∂skyProb = ∫ y, g y ∂skyMeasure := by
    rw [integral_skyMeasure hg.aestronglyMeasurable]; rfl
  have e2 : ∫ ω, F (cos ω.1) ∂skyProb = ∫ y, g (T.map y) ∂skyMeasure := by
    rw [integral_skyMeasure (f := fun y => g (T.map y)) (hg.comp T.continuous_map).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [g, sphMap_coe]
    rw [hcT, T.hdot]
    congr 1
    show cos ω.1 = nVec ω.1 ω.2 ⬝ᵥ ![0, 0, 1]
    simp [nVec, dotProduct, Fin.sum_univ_three]
  rw [e1, ← T.integral_comp g, ← e2, zonal_mean_north hF]

/-! ## 2. Integration by parts on the sky -/

/-- Parseval in the sky frame for a tangent vector `a`. -/
lemma tan_dot {θ φ : ℝ} {a : V3} (ha : a ⬝ᵥ nVec θ φ = 0) (b : V3) :
    a ⬝ᵥ b = (a ⬝ᵥ eθ θ φ) * (b ⬝ᵥ eθ θ φ) + (a ⬝ᵥ eφ θ φ) * (b ⬝ᵥ eφ θ φ) := by
  rw [(frameS (θ := θ) (φ := φ)).dot_eq a b, ha]; ring

lemma tgrad_tan (f : V3 → ℝ) (θ φ : ℝ) : tgrad f (nVec θ φ) ⬝ᵥ nVec θ φ = 0 :=
  tproj_tangent (nVec_unit θ φ) _

lemma continuous_grad {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (grad f) :=
  continuous_pi fun _ => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_tgrad {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (tgrad f) := by
  have hg := continuous_grad hf
  exact hg.sub ((hg.dotProduct continuous_id).smul continuous_id)

lemma continuous_tgrad_sky {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun ω : ℝ × ℝ => tgrad f (nVec ω.1 ω.2) :=
  (continuous_tgrad hf).comp continuous_nVec

/-- **Integration by parts on the sky**: `⟨f Δ_S u⟩ = -⟨∇_S f · ∇_S u⟩`. -/
theorem sky_ibp {f u : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u) :
    ∫ ω, f (nVec ω.1 ω.2) * lapS u ω.1 ω.2 ∂skyProb =
      -∫ ω, tgrad f (nVec ω.1 ω.2) ⬝ᵥ tgrad u (nVec ω.1 ω.2) ∂skyProb := by
  have hS := skyFlux_field (contDiff_grad hu)
  have hsc : Continuous fun p : ℝ × ℝ => sin p.1 • eφ p.1 p.2 :=
    (continuous_sin.comp continuous_fst).smul continuous_eφ
  have key := hS.I2_ibp (f := fun θ φ => f (nVec θ φ))
    (fθ := fun θ φ => fderiv ℝ f (nVec θ φ) (eθ θ φ))
    (fφ := fun θ φ => fderiv ℝ f (nVec θ φ) (sin θ • eφ θ φ))
    (fun θ φ => hasDerivAt_comp_nVec_θ hf θ φ) (fun θ φ => hasDerivAt_comp_nVec_φ hf θ φ)
    (hf.continuous.comp continuous_nVec) (continuous_fderiv_nVec hf continuous_eθ)
    (continuous_fderiv_nVec hf hsc) (fun θ => by simp only [nVec_periodic0])
  have hfc : Continuous fun ω : ℝ × ℝ => f (nVec ω.1 ω.2) := hf.continuous.comp continuous_nVec
  have hL : C2 fun θ φ => f (nVec θ φ) * lapS u θ φ := hfc.mul (continuous_lapS hu)
  have hR : C2 fun θ φ => tgrad f (nVec θ φ) ⬝ᵥ tgrad u (nVec θ φ) :=
    (continuous_tgrad_sky hf).dotProduct (continuous_tgrad_sky (hu.of_le (by norm_num)))
  rw [BalanceDatum.skyProb_I2 hL, BalanceDatum.skyProb_I2 hR]
  have e1 : I2 (fun θ φ => sin θ * (f (nVec θ φ) * lapS u θ φ)) =
      I2 (fun θ φ => f (nVec θ φ) * (bFθ' (grad u) θ φ + bFφ' (grad u) θ φ)) :=
    I2_congr fun θ φ => by rw [lap_flux]; ring
  have e2 : I2 (fun θ φ => fderiv ℝ f (nVec θ φ) (eθ θ φ) *
        (sin θ * (grad u (nVec θ φ) ⬝ᵥ eθ θ φ)) +
        fderiv ℝ f (nVec θ φ) (sin θ • eφ θ φ) * (grad u (nVec θ φ) ⬝ᵥ eφ θ φ)) =
      I2 (fun θ φ => sin θ * (tgrad f (nVec θ φ) ⬝ᵥ tgrad u (nVec θ φ))) :=
    I2_congr fun θ φ => by
      rw [tan_dot (tgrad_tan f θ φ), tgrad_dot_eθ, tgrad_dot_eφ, tgrad_dot_eθ, tgrad_dot_eφ,
        grad_dot, grad_dot, map_smul, smul_eq_mul]
      ring
  rw [e1, key, e2]; ring

/-- **The sky mean of a Laplacian vanishes.** -/
theorem mean_lapS {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) :
    ∫ ω, lapS u ω.1 ω.2 ∂skyProb = 0 := by
  rw [BalanceDatum.skyProb_I2 (continuous_lapS hu)]
  have e : I2 (fun θ φ => sin θ * lapS u θ φ) =
      I2 (fun θ φ => bFθ' (grad u) θ φ + bFφ' (grad u) θ φ) :=
    I2_congr fun θ φ => (lap_flux θ φ).symm
  rw [e, (skyFlux_field (contDiff_grad hu)).I2_zero, mul_zero]

/-! ## 3. Tchakaloff quadrature -/

/-- **The convex hull of a compact subset of `ℝᴷ` is compact** (Carathéodory: every point is a
convex combination of at most `K + 1` points). -/
theorem isCompact_convexHull_pi {K : ℕ} {s : Set (Fin K → ℝ)} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let F : (Fin (K + 1) → ℝ) × (Fin (K + 1) → Fin K → ℝ) → (Fin K → ℝ) :=
    fun p => ∑ i, p.1 i • p.2 i
  have hF : Continuous F := by fun_prop
  let Δ : Set (Fin (K + 1) → ℝ) := {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}
  have hΔ : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ))
      (b := 1)) ?_ fun f hf i _ => ⟨hf.1 i, ?_⟩
    · have e : Δ = (⋂ i, {f : Fin (K + 1) → ℝ | 0 ≤ f i}) ∩ {f | ∑ i, f i = 1} := by
        ext f; simp [Δ]
      rw [e]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · rw [← hf.2]
      exact Finset.single_le_sum (fun j _ => hf.1 j) (Finset.mem_univ i)
  have hA : IsCompact (Δ ×ˢ Set.pi univ fun _ : Fin (K + 1) => s) :=
    hΔ.prod (isCompact_univ_pi fun _ => hs)
  convert hA.image hF using 1
  ext y
  constructor
  · intro hy
    rw [convexHull_eq_union] at hy
    simp only [mem_iUnion] at hy
    obtain ⟨t, hts, hai, hy⟩ := hy
    have hcard : t.card ≤ K + 1 := by
      have h := hai.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (range (Subtype.val : t → Fin K → ℝ))) ≤ K :=
        (Submodule.finrank_le _).trans (by simp)
      simp only [Fintype.card_coe] at h
      omega
    obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.1 hy
    let e := t.equivFin
    let xs : ℕ → Fin K → ℝ := fun i =>
      if h : i < t.card then ((e.symm ⟨i, h⟩ : t) : Fin K → ℝ) else x₀
    let ws : ℕ → ℝ := fun i => if h : i < t.card then w (e.symm ⟨i, h⟩) else 0
    have hsum : ∀ g : ℕ → Fin K → ℝ, (∀ i, t.card ≤ i → g i = 0) →
        ∑ i : Fin (K + 1), g i = ∑ i : Fin t.card, g i := by
      intro g hg
      rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
      symm
      refine Finset.sum_subset (Finset.range_subset_range.2 hcard) fun i _ hi => ?_
      exact hg i (by simpa using hi)
    have hsumR : ∀ g : ℕ → ℝ, (∀ i, t.card ≤ i → g i = 0) →
        ∑ i : Fin (K + 1), g i = ∑ i : Fin t.card, g i := by
      intro g hg
      rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
      symm
      refine Finset.sum_subset (Finset.range_subset_range.2 hcard) fun i _ hi => ?_
      exact hg i (by simpa using hi)
    have hwt : ∀ j : Fin t.card, ws j = w (e.symm j) := fun j => by simp [ws, j.2]
    have hxt : ∀ j : Fin t.card, xs j = (e.symm j : Fin K → ℝ) := fun j => by simp [xs, j.2]
    refine ⟨(fun i => ws i, fun i => xs i), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
    · simp only [ws]; split_ifs
      · exact hw0 _ (Finset.coe_mem _)
      · exact le_rfl
    · show ∑ i : Fin (K + 1), ws i = 1
      rw [hsumR ws fun i hi => by simp [ws, not_lt.2 hi]]
      simp only [hwt]
      rw [e.symm.sum_comp (fun y : t => w y), Finset.sum_coe_sort t w, hw1]
    · simp only [xs]; split_ifs
      · exact hts (Finset.coe_mem _)
      · exact hx₀
    · show ∑ i : Fin (K + 1), ws i • xs i = y
      rw [hsum (fun i => ws i • xs i) fun i hi => by simp [ws, not_lt.2 hi]]
      simp only [hwt, hxt]
      rw [e.symm.sum_comp (fun y : t => w y • (y : Fin K → ℝ)),
        Finset.sum_coe_sort t (fun y => w y • y), hwy]
  · rintro ⟨⟨w, x⟩, ⟨⟨hw0, hw1⟩, hx⟩, rfl⟩
    exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw0 i) hw1
      fun i _ => subset_convexHull ℝ s (hx i (mem_univ i))

/-- **Tchakaloff quadrature on the sky**: finitely many continuous test functions are integrated
exactly by a finite set of distinct unit vectors with non-negative weights summing to one. -/
theorem exists_sky_quadrature {K : ℕ} (φ : Fin K → V3 → ℝ) (hφ : ∀ k, Continuous (φ k)) :
    ∃ (t : Finset V3) (w : V3 → ℝ), (∀ c ∈ t, c ⬝ᵥ c = 1) ∧ (∀ c ∈ t, 0 ≤ w c) ∧
      ∑ c ∈ t, w c = 1 ∧ ∀ k, ∑ c ∈ t, w c * φ k c = smean (φ k) := by
  classical
  let Φ : V3 → Fin K → ℝ := fun x k => φ k x
  have hΦ : Continuous Φ := continuous_pi hφ
  let S := (fun ω : ℝ × ℝ => nVec ω.1 ω.2) '' skyDomain
  have hS : IsCompact S := isCompact_skyDomain.image continuous_nVec
  let A := Φ '' S
  have hA : IsCompact A := hS.image hΦ
  have hint : ∀ k, Integrable (fun ω : ℝ × ℝ => Φ (nVec ω.1 ω.2) k) skyProb :=
    fun k => integrable_comp (hφ k)
  have hae : ∀ᵐ ω ∂skyProb, Φ (nVec ω.1 ω.2) ∈ convexHull ℝ A := by
    have h1 : ∀ᵐ ω ∂(volume.restrict skyDomain), ω ∈ skyDomain :=
      ae_restrict_mem measurableSet_skyDomain
    have h2 := (withDensity_absolutelyContinuous (volume.restrict skyDomain)
      fun p => (skyDens p : ENNReal)).ae_le h1
    filter_upwards [h2] with ω hω
    exact subset_convexHull ℝ A ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
  have hmem : ∫ ω, Φ (nVec ω.1 ω.2) ∂skyProb ∈ convexHull ℝ A :=
    (convex_convexHull ℝ A).integral_mem (isCompact_convexHull_pi hA).isClosed hae
      (Integrable.of_eval hint)
  rw [convexHull_eq_union_convexHull_finite_subsets] at hmem
  simp only [mem_iUnion] at hmem
  obtain ⟨t, htA, ht⟩ := hmem
  obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.1 ht
  have hpt : ∀ y ∈ t, ∃ x ∈ S, Φ x = y := fun y hy => htA hy
  choose! pt hptS hptΦ using hpt
  have hinj : Set.InjOn pt t := fun y hy y' hy' h => by
    rw [← hptΦ y hy, ← hptΦ y' hy', h]
  refine ⟨t.image pt, fun c => w (Φ c), ?_, ?_, ?_, fun k => ?_⟩
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨ω, -, hω⟩ := hptS y hy
    rw [← hω]; exact nVec_unit _ _
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    show 0 ≤ w (Φ (pt y))
    rw [hptΦ y hy]; exact hw0 y hy
  · rw [Finset.sum_image hinj]
    rw [← hw1]
    exact Finset.sum_congr rfl fun y hy => by rw [hptΦ y hy]
  · rw [Finset.sum_image hinj]
    have hk := congrArg (fun v : Fin K → ℝ => v k) hwy
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [eval_integral hint k] at hk
    rw [smean, ← hk]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h1 := hptΦ y hy
    have h2 : φ k (pt y) = y k := congrFun h1 k
    show w (Φ (pt y)) * φ k (pt y) = w y * y k
    rw [h1, h2]

/-! ## 4. Smooth cap profiles -/

/-- `|log δ|`. -/
def capL (δ : ℝ) : ℝ := -Real.log δ

/-- The logarithmic capacitary cutoff `κ_δ(z) = χ(log((1 - z)/δ²)/|log δ|)` with the fixed smooth
step `χ(t) = ψ(1 - t)` (`ψ = Real.smoothTransition`): `κ_δ = 1` for `|1 - z| ≤ δ²` and
`κ_δ = 0` for `1 - z ≥ δ`. -/
def capκ (δ z : ℝ) : ℝ := smoothTransition (1 - Real.log ((1 - z) / δ ^ 2) / capL δ)

/-- The inner charge bump `β_δ(z) = ψ(2 - 4(1 - z)/δ²)`: `= 1` for `1 - z ≤ δ²/4`, supported in
`1 - z < δ²/2`. -/
def capβ (δ z : ℝ) : ℝ := smoothTransition (2 - 4 * (1 - z) / δ ^ 2)

lemma exists_bound_deriv_st : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv smoothTransition x| ≤ B := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact (hC x hx).trans (le_max_left _ _)
  · have h0 : deriv smoothTransition x = 0 := by
      rcases not_and_or.1 (show ¬(0 ≤ x ∧ x ≤ 1) from hx) with h | h
      · have e : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [eventually_lt_nhds (not_le.1 h)] with y hy
          exact smoothTransition.zero_of_nonpos hy.le
        rw [e.deriv_eq, deriv_const]
      · have e : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [eventually_gt_nhds (not_le.1 h)] with y hy
          exact smoothTransition.one_of_one_le hy.le
        rw [e.deriv_eq, deriv_const]
    rw [h0, abs_zero]; exact le_max_right _ _

/-- A bound for `|ψ'|`. -/
def capB : ℝ := Classical.choose exists_bound_deriv_st

lemma capB_nonneg : 0 ≤ capB := (Classical.choose_spec exists_bound_deriv_st).1

lemma abs_deriv_st_le (x : ℝ) : |deriv smoothTransition x| ≤ capB :=
  (Classical.choose_spec exists_bound_deriv_st).2 x

variable {δ : ℝ}

lemma capL_pos (h0 : 0 < δ) (h1 : δ < 1) : 0 < capL δ := by
  have := Real.log_neg h0 h1; unfold capL; linarith

lemma capκ_eq_one (h0 : 0 < δ) (h1 : δ < 1) {z : ℝ} (hz : |1 - z| ≤ δ ^ 2) :
    capκ δ z = 1 := by
  unfold capκ
  apply smoothTransition.one_of_one_le
  have hlog : Real.log ((1 - z) / δ ^ 2) ≤ 0 := by
    rw [← Real.log_abs]
    apply Real.log_nonpos (abs_nonneg _)
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < δ ^ 2), div_le_one (by positivity)]
    exact hz
  have : Real.log ((1 - z) / δ ^ 2) / capL δ ≤ 0 :=
    div_nonpos_iff.2 (Or.inr ⟨hlog, (capL_pos h0 h1).le⟩)
  linarith

lemma capκ_eq_zero (h0 : 0 < δ) (h1 : δ < 1) {z : ℝ} (hz : δ ≤ 1 - z) : capκ δ z = 0 := by
  unfold capκ
  apply smoothTransition.zero_of_nonpos
  have hL := capL_pos h0 h1
  have hge : capL δ ≤ Real.log ((1 - z) / δ ^ 2) := by
    have e : capL δ = Real.log δ⁻¹ := by rw [capL, Real.log_inv]
    rw [e]
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ (by positivity)]
    calc δ⁻¹ * δ ^ 2 = δ := by field_simp
      _ ≤ 1 - z := hz
  have : 1 ≤ Real.log ((1 - z) / δ ^ 2) / capL δ := by rw [le_div_iff₀ hL]; linarith
  linarith

lemma capκ_nonneg (z : ℝ) : 0 ≤ capκ δ z := smoothTransition.nonneg _

lemma capκ_le_one (z : ℝ) : capκ δ z ≤ 1 := smoothTransition.le_one _

lemma capκ_eventually_one (h0 : 0 < δ) (h1 : δ < 1) {z : ℝ} (hz : |1 - z| < δ ^ 2) :
    capκ δ =ᶠ[𝓝 z] fun _ => 1 := by
  have hc : Continuous fun y : ℝ => |1 - y| := by fun_prop
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const hz] with y hy
  exact capκ_eq_one h0 h1 hy.le

lemma contDiff_capκ (h0 : 0 < δ) (h1 : δ < 1) {n : ℕ∞} : ContDiff ℝ n (capκ δ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 1
  · subst hz
    exact contDiffAt_const.congr_of_eventuallyEq
      (capκ_eventually_one h0 h1 (by simp; positivity))
  · have hne : (1 - z) / δ ^ 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 (Ne.symm hz)) (by positivity)
    have hin : ContDiffAt ℝ n (fun y : ℝ => (1 - y) / δ ^ 2) z := by fun_prop
    have hlog : ContDiffAt ℝ n (fun y => Real.log ((1 - y) / δ ^ 2)) z :=
      ContDiffAt.comp (g := Real.log) z (Real.contDiffAt_log.2 hne) hin
    exact smoothTransition.contDiff.contDiffAt.comp z (contDiffAt_const.sub (hlog.div_const _))

lemma contDiff_capβ {n : ℕ∞} : ContDiff ℝ n (capβ δ) :=
  smoothTransition.contDiff.comp (by fun_prop)

lemma capβ_nonneg (z : ℝ) : 0 ≤ capβ δ z := smoothTransition.nonneg _

lemma capβ_le_one (z : ℝ) : capβ δ z ≤ 1 := smoothTransition.le_one _

lemma capβ_eq_one (h0 : 0 < δ) {z : ℝ} (hz : 1 - z ≤ δ ^ 2 / 4) : capβ δ z = 1 := by
  unfold capβ
  apply smoothTransition.one_of_one_le
  have : 4 * (1 - z) / δ ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  linarith

lemma capβ_ne_zero (h0 : 0 < δ) {z : ℝ} (hz : capβ δ z ≠ 0) : 1 - z < δ ^ 2 / 2 := by
  by_contra h
  apply hz
  unfold capβ
  apply smoothTransition.zero_of_nonpos
  have : 2 ≤ 4 * (1 - z) / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- **`κ_δ' = 0` near the pole.** -/
lemma deriv_capκ_eq_zero (h0 : 0 < δ) (h1 : δ < 1) {z : ℝ} (hz : |1 - z| < δ ^ 2) :
    deriv (capκ δ) z = 0 := by
  rw [(capκ_eventually_one h0 h1 hz).deriv_eq, deriv_const]

lemma hasDerivAt_capκ (h0 : 0 < δ) (h1 : δ < 1) {z : ℝ} (hz : z ≠ 1) :
    HasDerivAt (capκ δ) (deriv smoothTransition (1 - Real.log ((1 - z) / δ ^ 2) / capL δ) *
      (1 / ((1 - z) * capL δ))) z := by
  have hL := (capL_pos h0 h1).ne'
  have hz' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hne : (1 - z) / δ ^ 2 ≠ 0 := div_ne_zero hz' (by positivity)
  have h1' : HasDerivAt (fun y : ℝ => (1 - y) / δ ^ 2) ((0 - 1) / δ ^ 2) z :=
    ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id' z)).div_const _
  have h2 := ((h1'.log hne).div_const (capL δ)).const_sub 1
  have h3 := ((smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt.comp z h2
  have hδ : δ ≠ 0 := h0.ne'
  refine h3.congr_deriv ?_
  congr 1
  field_simp
  ring

/-- `|κ_δ'(z)| |1 - z| ≤ B/|log δ|`. -/
lemma abs_deriv_capκ_mul_le (h0 : 0 < δ) (h1 : δ < 1) (z : ℝ) :
    |deriv (capκ δ) z| * |1 - z| ≤ capB / capL δ := by
  have hL := capL_pos h0 h1
  by_cases hz : z = 1
  · subst hz; simp only [sub_self, abs_zero, mul_zero]; exact div_nonneg capB_nonneg hL.le
  · rw [(hasDerivAt_capκ h0 h1 hz).deriv]
    have hz' : 0 < |1 - z| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hz))
    rw [abs_mul, abs_div, abs_one, abs_mul, abs_of_pos hL, mul_assoc,
      show 1 / (|1 - z| * capL δ) * |1 - z| = 1 / capL δ by field_simp, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (abs_deriv_st_le _) hL.le

/-- **The pointwise capacitary bound** `κ'(z)²(1 - z²) ≤ 4B²/(|log δ|²(1 - z + δ²))` on `[-1, 1]`. -/
lemma capκ_energy_le (h0 : 0 < δ) (h1 : δ < 1) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    deriv (capκ δ) z ^ 2 * (1 - z ^ 2) ≤ 4 * capB ^ 2 / (capL δ ^ 2 * (1 - z + δ ^ 2)) := by
  have hL := capL_pos h0 h1
  have hpos : 0 < 1 - z + δ ^ 2 := by nlinarith [hz.2, sq_nonneg δ, pow_pos h0 2]
  by_cases hs : |1 - z| < δ ^ 2
  · rw [deriv_capκ_eq_zero h0 h1 hs]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]; positivity
  · have ha : δ ^ 2 ≤ 1 - z := by
      rw [abs_of_nonneg (by linarith [hz.2])] at hs; exact not_lt.1 hs
    have hb := abs_deriv_capκ_mul_le h0 h1 z
    rw [abs_of_nonneg (by linarith [hz.2] : (0:ℝ) ≤ 1 - z)] at hb
    set d := deriv (capκ δ) z
    set a := 1 - z
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
    -- `(|d| a L)² ≤ B²`
    have hx : (|d| * a * capL δ) ^ 2 ≤ capB ^ 2 := by
      have : |d| * a * capL δ ≤ capB := by
        rw [le_div_iff₀ hL] at hb; linarith
      exact pow_le_pow_left₀ (by positivity) this 2
    rw [le_div_iff₀ (by positivity)]
    have e1 : 1 - z ^ 2 = a * (2 - a) := by simp only [a]; ring
    have hd2 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
    rw [e1, hd2]
    have h2a : 2 - a ≤ 2 := by linarith
    have h2a' : 0 ≤ 2 - a := by linarith [hz.1]
    have hsum : a + δ ^ 2 ≤ 2 * a := by linarith
    calc |d| ^ 2 * (a * (2 - a)) * (capL δ ^ 2 * (1 - z + δ ^ 2))
        = |d| ^ 2 * a * capL δ ^ 2 * ((2 - a) * (a + δ ^ 2)) := by simp only [a]; ring
      _ ≤ |d| ^ 2 * a * capL δ ^ 2 * (2 * (2 * a)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul h2a hsum (by positivity) (by norm_num)
      _ = 4 * (|d| * a * capL δ) ^ 2 := by ring
      _ ≤ 4 * capB ^ 2 := by linarith

/-! ## 5. Zonal integral estimates -/

lemma continuous_capκ (h0 : 0 < δ) (h1 : δ < 1) : Continuous (capκ δ) :=
  (contDiff_capκ h0 h1 (n := 0)).continuous

lemma continuous_capβ : Continuous (capβ δ) := (contDiff_capβ (δ := δ) (n := 0)).continuous

lemma continuous_deriv_capκ (h0 : 0 < δ) (h1 : δ < 1) : Continuous (deriv (capκ δ)) :=
  (contDiff_capκ h0 h1 (n := 1)).continuous_deriv le_rfl

/-- `∫₋₁¹ κ_δ ≤ δ`. -/
lemma integral_capκ_le (h0 : 0 < δ) (h1 : δ < 1) : ∫ z in (-1:ℝ)..1, capκ δ z ≤ δ := by
  have hc := continuous_capκ h0 h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - δ)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ z in (-1:ℝ)..1 - δ, capκ δ z = 0 := by
    rw [← intervalIntegral.integral_zero (a := (-1:ℝ)) (b := 1 - δ)]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (by linarith)] at hz
    exact capκ_eq_zero h0 h1 (by linarith [hz.2])
  have e2 : ∫ z in (1 - δ)..1, capκ δ z ≤ ∫ z in (1 - δ)..1, (1:ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun z _ => capκ_le_one z
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at e2
  rw [e1, zero_add]; linarith

/-- `∫₋₁¹ 4B²/(|log δ|²(1 - z + δ²)) dz = 4B²/|log δ|² log((2 + δ²)/δ²)`. -/
lemma integral_shift_inv (h0 : 0 < δ) (C : ℝ) :
    ∫ z in (-1:ℝ)..1, C / (1 - z + δ ^ 2) = C * (Real.log (2 + δ ^ 2) - Real.log (δ ^ 2)) := by
  have hpos : ∀ z ∈ uIcc (-1:ℝ) 1, 0 < 1 - z + δ ^ 2 := fun z hz => by
    rw [uIcc_of_le (by norm_num)] at hz; nlinarith [hz.2, pow_pos h0 2]
  have hd : ∀ z ∈ uIcc (-1:ℝ) 1,
      HasDerivAt (fun z => -(C * Real.log (1 - z + δ ^ 2))) (C / (1 - z + δ ^ 2)) z := by
    intro z hz
    have h := ((((hasDerivAt_id' z).const_sub 1).add_const (δ ^ 2)).log
      (hpos z hz).ne').const_mul C
    exact h.neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun z => C / (1 - z + δ ^ 2)) volume (-1) 1 :=
    (ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => (hpos z hz).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num
  ring

/-- **The capacitary estimate** `∫₋₁¹ κ_δ'²(1 - z²) ≤ 4B²(log 3 + 2|log δ|)/|log δ|²`. -/
lemma integral_capκ_energy_le (h0 : 0 < δ) (h1 : δ < 1) :
    ∫ z in (-1:ℝ)..1, deriv (capκ δ) z ^ 2 * (1 - z ^ 2) ≤
      4 * capB ^ 2 * (Real.log 3 + 2 * capL δ) / capL δ ^ 2 := by
  have hL := capL_pos h0 h1
  have hpos : ∀ z ∈ Icc (-1:ℝ) 1, 0 < 1 - z + δ ^ 2 := fun z hz => by
    nlinarith [hz.2, pow_pos h0 2]
  set C := 4 * capB ^ 2 / capL δ ^ 2
  have hmono : ∫ z in (-1:ℝ)..1, deriv (capκ δ) z ^ 2 * (1 - z ^ 2) ≤
      ∫ z in (-1:ℝ)..1, C / (1 - z + δ ^ 2) := by
    have hd := continuous_deriv_capκ h0 h1
    have hFc : Continuous fun z : ℝ => deriv (capκ δ) z ^ 2 * (1 - z ^ 2) := by fun_prop
    refine intervalIntegral.integral_mono_on (by norm_num) (hFc.intervalIntegrable _ _) ?_ ?_
    · refine (ContinuousOn.div continuousOn_const (by fun_prop) fun z hz => ?_).intervalIntegrable
      rw [uIcc_of_le (by norm_num)] at hz; exact (hpos z hz).ne'
    · intro z hz
      have := capκ_energy_le h0 h1 hz
      calc _ ≤ 4 * capB ^ 2 / (capL δ ^ 2 * (1 - z + δ ^ 2)) := this
        _ = C / (1 - z + δ ^ 2) := by simp only [C]; field_simp
  rw [integral_shift_inv h0] at hmono
  have hlog : Real.log (2 + δ ^ 2) - Real.log (δ ^ 2) ≤ Real.log 3 + 2 * capL δ := by
    have h3 : Real.log (2 + δ ^ 2) ≤ Real.log 3 :=
      Real.log_le_log (by positivity) (by nlinarith)
    have h4 : Real.log (δ ^ 2) = -(2 * capL δ) := by
      rw [Real.log_pow, capL]; push_cast; ring
    linarith
  have hC : 0 ≤ C := by positivity
  calc _ ≤ C * (Real.log (2 + δ ^ 2) - Real.log (δ ^ 2)) := hmono
    _ ≤ C * (Real.log 3 + 2 * capL δ) := mul_le_mul_of_nonneg_left hlog hC
    _ = _ := by simp only [C]; ring

/-- `∫₋₁¹ β_δ ≥ δ²/4`. -/
lemma integral_capβ_ge (h0 : 0 < δ) (h1 : δ < 1) : δ ^ 2 / 4 ≤ ∫ z in (-1:ℝ)..1, capβ δ z := by
  have hc := continuous_capβ (δ := δ)
  have hd : δ ^ 2 / 4 ≤ 2 := by nlinarith
  have h1' : ∫ z in (1 - δ ^ 2 / 4)..1, capβ δ z = δ ^ 2 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) fun z hz => by
      rw [uIcc_of_le (by nlinarith)] at hz
      exact capβ_eq_one h0 (by linarith [hz.1])]
    simp
  rw [← h1']
  exact intervalIntegral.integral_mono_interval (by linarith) (by nlinarith) le_rfl
    (Eventually.of_forall fun z => capβ_nonneg z) (hc.intervalIntegrable _ _)

/-! ### Sky versions about a center `c` -/

variable {c : V3}

/-- `⟨κ_δ(n·c)⟩ ≤ δ/2`. -/
lemma smean_capκ_le (h0 : 0 < δ) (h1 : δ < 1) (hc : c ⬝ᵥ c = 1) :
    ∫ ω, capκ δ (nVec ω.1 ω.2 ⬝ᵥ c) ∂skyProb ≤ δ / 2 := by
  rw [zonal_mean hc (continuous_capκ h0 h1)]
  linarith [integral_capκ_le h0 h1]

/-- **The capacity of one cap**: `⟨κ_δ'(n·c)²(1 - (n·c)²)⟩ ≤ 2B²(log 3 + 2|log δ|)/|log δ|²`. -/
lemma smean_capκ_energy_le (h0 : 0 < δ) (h1 : δ < 1) (hc : c ⬝ᵥ c = 1) :
    ∫ ω, deriv (capκ δ) (nVec ω.1 ω.2 ⬝ᵥ c) ^ 2 * (1 - (nVec ω.1 ω.2 ⬝ᵥ c) ^ 2) ∂skyProb ≤
      2 * capB ^ 2 * (Real.log 3 + 2 * capL δ) / capL δ ^ 2 := by
  have hd := continuous_deriv_capκ h0 h1
  have hFc : Continuous fun z : ℝ => deriv (capκ δ) z ^ 2 * (1 - z ^ 2) := by fun_prop
  rw [zonal_mean hc hFc]
  have := integral_capκ_energy_le h0 h1
  have e : 4 * capB ^ 2 * (Real.log 3 + 2 * capL δ) / capL δ ^ 2 =
      2 * (2 * capB ^ 2 * (Real.log 3 + 2 * capL δ) / capL δ ^ 2) := by ring
  linarith

/-- The common mass `m_δ = ⟨β_δ(n·c)⟩ = ½∫₋₁¹ β_δ` of the charge bumps. -/
def capM (δ : ℝ) : ℝ := (1 / 2) * ∫ z in (-1:ℝ)..1, capβ δ z

lemma smean_capβ (hc : c ⬝ᵥ c = 1) : ∫ ω, capβ δ (nVec ω.1 ω.2 ⬝ᵥ c) ∂skyProb = capM δ :=
  zonal_mean hc continuous_capβ

lemma capM_ge (h0 : 0 < δ) (h1 : δ < 1) : δ ^ 2 / 8 ≤ capM δ := by
  have := integral_capβ_ge h0 h1; unfold capM; linarith

lemma capM_pos (h0 : 0 < δ) (h1 : δ < 1) : 0 < capM δ :=
  lt_of_lt_of_le (by positivity) (capM_ge h0 h1)

end

end NullPenrose.Characteristic.ZonalCaps
