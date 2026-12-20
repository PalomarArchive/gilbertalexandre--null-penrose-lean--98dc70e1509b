module

public import NullPenrose.SphereCalculus

/-!
# The Weitzenböck–Bochner maximum principle on `S²` (`eq:boch`)

For an ambient `C²` vector field `b` tangent to the unit sphere `S² ⊂ ℝ³`, `|b|²` attains its
maximum at some `n₀` by compactness. Put `d = |b(n₀)|`, `e₁ = b(n₀)/d` (any unit tangent if
`d = 0`) and `e₂ = n₀ ⨯₃ e₁`. Along the great circles `γᵢ(t) = cos t · n₀ + sin t · eᵢ` the
function `|b(γᵢ(t))|²` is maximal at `t = 0`, so its first derivative vanishes there and its
second derivative is `≤ 0`. Since `γᵢ'(0) = eᵢ` and `γᵢ''(0) = -n₀`, differentiating
`⟨b(γᵢ), γᵢ⟩ = 0` produces the curvature `+1` of the sphere without any connection, and the sum
of the two second derivatives is
`d² + F² + C² + d(∂_{e₁}F - ∂_{e₂}C) - 2 det H`,
where `F, C` are the spherical divergence and curl of `b` and `H` its covariant derivative in the
frame `(e₁, e₂)`. At the maximum the first-order conditions give `H₁₁ = H₁₂ = 0`, so `det H = 0`.
This is `eq:boch` with `F_ϑ = C_ϑ = 0` (the sources are the actual divergence and curl of `b`),
and it produces a genuine `BochnerFit.BochnerMax` record (`exists_bochnerMax_of_sphere_vectorField`)
and the universal bound `max |b| ≤ 3 sup(|∂F| + |∂C|)` (`sphere_field_bound`).
-/

@[expose] public section

namespace NullPenrose.SphereCalculus

noncomputable section

open Real Set Filter Topology Matrix

/-! ## The unit sphere, divergence and curl -/

/-- The unit sphere `{x | ⟨x, x⟩ = 1}` of `ℝ³`. -/
def S2 : Set V3 := {x | x ⬝ᵥ x = 1}

lemma isCompact_S2 : IsCompact S2 := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    have hx' : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
      have : x ⬝ᵥ x = 1 := hx
      rwa [dot3] at this
    have h0 : x 0 * x 0 ≤ 1 := by nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
    have h1 : x 1 * x 1 ≤ 1 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 2)]
    have h2 : x 2 * x 2 ≤ 1 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

lemma north_mem_S2 : (![0, 0, 1] : V3) ∈ S2 := by
  show (![0, 0, 1] : V3) ⬝ᵥ ![0, 0, 1] = 1
  rw [dot3]; simp


/-- The ambient form of the spherical divergence: `tr Db(x) - ⟨Db(x) x, x⟩`. -/
def divA (b : V3 → V3) (x : V3) : ℝ :=
  (∑ i, fderiv ℝ b x (Pi.single i 1) i) - fderiv ℝ b x x ⬝ᵥ x

/-- The curl vector `∇ × b` of a linear map `M` (with `Mᵢⱼ = (M eⱼ)ᵢ`). -/
def curlVec (M : V3 →L[ℝ] V3) : V3 :=
  ![M (Pi.single 1 1) 2 - M (Pi.single 2 1) 1, M (Pi.single 2 1) 0 - M (Pi.single 0 1) 2,
    M (Pi.single 0 1) 1 - M (Pi.single 1 1) 0]

/-- The scalar curl on the sphere: the normal component `⟨∇ × b, x⟩` of the ambient curl. -/
def curlA (b : V3 → V3) (x : V3) : ℝ := curlVec (fderiv ℝ b x) ⬝ᵥ x

/-- The trace of a linear map in an oriented orthonormal frame. -/
lemma Frame.trace_eq {u v x : V3} (F : Frame u v x) (M : V3 →L[ℝ] V3) :
    ∑ i, M (Pi.single i 1) i = M u ⬝ᵥ u + M v ⬝ᵥ v + M x ⬝ᵥ x := by
  rw [clm_dot3, clm_dot3, clm_dot3]
  simp only [Fin.sum_univ_three]
  have h00 := F.complete 0 0
  have h01 := F.complete 0 1
  have h02 := F.complete 0 2
  have h10 := F.complete 1 0
  have h11 := F.complete 1 1
  have h12 := F.complete 1 2
  have h20 := F.complete 2 0
  have h21 := F.complete 2 1
  have h22 := F.complete 2 2
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  linear_combination -(M (Pi.single 0 1) 0 * h00 + M (Pi.single 1 1) 0 * h01 +
    M (Pi.single 2 1) 0 * h02 + M (Pi.single 0 1) 1 * h10 + M (Pi.single 1 1) 1 * h11 +
    M (Pi.single 2 1) 1 * h12 + M (Pi.single 0 1) 2 * h20 + M (Pi.single 1 1) 2 * h21 +
    M (Pi.single 2 1) 2 * h22)

/-- `⟨∇ × M, u ⨯₃ v⟩ = ⟨M u, v⟩ - ⟨M v, u⟩` (no constraint on `u, v`). -/
lemma curlVec_dot_cross (M : V3 →L[ℝ] V3) (u v : V3) :
    curlVec M ⬝ᵥ (u ⨯₃ v) = M u ⬝ᵥ v - M v ⬝ᵥ u := by
  rw [clm_dot3, clm_dot3, dot3, cross_apply]
  simp [curlVec, Fin.sum_univ_three]
  ring

/-- In a frame `(u, v, x)`: `div_S b(x) = ⟨Db u, u⟩ + ⟨Db v, v⟩`. -/
lemma Frame.divA_eq {u v x : V3} (F : Frame u v x) (b : V3 → V3) :
    divA b x = fderiv ℝ b x u ⬝ᵥ u + fderiv ℝ b x v ⬝ᵥ v := by
  rw [divA, F.trace_eq]; ring

/-- In a frame `(u, v, x)`: `curl_S b(x) = ⟨Db u, v⟩ - ⟨Db v, u⟩`. -/
lemma Frame.curlA_eq {u v x : V3} (F : Frame u v x) (b : V3 → V3) :
    curlA b x = fderiv ℝ b x u ⬝ᵥ v - fderiv ℝ b x v ⬝ᵥ u := by
  rw [curlA, ← F.hx, curlVec_dot_cross]

/-- The coordinate divergence is the ambient one. -/
lemma divS_eq_divA (b : V3 → V3) (θ φ : ℝ) : divS b θ φ = divA b (nVec θ φ) := by
  rw [(frameS θ φ).divA_eq]; rfl

/-- The coordinate curl is the ambient one. -/
lemma curlS_eq_curlA (b : V3 → V3) (θ φ : ℝ) : curlS b θ φ = curlA b (nVec θ φ) := by
  rw [(frameS θ φ).curlA_eq]; rfl

/-- A unit tangent vector `u` at `x` completes to the oriented frame `(u, x ⨯₃ u, x)`. -/
lemma frame_of_tangent {x u : V3} (hx : x ⬝ᵥ x = 1) (hu : u ⬝ᵥ u = 1) (hxu : x ⬝ᵥ u = 0) :
    Frame u (x ⨯₃ u) x where
  hu := hu
  hv := by rw [cross_dot_cross, hx, hu, hxu, dotProduct_comm u x, hxu]; ring
  huv := dot_cross_self x u
  hx := by rw [cross_cross_eq_smul_sub_smul', hu, hxu]; simp

/-- Every point of the sphere has a unit tangent vector. -/
lemma exists_unit_tangent {x : V3} (hx : x ⬝ᵥ x = 1) : ∃ u : V3, u ⬝ᵥ u = 1 ∧ x ⬝ᵥ u = 0 := by
  have hx' : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by rwa [dot3] at hx
  by_cases h : x 1 * x 1 + x 2 * x 2 = 0
  · have h1 : x 1 = 0 := by nlinarith [mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
    refine ⟨![0, 1, 0], ?_, ?_⟩
    · rw [dot3]; simp
    · rw [dot3]; simp [h1]
  · have hpos : 0 < x 1 * x 1 + x 2 * x 2 :=
      lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Ne.symm h)
    set r := Real.sqrt (x 1 * x 1 + x 2 * x 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hrne : r ≠ 0 := hr0.ne'
    have hr2 : r * r = x 1 * x 1 + x 2 * x 2 := Real.mul_self_sqrt hpos.le
    have hw : (![0, x 2, -x 1] : V3) ⬝ᵥ ![0, x 2, -x 1] = r * r := by
      rw [dot3, hr2]; simp; ring
    refine ⟨r⁻¹ • ![0, x 2, -x 1], ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul,
        show r⁻¹ * (r⁻¹ * (r * r)) = (r⁻¹ * r) * (r⁻¹ * r) by ring, inv_mul_cancel₀ hrne,
        one_mul]
    · have hxw : x ⬝ᵥ ![0, x 2, -x 1] = 0 := by rw [dot3]; simp; ring
      rw [dotProduct_smul, hxw, smul_zero]

/-! ## Derivatives along great circles -/

section GreatCircle

variable {b : V3 → V3} (hb : ContDiff ℝ 2 b)
include hb

/-- The great-circle derivative of `div_S b` at `x` in the direction `e`. -/
def ddivA (b : V3 → V3) (x e : V3) : ℝ :=
  (∑ i, fderiv ℝ (fderiv ℝ b) x e (Pi.single i 1) i) -
    ((fderiv ℝ (fderiv ℝ b) x e x + fderiv ℝ b x e) ⬝ᵥ x + fderiv ℝ b x x ⬝ᵥ e)

/-- The great-circle derivative of `curl_S b` at `x` in the direction `e`. -/
def dcurlA (b : V3 → V3) (x e : V3) : ℝ :=
  curlVec (fderiv ℝ (fderiv ℝ b) x e) ⬝ᵥ x + curlVec (fderiv ℝ b x) ⬝ᵥ e

omit hb in
lemma hasDerivAt_gc_zero (x e : V3) : HasDerivAt (gc x e) e 0 := by
  have := hasDerivAt_gc x e 0
  simpa using this

lemma hasDerivAt_fderiv_gc (x e : V3) (w : V3) :
    HasDerivAt (fun t => fderiv ℝ b (gc x e t) w) (fderiv ℝ (fderiv ℝ b) x e w) 0 := by
  have := hasDerivAt_fderiv_comp hb (hasDerivAt_gc_zero x e) (hasDerivAt_const (0:ℝ) w)
  simpa [gc_zero] using this

omit hb in
lemma hasDerivAt_curlVec {c : ℝ → V3 →L[ℝ] V3} {c' : V3 →L[ℝ] V3} {t : ℝ}
    (hc : ∀ w, HasDerivAt (fun t => c t w) (c' w) t) :
    HasDerivAt (fun t => curlVec (c t)) (curlVec c') t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact ((hasDerivAt_pi.1 (hc _)) 2).sub ((hasDerivAt_pi.1 (hc _)) 1)
  · exact ((hasDerivAt_pi.1 (hc _)) 0).sub ((hasDerivAt_pi.1 (hc _)) 2)
  · exact ((hasDerivAt_pi.1 (hc _)) 1).sub ((hasDerivAt_pi.1 (hc _)) 0)

/-- `t ↦ div_S b(γ(t))` has derivative `ddivA b x e` at `t = 0` along `γ = gc x e`. -/
lemma hasDerivAt_divA_gc (x e : V3) :
    HasDerivAt (fun t => divA b (gc x e t)) (ddivA b x e) 0 := by
  have hs : ∀ i : Fin 3, HasDerivAt (fun t => fderiv ℝ b (gc x e t) (Pi.single i 1) i)
      (fderiv ℝ (fderiv ℝ b) x e (Pi.single i 1) i) 0 := fun i =>
    hasDerivAt_pi.1 (hasDerivAt_fderiv_gc hb x e (Pi.single i 1)) i
  have h2 := hasDerivAt_fderiv_comp hb (hasDerivAt_gc_zero x e) (hasDerivAt_gc_zero x e)
  have h3 := hasDerivAt_dot h2 (hasDerivAt_gc_zero x e)
  have h := (((hs 0).add (hs 1)).add (hs 2)).sub h3
  simp only [gc_zero] at h
  unfold divA ddivA
  simp only [Fin.sum_univ_three]
  exact h

/-- `t ↦ curl_S b(γ(t))` has derivative `dcurlA b x e` at `t = 0` along `γ = gc x e`. -/
lemma hasDerivAt_curlA_gc (x e : V3) :
    HasDerivAt (fun t => curlA b (gc x e t)) (dcurlA b x e) 0 := by
  have h1 : HasDerivAt (fun t => curlVec (fderiv ℝ b (gc x e t)))
      (curlVec (fderiv ℝ (fderiv ℝ b) x e)) 0 :=
    hasDerivAt_curlVec fun w => hasDerivAt_fderiv_gc hb x e w
  have h := hasDerivAt_dot h1 (hasDerivAt_gc_zero x e)
  simp only [gc_zero] at h
  exact h

end GreatCircle

/-! ## A second-derivative test -/

/-- If `g` is maximal at `0`, `g' = g'` everywhere and `g'` has derivative `A` at `0`, then
`A ≤ 0`. -/
lemma deriv2_nonpos_of_isMax {g g' : ℝ → ℝ} {A : ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' A 0) (hmax : ∀ t, g t ≤ g 0) : A ≤ 0 := by
  have hz : g' 0 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) (hg 0)
  by_contra hA
  push Not at hA
  have hsl := hg'.tendsto_slope_zero_right
  simp only [zero_add, hz, sub_zero, smul_eq_mul] at hsl
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), A / 2 < t⁻¹ * g' t :=
    hsl.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hεs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hpos : ∀ t ∈ Ioo (0:ℝ) ε, 0 < g' t := fun t ht => by
    have h1 : A / 2 < t⁻¹ * g' t := hεs ht
    have ht0 : 0 < t := ht.1
    have : 0 < t⁻¹ * g' t := lt_trans (by linarith) h1
    have := (mul_pos_iff_of_pos_left (inv_pos.2 ht0)).1 this
    exact this
  have hε' : (0:ℝ) < ε := hε
  have hε2 : (0:ℝ) < ε / 2 := by linarith
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope g g' hε2
    (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => hg t)
  have hc' : c ∈ Ioo (0:ℝ) ε := ⟨hc.1, by linarith [hc.2]⟩
  have hgc := hpos c hc'
  rw [hcs] at hgc
  have : 0 < g (ε / 2) - g 0 := by
    have := (div_pos_iff.1 hgc)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · simpa using h1
    · linarith
  linarith [hmax (ε / 2)]

/-! ## The maximum principle -/

section Maximum

variable {b : V3 → V3} (hb : ContDiff ℝ 2 b)
  (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
include hb htan

omit htan in
/-- The two great-circle tests at a maximum of `|b|²`: for a unit tangent `e` at the maximum
point, `⟨Db e, b⟩ = 0` and `⟨D²b(e,e) - Db n₀, b⟩ + |Db e|² ≤ 0`. -/
lemma great_circle_tests {n₀ e : V3} (hn₀ : n₀ ∈ S2)
    (hmax : ∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) (he : e ⬝ᵥ e = 1) (hne : n₀ ⬝ᵥ e = 0) :
    fderiv ℝ b n₀ e ⬝ᵥ b n₀ = 0 ∧
      (fderiv ℝ (fderiv ℝ b) n₀ e e - fderiv ℝ b n₀ n₀) ⬝ᵥ b n₀ +
        fderiv ℝ b n₀ e ⬝ᵥ fderiv ℝ b n₀ e ≤ 0 := by
  have hn : n₀ ⬝ᵥ n₀ = 1 := hn₀
  have hdb := (contDiff_one_of_two hb).differentiable one_ne_zero
  set γ := gc n₀ e with hγ
  set γ' : ℝ → V3 := fun t => -sin t • n₀ + cos t • e with hγ'
  have hbγ : ∀ t, HasDerivAt (fun t => b (γ t)) (fderiv ℝ b (γ t) (γ' t)) t := fun t =>
    (hdb (γ t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gc n₀ e t)
  set g : ℝ → ℝ := fun t => b (γ t) ⬝ᵥ b (γ t) with hg
  set g' : ℝ → ℝ := fun t => 2 * (fderiv ℝ b (γ t) (γ' t) ⬝ᵥ b (γ t)) with hg'
  have hgd : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have := hasDerivAt_dot (hbγ t) (hbγ t)
    convert this using 1
    rw [hg', dotProduct_comm (b (γ t))]; ring
  have hmaxg : ∀ t, g t ≤ g 0 := fun t => by
    simp only [hg, hγ, gc_zero]
    exact hmax _ (gc_unit hn he hne t)
  have hγ0 : γ' 0 = e := by simp [hγ']
  have h2 := hasDerivAt_fderiv_comp hb (hasDerivAt_gc n₀ e 0) (hasDerivAt_gc' n₀ e 0)
  have hg'd := (hasDerivAt_dot h2 (hbγ 0)).const_mul 2
  simp only [gc_zero] at hg'd
  rw [show (-sin 0 • n₀ + cos 0 • e) = e by simp] at hg'd
  have hA := deriv2_nonpos_of_isMax hgd hg'd hmaxg
  have hz : g' 0 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmaxg) (hgd 0)
  simp only [hg', hγ, gc_zero, hγ0] at hz
  refine ⟨by linarith, ?_⟩
  have hsub : fderiv ℝ (fderiv ℝ b) n₀ e e + fderiv ℝ b n₀ (-n₀) =
      fderiv ℝ (fderiv ℝ b) n₀ e e - fderiv ℝ b n₀ n₀ := by
    rw [map_neg, sub_eq_add_neg]
  rw [hsub] at hA
  simp only [hγ, gc_zero, hγ0] at hA
  linarith

/-- **The Weitzenböck–Bochner inequality at a maximum (`eq:boch`).** If `|b|²` is maximal on the
sphere at `n₀`, `(e₁, e₂, n₀)` is an oriented frame and `b(n₀) = d e₁` with `d ≥ 0`, then
`d² + F² + C² + d(∂_{e₁}F - ∂_{e₂}C) ≤ 0`, where `F = div_S b(n₀)`, `C = curl_S b(n₀)` and the
derivatives are taken along the great circles. -/
theorem bochner_at_max {n₀ e₁ e₂ : V3} {d : ℝ} (hn₀ : n₀ ∈ S2)
    (hmax : ∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) (F : Frame e₁ e₂ n₀) (hbe : b n₀ = d • e₁)
    (hd : 0 ≤ d) :
    d ^ 2 + divA b n₀ ^ 2 + curlA b n₀ ^ 2 + d * (ddivA b n₀ e₁ - dcurlA b n₀ e₂) ≤ 0 := by
  have hn : n₀ ⬝ᵥ n₀ = 1 := hn₀
  have hdb := (contDiff_one_of_two hb).differentiable one_ne_zero n₀
  have hne₁ : n₀ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm]; exact F.hux
  have hne₂ : n₀ ⬝ᵥ e₂ = 0 := by rw [dotProduct_comm]; exact F.hvx
  have he₂₁ : e₂ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm]; exact F.huv
  have F' : Frame n₀ e₁ e₂ := by
    refine ⟨hn, F.hu, hne₁, ?_⟩
    rw [← F.hx, cross_cross_eq_smul_sub_smul, F.hu, he₂₁]; simp
  obtain ⟨t₁a, t₁b⟩ := great_circle_tests hb hn₀ hmax F.hu hne₁
  obtain ⟨t₂a, t₂b⟩ := great_circle_tests hb hn₀ hmax F.hv hne₂
  -- tangency, differentiated along `e₁` and `e₂`
  have hb1 : b n₀ ⬝ᵥ e₁ = d := by rw [hbe, smul_dotProduct, F.hu, smul_eq_mul, mul_one]
  have hb2 : b n₀ ⬝ᵥ e₂ = 0 := by rw [hbe, smul_dotProduct, F.huv, smul_eq_mul, mul_zero]
  have hm31 : fderiv ℝ b n₀ e₁ ⬝ᵥ n₀ = -d := by
    rw [tangent_deriv htan hdb hn F.hu hne₁, hb1]
  have hm32 : fderiv ℝ b n₀ e₂ ⬝ᵥ n₀ = 0 := by
    rw [tangent_deriv htan hdb hn F.hv hne₂, hb2, neg_zero]
  -- frame expressions of the sources and of their great-circle derivatives
  have hF := F.divA_eq b
  have hC := F.curlA_eq b
  have hnF : ddivA b n₀ e₁ = fderiv ℝ (fderiv ℝ b) n₀ e₁ e₁ ⬝ᵥ e₁ +
      fderiv ℝ (fderiv ℝ b) n₀ e₁ e₂ ⬝ᵥ e₂ - fderiv ℝ b n₀ e₁ ⬝ᵥ n₀ -
      fderiv ℝ b n₀ n₀ ⬝ᵥ e₁ := by
    rw [ddivA, F.trace_eq, add_dotProduct]; ring
  have hc1 : curlVec (fderiv ℝ (fderiv ℝ b) n₀ e₂) ⬝ᵥ n₀ =
      fderiv ℝ (fderiv ℝ b) n₀ e₂ e₁ ⬝ᵥ e₂ - fderiv ℝ (fderiv ℝ b) n₀ e₂ e₂ ⬝ᵥ e₁ := by
    have := curlVec_dot_cross (fderiv ℝ (fderiv ℝ b) n₀ e₂) e₁ e₂
    rwa [F.hx] at this
  have hc2 : curlVec (fderiv ℝ b n₀) ⬝ᵥ e₂ =
      fderiv ℝ b n₀ n₀ ⬝ᵥ e₁ - fderiv ℝ b n₀ e₁ ⬝ᵥ n₀ := by
    have := curlVec_dot_cross (fderiv ℝ b n₀) n₀ e₁
    rwa [F'.hx] at this
  have hmC : dcurlA b n₀ e₂ = fderiv ℝ (fderiv ℝ b) n₀ e₂ e₁ ⬝ᵥ e₂ -
      fderiv ℝ (fderiv ℝ b) n₀ e₂ e₂ ⬝ᵥ e₁ +
      (fderiv ℝ b n₀ n₀ ⬝ᵥ e₁ - fderiv ℝ b n₀ e₁ ⬝ᵥ n₀) := by
    rw [dcurlA, hc1, hc2]
  have hsym : fderiv ℝ (fderiv ℝ b) n₀ e₁ e₂ = fderiv ℝ (fderiv ℝ b) n₀ e₂ e₁ :=
    fderiv2_symm hb n₀ e₁ e₂
  -- Parseval for `Db e₁`, `Db e₂`, and `b = d e₁`
  have hp1 := F.dot_eq (fderiv ℝ b n₀ e₁) (fderiv ℝ b n₀ e₁)
  have hp2 := F.dot_eq (fderiv ℝ b n₀ e₂) (fderiv ℝ b n₀ e₂)
  have hbe' : ∀ w : V3, w ⬝ᵥ b n₀ = d * (w ⬝ᵥ e₁) := fun w => by
    rw [hbe, dotProduct_smul, smul_eq_mul]
  rw [hbe'] at t₁a t₂a
  rw [hbe', sub_dotProduct] at t₁b t₂b
  rw [hF, hC, hnF, hmC, hsym, hm31]
  rw [hm31] at hp1
  rw [hm32] at hp2
  rcases hd.lt_or_eq with hdpos | hd0
  · -- at a positive maximum the first-order conditions kill `H₁₁` and `H₁₂`
    have h11 : fderiv ℝ b n₀ e₁ ⬝ᵥ e₁ = 0 := by
      rcases mul_eq_zero.1 t₁a with h | h
      · exact absurd h hdpos.ne'
      · exact h
    have h12 : fderiv ℝ b n₀ e₂ ⬝ᵥ e₁ = 0 := by
      rcases mul_eq_zero.1 t₂a with h | h
      · exact absurd h hdpos.ne'
      · exact h
    rw [h11] at hp1 ⊢
    rw [h12] at hp2 ⊢
    nlinarith [t₁b, t₂b, hp1, hp2]
  · -- `d = 0`: then `b ≡ 0` on the sphere, and all tangential derivatives vanish
    subst hd0
    have hzero : ∀ x ∈ S2, b x = 0 := fun x hx => by
      have h1 := hmax x hx
      rw [hbe, zero_smul, dotProduct_zero] at h1
      exact eq_zero_of_dot_self_le h1
    have hD : ∀ e : V3, e ⬝ᵥ e = 1 → n₀ ⬝ᵥ e = 0 → fderiv ℝ b n₀ e = 0 := fun e he hne => by
      have hdb' : DifferentiableAt ℝ b (gc n₀ e 0) := by rwa [gc_zero]
      have h1 := hdb'.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_gc_zero n₀ e)
      rw [gc_zero] at h1
      have h0 : (b ∘ gc n₀ e) = fun _ => (0 : V3) :=
        funext fun t => hzero _ (gc_unit hn he hne t)
      rw [h0] at h1
      exact h1.unique (hasDerivAt_const _ _)
    rw [hD e₁ F.hu hne₁, hD e₂ F.hv hne₂]
    simp

/-- **`BochnerMax` from a sphere vector field.** For every ambient `C²` field `b` tangent to the
unit sphere whose spherical divergence and curl have great-circle derivatives bounded by `M_E`
(in the sense `|∂_u F| + |∂_v C| ≤ M_E` for unit tangent `u, v`), there is a maximum point `n₀`
of `|b|²`, an oriented frame `(e₁, e₂, n₀)` with `b(n₀) = |b(n₀)| e₁`, and a genuine
`BochnerFit.BochnerMax` record with `d = |b(n₀)| = max |b|`, `F = div_S b(n₀)`,
`C = curl_S b(n₀)`, `n_F = ∂_{e₁}F`, `m_C = ∂_{e₂}C` and `F_ϑ = C_ϑ = 0`. -/
theorem exists_bochnerMax_of_sphere_vectorField {ME : ℝ}
    (hME : ∀ x ∈ S2, ∀ u v : V3, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → x ⬝ᵥ u = 0 → x ⬝ᵥ v = 0 →
      ∀ F' C' : ℝ, HasDerivAt (fun t => divA b (gc x u t)) F' 0 →
        HasDerivAt (fun t => curlA b (gc x v t)) C' 0 → |F'| + |C'| ≤ ME) :
    ∃ n₀ ∈ S2, (∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀) ∧
      ∃ e₁ e₂ : V3, Frame e₁ e₂ n₀ ∧ b n₀ = Real.sqrt (b n₀ ⬝ᵥ b n₀) • e₁ ∧
        BochnerFit.BochnerMax (Real.sqrt (b n₀ ⬝ᵥ b n₀)) (divA b n₀) (curlA b n₀)
          (ddivA b n₀ e₁) (dcurlA b n₀ e₂) 0 0 ME := by
  have hcont : ContinuousOn (fun x => b x ⬝ᵥ b x) S2 :=
    (hb.continuous.dotProduct hb.continuous).continuousOn
  obtain ⟨n₀, hn₀, hmax⟩ := isCompact_S2.exists_isMaxOn ⟨_, north_mem_S2⟩ hcont
  have hmax' : ∀ x ∈ S2, b x ⬝ᵥ b x ≤ b n₀ ⬝ᵥ b n₀ := fun x hx => hmax hx
  have hn : n₀ ⬝ᵥ n₀ = 1 := hn₀
  set d := Real.sqrt (b n₀ ⬝ᵥ b n₀) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hsq : b n₀ ⬝ᵥ b n₀ = d * d := by
    rw [hd, Real.mul_self_sqrt (dot_self_nonneg' _)]
  -- choose the frame
  obtain ⟨e₁, he₁, hne₁, hbe⟩ : ∃ e₁ : V3, e₁ ⬝ᵥ e₁ = 1 ∧ n₀ ⬝ᵥ e₁ = 0 ∧ b n₀ = d • e₁ := by
    rcases hd0.lt_or_eq with hdpos | hdz
    · refine ⟨d⁻¹ • b n₀, ?_, ?_, ?_⟩
      · rw [smul_dotProduct, dotProduct_smul, hsq, smul_eq_mul, smul_eq_mul]; field_simp
      · rw [dotProduct_smul, dotProduct_comm, htan _ hn, smul_zero]
      · rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
    · obtain ⟨u, hu, hxu⟩ := exists_unit_tangent hn
      refine ⟨u, hu, hxu, ?_⟩
      rw [← hdz, zero_smul]
      apply eq_zero_of_dot_self_le
      rw [hsq, ← hdz, mul_zero]
  have F := frame_of_tangent hn he₁ hne₁
  refine ⟨n₀, hn₀, hmax', e₁, n₀ ⨯₃ e₁, F, hbe, ⟨hd0, ?_, ?_⟩⟩
  · have := bochner_at_max hb htan hn₀ hmax' F hbe hd0
    linarith
  · have hne₂ : n₀ ⬝ᵥ (n₀ ⨯₃ e₁) = 0 := dot_self_cross n₀ e₁
    have := hME n₀ hn₀ e₁ (n₀ ⨯₃ e₁) he₁ F.hv hne₁ hne₂ _ _ (hasDerivAt_divA_gc hb n₀ e₁)
      (hasDerivAt_curlA_gc hb n₀ (n₀ ⨯₃ e₁))
    simpa using this

/-- **A universal bound for tangent fields on `S²`.** Under the hypotheses of
`exists_bochnerMax_of_sphere_vectorField`, `|b(x)| ≤ 3 M_E` everywhere on the sphere. -/
theorem sphere_field_bound {ME : ℝ}
    (hME : ∀ x ∈ S2, ∀ u v : V3, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → x ⬝ᵥ u = 0 → x ⬝ᵥ v = 0 →
      ∀ F' C' : ℝ, HasDerivAt (fun t => divA b (gc x u t)) F' 0 →
        HasDerivAt (fun t => curlA b (gc x v t)) C' 0 → |F'| + |C'| ≤ ME) :
    ∀ x ∈ S2, Real.sqrt (b x ⬝ᵥ b x) ≤ 3 * ME := by
  obtain ⟨n₀, -, hmax, e₁, e₂, -, -, hB⟩ := exists_bochnerMax_of_sphere_vectorField hb htan hME
  intro x hx
  exact le_trans (Real.sqrt_le_sqrt (hmax x hx)) (BochnerFit.bochner_d_le hB)

end Maximum

end

end NullPenrose.SphereCalculus
