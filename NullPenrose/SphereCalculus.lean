module

public import NullPenrose.BochnerFit

/-!
# Calculus on the unit sphere `S² ⊂ ℝ³`

Mathlib has no Stokes or Weitzenböck theorem on Riemannian manifolds, but on the unit
two-sphere the three sphere identities used by the manuscript reduce to two-variable calculus
and `ℝ³` vector algebra, and are proved here unconditionally.

* **Frame and sky measure.** Spherical coordinates `(θ, φ)`, the unit normal `nVec`, the
  orthonormal tangent frame `(eθ, eφ)` with `eθ ⨯₃ eφ = nVec`, their derivatives, and the
  normalized sky measure `skyProb` with density `sin θ / (4π)` on `[0, π] × [0, 2π]`, a
  probability measure.
* **Stokes on `S²`.** In coordinates, `∫∫ (∂_θ P + ∂_φ W) = 0` when `P` vanishes at the poles and
  `W` is `2π`-periodic (`stokes_coord`). For an ambient `C¹` field `b` tangent to the sphere,
  `sin θ · div_S b = ∂_θ(sin θ ⟨b, eθ⟩) + ∂_φ ⟨b, eφ⟩` (`hasDerivAt_flux_θ`,
  `hasDerivAt_flux_φ`), hence the sky means of the spherical divergence and of the spherical
  curl vanish (`stokes_div`, `stokes_curl`).
* **Area pull-back (`eq:bochnerint`, eq. (53)).** For a `C²` family `Φ` of maps into the unit
  sphere, `∂_t⟨Φ, Φ_θ ⨯₃ Φ_φ⟩ = ∂_θ⟨Φ, Φ_t ⨯₃ Φ_φ⟩ + ∂_φ⟨Φ, Φ_θ ⨯₃ Φ_t⟩`
  (`homotopy_identity`), and a homotopy from the identity that fixes the poles and is
  `2π`-periodic keeps the normalized pulled-back area equal to `1` (`degree_one`).
* **Bochner maximum principle (`eq:boch`).** At a maximum `n₀` of `|b|²` on `S²`, for a `C²`
  tangent field `b`, `d² + F² + C² + d(∂_{e₁}F - ∂_{e₂}C) ≤ 0`, where `F, C` are the spherical
  divergence and curl (`bochner_at_max`); this produces a genuine `BochnerFit.BochnerMax`
  record (`exists_bochnerMax_of_sphere_vectorField`).
-/

@[expose] public section

namespace NullPenrose.SphereCalculus

noncomputable section

open Real MeasureTheory Set Filter Topology intervalIntegral Matrix

/-- Ambient `ℝ³`, with the dot product `⬝ᵥ` and the cross product `⨯₃`. -/
abbrev V3 := Fin 3 → ℝ

/-! ## Vector algebra in `ℝ³` -/

lemma dot3 (u v : V3) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

lemma dot_self_nonneg' (w : V3) : 0 ≤ w ⬝ᵥ w := by
  rw [dot3]; nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

lemma eq_zero_of_dot_self_le {w : V3} (h : w ⬝ᵥ w ≤ 0) : w = 0 := by
  rw [dot3] at h
  have q0 := mul_self_nonneg (w 0)
  have q1 := mul_self_nonneg (w 1)
  have q2 := mul_self_nonneg (w 2)
  have h0 : w 0 = 0 := by nlinarith
  have h1 : w 1 = 0 := by nlinarith
  have h2 : w 2 = 0 := by nlinarith
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The scalar triple product `⟨u, v ⨯₃ w⟩`. -/
def triple (u v w : V3) : ℝ := u ⬝ᵥ (v ⨯₃ w)

lemma triple_apply (u v w : V3) : triple u v w =
    u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) +
      u 2 * (v 0 * w 1 - v 1 * w 0) := by
  rw [triple, cross_apply, dot3]; simp

lemma triple_swap12 (u v w : V3) : triple v u w = -triple u v w := by
  simp only [triple_apply]; ring

lemma triple_swap23 (u v w : V3) : triple u w v = -triple u v w := by
  simp only [triple_apply]; ring

lemma triple_swap13 (u v w : V3) : triple w v u = -triple u v w := by
  simp only [triple_apply]; ring

/-- Cramer's identity: `|u|² ⟨v, w ⨯₃ x⟩ = ⟨u,v⟩⟨u, w ⨯₃ x⟩ + ⟨u,w⟩⟨v, u ⨯₃ x⟩ + ⟨u,x⟩⟨v, w ⨯₃ u⟩`. -/
lemma cramer (u v w x : V3) : (u ⬝ᵥ u) * triple v w x =
    (u ⬝ᵥ v) * triple u w x + (u ⬝ᵥ w) * triple v u x + (u ⬝ᵥ x) * triple v w u := by
  simp only [triple_apply, dot3]; ring

/-- Three vectors orthogonal to a unit vector are coplanar. -/
lemma triple_eq_zero_of_orth {u v w x : V3} (hu : u ⬝ᵥ u = 1) (hv : u ⬝ᵥ v = 0)
    (hw : u ⬝ᵥ w = 0) (hx : u ⬝ᵥ x = 0) : triple v w x = 0 := by
  have h := cramer u v w x
  rw [hu, hv, hw, hx] at h
  linarith

lemma hasDerivAt_dot {u v : ℝ → V3} {u' v' : V3} {t : ℝ} (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) : HasDerivAt (fun t => u t ⬝ᵥ v t) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hu' := hasDerivAt_pi.1 hu
  have hv' := hasDerivAt_pi.1 hv
  have h := (((hu' 0).mul (hv' 0)).add ((hu' 1).mul (hv' 1))).add ((hu' 2).mul (hv' 2))
  simp only [dot3]
  convert h using 1; ring

lemma hasDerivAt_triple {u v w : ℝ → V3} {u' v' w' : V3} {t : ℝ} (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => triple (u t) (v t) (w t))
      (triple u' (v t) (w t) + triple (u t) v' (w t) + triple (u t) (v t) w') t := by
  have hu' := hasDerivAt_pi.1 hu
  have hv' := hasDerivAt_pi.1 hv
  have hw' := hasDerivAt_pi.1 hw
  simp only [triple_apply]
  have h := (((hu' 0).mul (((hv' 1).mul (hw' 2)).sub ((hv' 2).mul (hw' 1)))).add
    ((hu' 1).mul (((hv' 2).mul (hw' 0)).sub ((hv' 0).mul (hw' 2))))).add
    ((hu' 2).mul (((hv' 0).mul (hw' 1)).sub ((hv' 1).mul (hw' 0))))
  convert h using 1
  simp only [Pi.mul_apply, Pi.sub_apply]; ring

/-- A continuous linear endomorphism of `ℝ³` in coordinates. -/
lemma clm_apply3 (M : V3 →L[ℝ] V3) (u : V3) :
    M u = u 0 • M (Pi.single 0 1) + u 1 • M (Pi.single 1 1) + u 2 • M (Pi.single 2 1) := by
  have hu : u = u 0 • (Pi.single 0 1 : V3) + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul]

/-- `⟨M u, v⟩` as a polynomial in the nine matrix entries `M_{ij} = (M e_j)_i`. -/
lemma clm_dot3 (M : V3 →L[ℝ] V3) (u v : V3) : M u ⬝ᵥ v =
    ∑ i : Fin 3, ∑ j : Fin 3, M (Pi.single j 1) i * u j * v i := by
  rw [clm_apply3 M u]
  simp only [dot3, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Multilinearity of the triple product -/

lemma triple_smul_left (c : ℝ) (u v w : V3) : triple (c • u) v w = c * triple u v w := by
  simp only [triple_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma triple_smul_mid (c : ℝ) (u v w : V3) : triple u (c • v) w = c * triple u v w := by
  simp only [triple_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma triple_smul_right (c : ℝ) (u v w : V3) : triple u v (c • w) = c * triple u v w := by
  simp only [triple_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma triple_add_mid (u v v' w : V3) : triple u (v + v') w = triple u v w + triple u v' w := by
  simp only [triple_apply, Pi.add_apply]; ring

lemma triple_add_right (u v w w' : V3) : triple u v (w + w') = triple u v w + triple u v w' := by
  simp only [triple_apply, Pi.add_apply]; ring

lemma triple_zero_right (u v : V3) : triple u v 0 = 0 := by
  simp [triple_apply]

lemma cont_triple {X : Type*} [TopologicalSpace X] {A B C : X → V3} (hA : Continuous A)
    (hB : Continuous B) (hC : Continuous C) : Continuous fun p => triple (A p) (B p) (C p) := by
  simp only [triple_apply]
  have hA' := continuous_pi_iff.1 hA
  have hB' := continuous_pi_iff.1 hB
  have hC' := continuous_pi_iff.1 hC
  fun_prop

/-! ## Oriented orthonormal frames

All pointwise sphere algebra below is done in the coordinates of an oriented orthonormal frame
`(u, v, x)`: `w = ⟨w,u⟩u + ⟨w,v⟩v + ⟨w,x⟩x`, and the triple product is the `3 × 3` determinant
of the frame coordinates. -/

/-- The outer product of a cross product (a Gram identity, valid for all `a, b`). -/
lemma cross_outer (a b : V3) (i j : Fin 3) : (a ⨯₃ b) i * (a ⨯₃ b) j =
    ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) * (if i = j then 1 else 0) - (b ⬝ᵥ b) * (a i * a j) -
      (a ⬝ᵥ a) * (b i * b j) + (a ⬝ᵥ b) * (a i * b j + a j * b i) := by
  fin_cases i <;> fin_cases j <;> simp [cross_apply, dot3] <;> ring

/-- An oriented orthonormal frame `(u, v, x)` of `ℝ³`: `u, v` orthonormal and `x = u ⨯₃ v`. -/
structure Frame (u v x : V3) : Prop where
  hu : u ⬝ᵥ u = 1
  hv : v ⬝ᵥ v = 1
  huv : u ⬝ᵥ v = 0
  hx : u ⨯₃ v = x

namespace Frame

variable {u v x : V3} (F : Frame u v x)
include F

lemma hux : u ⬝ᵥ x = 0 := by rw [← F.hx]; exact dot_self_cross u v

lemma hvx : v ⬝ᵥ x = 0 := by rw [← F.hx]; exact dot_cross_self u v

lemma hxx : x ⬝ᵥ x = 1 := by
  rw [← F.hx, cross_dot_cross, F.hu, F.hv, dotProduct_comm v u, F.huv]; ring

lemma triple_uvx : triple u v x = 1 := by
  rw [triple, triple_product_permutation, triple_product_permutation, F.hx, F.hxx]

/-- Completeness of the frame: `u uᵀ + v vᵀ + x xᵀ = Id`. -/
lemma complete (i j : Fin 3) : u i * u j + v i * v j + x i * x j = if i = j then 1 else 0 := by
  rw [← F.hx, cross_outer, F.hu, F.hv, F.huv]
  split_ifs <;> ring

lemma decomp_apply (p : V3) (i : Fin 3) :
    p i = (p ⬝ᵥ u) * u i + (p ⬝ᵥ v) * v i + (p ⬝ᵥ x) * x i := by
  have h0 := F.complete i 0
  have h1 := F.complete i 1
  have h2 := F.complete i 2
  simp only [dot3]
  fin_cases i <;> simp at h0 h1 h2 ⊢ <;> linear_combination -(p 0 * h0 + p 1 * h1 + p 2 * h2)

/-- Every vector is the sum of its frame components. -/
lemma decomp (p : V3) : p = (p ⬝ᵥ u) • u + (p ⬝ᵥ v) • v + (p ⬝ᵥ x) • x := by
  ext i; rw [F.decomp_apply p i]; simp

/-- Parseval in the frame. -/
lemma dot_eq (p q : V3) :
    p ⬝ᵥ q = (p ⬝ᵥ u) * (q ⬝ᵥ u) + (p ⬝ᵥ v) * (q ⬝ᵥ v) + (p ⬝ᵥ x) * (q ⬝ᵥ x) := by
  conv_lhs => rw [dot3 p q, F.decomp_apply p 0, F.decomp_apply p 1, F.decomp_apply p 2]
  rw [dot3 q u, dot3 q v, dot3 q x]; ring

/-- The triple product is the determinant of the frame coordinates. -/
lemma triple_eq (p q r : V3) : triple p q r =
    (p ⬝ᵥ u) * ((q ⬝ᵥ v) * (r ⬝ᵥ x) - (q ⬝ᵥ x) * (r ⬝ᵥ v)) -
      (p ⬝ᵥ v) * ((q ⬝ᵥ u) * (r ⬝ᵥ x) - (q ⬝ᵥ x) * (r ⬝ᵥ u)) +
      (p ⬝ᵥ x) * ((q ⬝ᵥ u) * (r ⬝ᵥ v) - (q ⬝ᵥ v) * (r ⬝ᵥ u)) := by
  have key : triple p q r =
      ((p ⬝ᵥ u) * ((q ⬝ᵥ v) * (r ⬝ᵥ x) - (q ⬝ᵥ x) * (r ⬝ᵥ v)) -
        (p ⬝ᵥ v) * ((q ⬝ᵥ u) * (r ⬝ᵥ x) - (q ⬝ᵥ x) * (r ⬝ᵥ u)) +
        (p ⬝ᵥ x) * ((q ⬝ᵥ u) * (r ⬝ᵥ v) - (q ⬝ᵥ v) * (r ⬝ᵥ u))) * triple u v x := by
    rw [triple_apply p q r, triple_apply u v x, F.decomp_apply p 0, F.decomp_apply p 1,
      F.decomp_apply p 2, F.decomp_apply q 0, F.decomp_apply q 1, F.decomp_apply q 2,
      F.decomp_apply r 0, F.decomp_apply r 1, F.decomp_apply r 2]
    ring
  rw [key, F.triple_uvx, mul_one]

end Frame

/-! ## The spherical frame -/

/-- The unit normal `n(θ, φ)`. -/
def nVec (θ φ : ℝ) : V3 := ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- The unit tangent `eθ = ∂_θ n`. -/
def eθ (θ φ : ℝ) : V3 := ![cos θ * cos φ, cos θ * sin φ, -sin θ]

/-- The unit tangent `eφ = (sin θ)⁻¹ ∂_φ n`. -/
def eφ (_θ φ : ℝ) : V3 := ![-sin φ, cos φ, 0]

section Frame

variable (θ φ : ℝ)

lemma nVec_dot_self : nVec θ φ ⬝ᵥ nVec θ φ = 1 := by
  simp only [nVec, dot3]; simp
  nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq φ]

lemma eθ_dot_self : eθ θ φ ⬝ᵥ eθ θ φ = 1 := by
  simp only [eθ, dot3]; simp
  nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq φ]

lemma eφ_dot_self : eφ θ φ ⬝ᵥ eφ θ φ = 1 := by
  simp only [eφ, dot3]; simp
  nlinarith [sin_sq_add_cos_sq φ]

lemma nVec_dot_eθ : nVec θ φ ⬝ᵥ eθ θ φ = 0 := by
  simp only [nVec, eθ, dot3]; simp
  linear_combination (sin θ * cos θ) * sin_sq_add_cos_sq φ

lemma nVec_dot_eφ : nVec θ φ ⬝ᵥ eφ θ φ = 0 := by
  simp only [nVec, eφ, dot3]; simp; ring

lemma eθ_dot_eφ : eθ θ φ ⬝ᵥ eφ θ φ = 0 := by
  simp only [eθ, eφ, dot3]; simp; ring

lemma eθ_cross_eφ : eθ θ φ ⨯₃ eφ θ φ = nVec θ φ := by
  ext i; fin_cases i <;> simp [eθ, eφ, nVec, cross_apply]
  linear_combination cos θ * sin_sq_add_cos_sq φ

lemma hasDerivAt_nVec_θ : HasDerivAt (fun θ => nVec θ φ) (eθ θ φ) θ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert (hasDerivAt_sin θ).mul_const (cos φ) using 1 <;> simp [nVec, eθ]
  · convert (hasDerivAt_sin θ).mul_const (sin φ) using 1 <;> simp [nVec, eθ]
  · convert hasDerivAt_cos θ using 1 <;> simp [nVec, eθ]

lemma hasDerivAt_nVec_φ : HasDerivAt (fun φ => nVec θ φ) (sin θ • eφ θ φ) φ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert (hasDerivAt_cos φ).const_mul (sin θ) using 1 <;> simp [nVec, eφ]
  · convert (hasDerivAt_sin φ).const_mul (sin θ) using 1 <;> simp [nVec, eφ]
  · convert hasDerivAt_const φ (cos θ) using 1 <;> simp [nVec, eφ]

lemma hasDerivAt_eθ_θ : HasDerivAt (fun θ => eθ θ φ) (-nVec θ φ) θ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert (hasDerivAt_cos θ).mul_const (cos φ) using 1 <;> simp [nVec, eθ]
  · convert (hasDerivAt_cos θ).mul_const (sin φ) using 1 <;> simp [nVec, eθ]
  · convert (hasDerivAt_sin θ).neg using 1
    · simp [eθ]; rfl
    · simp [nVec]

lemma hasDerivAt_eθ_φ : HasDerivAt (fun φ => eθ θ φ) (cos θ • eφ θ φ) φ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert (hasDerivAt_cos φ).const_mul (cos θ) using 1 <;> simp [eθ, eφ]
  · convert (hasDerivAt_sin φ).const_mul (cos θ) using 1 <;> simp [eθ, eφ]
  · convert hasDerivAt_const φ (-sin θ) using 1 <;> simp [eθ, eφ]

lemma hasDerivAt_eφ_θ : HasDerivAt (fun θ => eφ θ φ) 0 θ := by
  simpa [eφ] using hasDerivAt_const θ (eφ 0 φ)

lemma hasDerivAt_eφ_φ :
    HasDerivAt (fun φ => eφ θ φ) (-(sin θ • nVec θ φ + cos θ • eθ θ φ)) φ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · convert (hasDerivAt_sin φ).neg using 1
    · simp [eφ]; rfl
    · simp [nVec, eθ]; linear_combination -cos φ * sin_sq_add_cos_sq θ
  · convert hasDerivAt_cos φ using 1
    · simp [eφ]
    · simp [nVec, eθ]; linear_combination -sin φ * sin_sq_add_cos_sq θ
  · convert hasDerivAt_const φ (0:ℝ) using 1
    · simp [eφ]
    · simp [nVec, eθ]; ring

lemma nVec_periodic : nVec θ (φ + 2 * π) = nVec θ φ := by
  simp [nVec, sin_add_two_pi, cos_add_two_pi]

lemma eθ_periodic : eθ θ (φ + 2 * π) = eθ θ φ := by
  simp [eθ, sin_add_two_pi, cos_add_two_pi]

lemma eφ_periodic : eφ θ (φ + 2 * π) = eφ θ φ := by
  simp [eφ, sin_add_two_pi, cos_add_two_pi]

lemma continuous_nVec : Continuous fun p : ℝ × ℝ => nVec p.1 p.2 := by
  apply continuous_pi; intro i; fin_cases i <;> simp [nVec] <;> fun_prop

lemma continuous_eθ : Continuous fun p : ℝ × ℝ => eθ p.1 p.2 := by
  apply continuous_pi; intro i; fin_cases i <;> simp [eθ] <;> fun_prop

lemma continuous_eφ : Continuous fun p : ℝ × ℝ => eφ p.1 p.2 := by
  apply continuous_pi; intro i; fin_cases i <;> simp [eφ] <;> fun_prop

/-- `(eθ, eφ, n)` is an oriented orthonormal frame. -/
lemma frameS : Frame (eθ θ φ) (eφ θ φ) (nVec θ φ) :=
  ⟨eθ_dot_self θ φ, eφ_dot_self θ φ, eθ_dot_eφ θ φ, eθ_cross_eφ θ φ⟩

end Frame

/-- `Frame` is inhabited: the spherical frame at the north pole. -/
theorem exists_frame : ∃ u v x : V3, Frame u v x := ⟨_, _, _, frameS 0 0⟩

/-! ## The normalized sky measure -/

/-- The coordinate rectangle `[0, π] × [0, 2π]` of the sky. -/
def skyDomain : Set (ℝ × ℝ) := Icc 0 π ×ˢ Icc 0 (2 * π)

/-- The sky density `sin θ / (4π)` (non-negative on `skyDomain`). -/
def skyDens (p : ℝ × ℝ) : NNReal := Real.toNNReal (sin p.1 / (4 * π))

/-- The normalized round measure `dΩ_γ / (4π)` on the coordinate rectangle. -/
def skyProb : Measure (ℝ × ℝ) :=
  (volume.restrict skyDomain).withDensity fun p => (skyDens p : ENNReal)

lemma isCompact_skyDomain : IsCompact skyDomain := isCompact_Icc.prod isCompact_Icc

lemma measurableSet_skyDomain : MeasurableSet skyDomain :=
  measurableSet_Icc.prod measurableSet_Icc

lemma measurable_skyDens : Measurable skyDens := by
  unfold skyDens; fun_prop

lemma skyDens_coe {p : ℝ × ℝ} (hp : p ∈ skyDomain) : (skyDens p : ℝ) = sin p.1 / (4 * π) := by
  unfold skyDens
  have : 0 ≤ sin p.1 := sin_nonneg_of_nonneg_of_le_pi hp.1.1 hp.1.2
  rw [Real.coe_toNNReal _ (by positivity)]

/-- Iterated form of an integral over the coordinate rectangle. -/
theorem setIntegral_skyDomain {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F skyDomain) :
    ∫ p in skyDomain, F p = ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, F (θ, φ) := by
  rw [Measure.volume_eq_prod, skyDomain,
    setIntegral_prod F (hF.integrableOn_compact isCompact_skyDomain),
    intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun θ _ => ?_
  rw [intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]

/-- Sky averages as iterated coordinate integrals: `⟨F⟩ = (4π)⁻¹ ∫∫ F sin θ dφ dθ`. -/
theorem integral_skyProb {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F skyDomain) :
    ∫ p, F p ∂skyProb =
      (4 * π)⁻¹ * ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, sin θ * F (θ, φ) := by
  rw [skyProb, integral_withDensity_eq_integral_smul measurable_skyDens]
  have h1 : ∫ p in skyDomain, skyDens p • F p = ∫ p in skyDomain, (4 * π)⁻¹ * (sin p.1 * F p) :=
    setIntegral_congr_fun measurableSet_skyDomain fun p hp => by
      rw [NNReal.smul_def, smul_eq_mul, skyDens_coe hp]; ring
  have hc : ContinuousOn (fun p : ℝ × ℝ => sin p.1 * F p) skyDomain :=
    (continuous_sin.comp continuous_fst).continuousOn.mul hF
  rw [h1, MeasureTheory.integral_const_mul, setIntegral_skyDomain hc]

lemma integral_sin_sky : ∫ θ in (0:ℝ)..π, ∫ _φ in (0:ℝ)..2 * π, sin θ = 4 * π := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul, integral_sin]
  simp; ring

instance : IsProbabilityMeasure skyProb := by
  constructor
  have hint : Integrable (fun p => (skyDens p : ℝ)) (volume.restrict skyDomain) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => (skyDens p : ℝ)) skyDomain := by
      unfold skyDens; fun_prop
    exact hc.integrableOn_compact isCompact_skyDomain
  rw [skyProb, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_coe_eq_integral _ hint]
  have h1 : ∫ p in skyDomain, (skyDens p : ℝ) = ∫ p in skyDomain, sin p.1 / (4 * π) :=
    setIntegral_congr_fun measurableSet_skyDomain fun p hp => skyDens_coe hp
  have hc : ContinuousOn (fun p : ℝ × ℝ => sin p.1 / (4 * π)) skyDomain := by fun_prop
  rw [h1, setIntegral_skyDomain hc]
  have h2 : ∫ θ in (0:ℝ)..π, ∫ _φ in (0:ℝ)..2 * π, sin θ / (4 * π) =
      (4 * π)⁻¹ * ∫ θ in (0:ℝ)..π, ∫ _φ in (0:ℝ)..2 * π, sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext θ
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext φ; ring
  rw [h2, integral_sin_sky, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma continuous_skyDens : Continuous fun p : ℝ × ℝ => (skyDens p : ℝ) := by
  unfold skyDens; fun_prop

/-- Every function continuous on the coordinate rectangle is `skyProb`-integrable. -/
lemma integrable_skyProb {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F skyDomain) :
    Integrable F skyProb := by
  rw [skyProb, integrable_withDensity_iff_integrable_smul measurable_skyDens]
  have hc : ContinuousOn (fun p => skyDens p • F p) skyDomain := by
    have : (fun p => skyDens p • F p) = fun p => (skyDens p : ℝ) * F p := by
      funext p; rw [NNReal.smul_def, smul_eq_mul]
    rw [this]
    exact continuous_skyDens.continuousOn.mul hF
  exact hc.integrableOn_compact isCompact_skyDomain

/-! ## Stokes' theorem on `S²` in coordinates -/

lemma integrableOn_uIoc_prod {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (a b c d : ℝ) : IntegrableOn (Function.uncurry F) (uIoc a b ×ˢ uIoc c d) :=
  (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

lemma continuous_inner_integral {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (c d : ℝ) : Continuous fun x => ∫ y in c..d, F x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF c d

/-- **Stokes on `S²` in coordinates.** If the `θ`-flux `P` vanishes at the poles and the
`φ`-flux `W` is `2π`-periodic, then `∫_0^π ∫_0^{2π} (∂_θ P + ∂_φ W) dφ dθ = 0`. -/
theorem stokes_coord {P W P' W' : ℝ → ℝ → ℝ}
    (hP : ∀ θ φ, HasDerivAt (fun θ => P θ φ) (P' θ φ) θ)
    (hW : ∀ θ φ, HasDerivAt (fun φ => W θ φ) (W' θ φ) φ)
    (hP' : Continuous (Function.uncurry P')) (hW' : Continuous (Function.uncurry W'))
    (hP0 : ∀ φ, P 0 φ = 0) (hPπ : ∀ φ, P π φ = 0) (hper : ∀ θ, W θ (2 * π) = W θ 0) :
    ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, (P' θ φ + W' θ φ) = 0 := by
  have hPc : ∀ θ, Continuous fun φ => P' θ φ := fun θ =>
    hP'.comp (Continuous.prodMk continuous_const continuous_id)
  have hWc : ∀ θ, Continuous fun φ => W' θ φ := fun θ =>
    hW'.comp (Continuous.prodMk continuous_const continuous_id)
  have hsplit : ∀ θ, ∫ φ in (0:ℝ)..2 * π, (P' θ φ + W' θ φ) =
      (∫ φ in (0:ℝ)..2 * π, P' θ φ) + ∫ φ in (0:ℝ)..2 * π, W' θ φ := fun θ =>
    intervalIntegral.integral_add ((hPc θ).intervalIntegrable _ _)
      ((hWc θ).intervalIntegrable _ _)
  have hWzero : ∀ θ, ∫ φ in (0:ℝ)..2 * π, W' θ φ = 0 := fun θ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hW θ φ)
      ((hWc θ).intervalIntegrable _ _), hper, sub_self]
  simp_rw [hsplit, hWzero, add_zero]
  rw [intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_prod hP' _ _ _ _)]
  have hPzero : ∀ φ, ∫ θ in (0:ℝ)..π, P' θ φ = 0 := fun φ => by
    have hc : Continuous fun θ => P' θ φ :=
      hP'.comp (Continuous.prodMk continuous_id continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hP θ φ)
      (hc.intervalIntegrable _ _), hPπ, hP0, sub_self]
  simp [hPzero]

/-! ## Ambient vector fields: divergence and curl on `S²` -/

section Ambient

variable {b : V3 → V3}

/-- The spherical divergence `div_S b = ⟨Db(n) eθ, eθ⟩ + ⟨Db(n) eφ, eφ⟩` of an ambient field. -/
def divS (b : V3 → V3) (θ φ : ℝ) : ℝ :=
  fderiv ℝ b (nVec θ φ) (eθ θ φ) ⬝ᵥ eθ θ φ + fderiv ℝ b (nVec θ φ) (eφ θ φ) ⬝ᵥ eφ θ φ

/-- The spherical scalar curl `curl_S b = ⟨Db(n) eθ, eφ⟩ - ⟨Db(n) eφ, eθ⟩`. -/
def curlS (b : V3 → V3) (θ φ : ℝ) : ℝ :=
  fderiv ℝ b (nVec θ φ) (eθ θ φ) ⬝ᵥ eφ θ φ - fderiv ℝ b (nVec θ φ) (eφ θ φ) ⬝ᵥ eθ θ φ

variable (hb : ContDiff ℝ 1 b)
include hb

lemma hasDerivAt_comp_θ (θ φ : ℝ) :
    HasDerivAt (fun θ => b (nVec θ φ)) (fderiv ℝ b (nVec θ φ) (eθ θ φ)) θ :=
  ((hb.differentiable one_ne_zero) (nVec θ φ)).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_nVec_θ θ φ)

lemma hasDerivAt_comp_φ (θ φ : ℝ) :
    HasDerivAt (fun φ => b (nVec θ φ)) (fderiv ℝ b (nVec θ φ) (sin θ • eφ θ φ)) φ :=
  ((hb.differentiable one_ne_zero) (nVec θ φ)).hasFDerivAt.comp_hasDerivAt φ
    (hasDerivAt_nVec_φ θ φ)

lemma continuous_fderiv_frame {v : ℝ × ℝ → V3} (hv : Continuous v) :
    Continuous fun p : ℝ × ℝ => fderiv ℝ b (nVec p.1 p.2) (v p) :=
  ((hb.continuous_fderiv one_ne_zero).comp continuous_nVec).clm_apply hv

lemma continuous_comp_nVec : Continuous fun p : ℝ × ℝ => b (nVec p.1 p.2) :=
  (hb.continuous).comp continuous_nVec

/-- `∂_θ (sin θ ⟨b(n), eθ⟩) = cos θ ⟨b, eθ⟩ + sin θ ⟨Db eθ, eθ⟩ - sin θ ⟨b, n⟩`. -/
lemma hasDerivAt_flux_θ (θ φ : ℝ) :
    HasDerivAt (fun θ => sin θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ))
      (cos θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ) +
        sin θ * (fderiv ℝ b (nVec θ φ) (eθ θ φ) ⬝ᵥ eθ θ φ - b (nVec θ φ) ⬝ᵥ nVec θ φ)) θ := by
  have h := (hasDerivAt_sin θ).mul
    (hasDerivAt_dot (hasDerivAt_comp_θ hb θ φ) (hasDerivAt_eθ_θ θ φ))
  convert h using 1
  rw [dotProduct_neg]; ring

/-- `∂_φ ⟨b(n), eφ⟩ = sin θ ⟨Db eφ, eφ⟩ - sin θ ⟨b, n⟩ - cos θ ⟨b, eθ⟩`. -/
lemma hasDerivAt_flux_φ (θ φ : ℝ) :
    HasDerivAt (fun φ => b (nVec θ φ) ⬝ᵥ eφ θ φ)
      (sin θ * (fderiv ℝ b (nVec θ φ) (eφ θ φ) ⬝ᵥ eφ θ φ - b (nVec θ φ) ⬝ᵥ nVec θ φ) -
        cos θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ)) φ := by
  have h := hasDerivAt_dot (hasDerivAt_comp_φ hb θ φ) (hasDerivAt_eφ_φ θ φ)
  convert h using 1
  rw [map_smul, smul_dotProduct, dotProduct_neg, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

omit hb in
/-- **The divergence formula.** For an ambient `C¹` field,
`∂_θ(sin θ ⟨b, eθ⟩) + ∂_φ⟨b, eφ⟩ = sin θ · div_S b - 2 sin θ ⟨b, n⟩`. -/
theorem divergence_formula (θ φ : ℝ) :
    (cos θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ) +
        sin θ * (fderiv ℝ b (nVec θ φ) (eθ θ φ) ⬝ᵥ eθ θ φ - b (nVec θ φ) ⬝ᵥ nVec θ φ)) +
      (sin θ * (fderiv ℝ b (nVec θ φ) (eφ θ φ) ⬝ᵥ eφ θ φ - b (nVec θ φ) ⬝ᵥ nVec θ φ) -
        cos θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ)) =
      sin θ * divS b θ φ - 2 * sin θ * (b (nVec θ φ) ⬝ᵥ nVec θ φ) := by
  unfold divS; ring

/-- **Stokes for the spherical divergence.** For an ambient `C¹` field tangent to the unit
sphere, `∫_0^π ∫_0^{2π} sin θ · div_S b dφ dθ = 0`. -/
theorem stokes_div_coord (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) :
    ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, sin θ * divS b θ φ = 0 := by
  have hn : ∀ θ φ, b (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := fun θ φ => htan _ (nVec_dot_self θ φ)
  have key := stokes_coord (P := fun θ φ => sin θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ))
    (W := fun θ φ => b (nVec θ φ) ⬝ᵥ eφ θ φ)
    (hasDerivAt_flux_θ hb) (fun θ φ => hasDerivAt_flux_φ hb θ φ) ?_ ?_
    (fun φ => by simp) (fun φ => by simp) (fun θ => by
      rw [← zero_add (2 * π), nVec_periodic, eφ_periodic])
  · rw [← key]
    congr 1; ext θ; congr 1; ext φ
    rw [divergence_formula, hn]; ring
  · have h1 := continuous_comp_nVec hb
    have h2 := continuous_fderiv_frame hb continuous_eθ
    refine Continuous.add ((continuous_cos.comp continuous_fst).mul ?_)
      ((continuous_sin.comp continuous_fst).mul (Continuous.sub ?_ ?_))
    · exact (h1.dotProduct continuous_eθ)
    · exact h2.dotProduct continuous_eθ
    · exact h1.dotProduct continuous_nVec
  · have h1 := continuous_comp_nVec hb
    have h2 := continuous_fderiv_frame hb continuous_eφ
    refine Continuous.sub ((continuous_sin.comp continuous_fst).mul (Continuous.sub ?_ ?_))
      ((continuous_cos.comp continuous_fst).mul ?_)
    · exact h2.dotProduct continuous_eφ
    · exact h1.dotProduct continuous_nVec
    · exact h1.dotProduct continuous_eθ

/-- `∂_θ (sin θ ⟨b(n), eφ⟩) = cos θ ⟨b, eφ⟩ + sin θ ⟨Db eθ, eφ⟩`. -/
lemma hasDerivAt_curlflux_θ (θ φ : ℝ) :
    HasDerivAt (fun θ => sin θ * (b (nVec θ φ) ⬝ᵥ eφ θ φ))
      (cos θ * (b (nVec θ φ) ⬝ᵥ eφ θ φ) +
        sin θ * (fderiv ℝ b (nVec θ φ) (eθ θ φ) ⬝ᵥ eφ θ φ)) θ := by
  have h := (hasDerivAt_sin θ).mul
    (hasDerivAt_dot (hasDerivAt_comp_θ hb θ φ) (hasDerivAt_eφ_θ θ φ))
  convert h using 1
  rw [dotProduct_zero, add_zero]

/-- `∂_φ ⟨b(n), eθ⟩ = sin θ ⟨Db eφ, eθ⟩ + cos θ ⟨b, eφ⟩`. -/
lemma hasDerivAt_curlflux_φ (θ φ : ℝ) :
    HasDerivAt (fun φ => b (nVec θ φ) ⬝ᵥ eθ θ φ)
      (sin θ * (fderiv ℝ b (nVec θ φ) (eφ θ φ) ⬝ᵥ eθ θ φ) +
        cos θ * (b (nVec θ φ) ⬝ᵥ eφ θ φ)) φ := by
  have h := hasDerivAt_dot (hasDerivAt_comp_φ hb θ φ) (hasDerivAt_eθ_φ θ φ)
  convert h using 1
  rw [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- **Stokes for the spherical curl.** For every ambient `C¹` field,
`∫_0^π ∫_0^{2π} sin θ · curl_S b dφ dθ = 0`; no tangency is needed. -/
theorem stokes_curl_coord :
    ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, sin θ * curlS b θ φ = 0 := by
  have h1 := continuous_comp_nVec hb
  have key := stokes_coord (P := fun θ φ => sin θ * (b (nVec θ φ) ⬝ᵥ eφ θ φ))
    (W := fun θ φ => -(b (nVec θ φ) ⬝ᵥ eθ θ φ))
    (hasDerivAt_curlflux_θ hb) (fun θ φ => (hasDerivAt_curlflux_φ hb θ φ).neg) ?_ ?_
    (fun φ => by simp) (fun φ => by simp) (fun θ => by
      rw [← zero_add (2 * π), nVec_periodic, eθ_periodic])
  · rw [← key]
    congr 1; ext θ; congr 1; ext φ
    unfold curlS; ring
  · exact Continuous.add ((continuous_cos.comp continuous_fst).mul (h1.dotProduct continuous_eφ))
      ((continuous_sin.comp continuous_fst).mul
        ((continuous_fderiv_frame hb continuous_eθ).dotProduct continuous_eφ))
  · exact (Continuous.add ((continuous_sin.comp continuous_fst).mul
      ((continuous_fderiv_frame hb continuous_eφ).dotProduct continuous_eθ))
      ((continuous_cos.comp continuous_fst).mul (h1.dotProduct continuous_eφ))).neg

lemma continuous_divS : Continuous fun p : ℝ × ℝ => divS b p.1 p.2 :=
  ((continuous_fderiv_frame hb continuous_eθ).dotProduct continuous_eθ).add
    ((continuous_fderiv_frame hb continuous_eφ).dotProduct continuous_eφ)

lemma continuous_curlS : Continuous fun p : ℝ × ℝ => curlS b p.1 p.2 :=
  ((continuous_fderiv_frame hb continuous_eθ).dotProduct continuous_eφ).sub
    ((continuous_fderiv_frame hb continuous_eφ).dotProduct continuous_eθ)

/-- **Stokes on `S²` (divergence).** The sky mean of the spherical divergence of an ambient `C¹`
field tangent to the unit sphere vanishes: `⟨div_S b⟩ = 0`. -/
theorem integral_divS_skyProb (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) :
    ∫ p, divS b p.1 p.2 ∂skyProb = 0 := by
  rw [integral_skyProb (continuous_divS hb).continuousOn]
  simp only
  rw [stokes_div_coord hb htan, mul_zero]

/-- **Stokes on `S²` (curl).** `⟨curl_S b⟩ = 0` for every ambient `C¹` field. -/
theorem integral_curlS_skyProb : ∫ p, curlS b p.1 p.2 ∂skyProb = 0 := by
  rw [integral_skyProb (continuous_curlS hb).continuousOn]
  simp only
  rw [stokes_curl_coord hb, mul_zero]

end Ambient

/-! ## Great circles and the tangency constraint -/

/-- The great circle `t ↦ cos t · x + sin t · v`. -/
def gc (x v : V3) (t : ℝ) : V3 := cos t • x + sin t • v

lemma gc_zero (x v : V3) : gc x v 0 = x := by simp [gc]

lemma hasDerivAt_gc (x v : V3) (t : ℝ) :
    HasDerivAt (gc x v) (-sin t • x + cos t • v) t := by
  have := ((hasDerivAt_cos t).smul_const x).add ((hasDerivAt_sin t).smul_const v)
  convert this using 1
  funext y; simp [gc]

lemma hasDerivAt_gc' (x v : V3) (t : ℝ) :
    HasDerivAt (fun t => -sin t • x + cos t • v) (-gc x v t) t := by
  have := ((hasDerivAt_sin t).neg.smul_const x).add ((hasDerivAt_cos t).smul_const v)
  convert this using 1
  ext i; simp [gc]; ring

lemma gc_unit {x v : V3} (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ v = 1) (hxv : x ⬝ᵥ v = 0) (t : ℝ) :
    gc x v t ⬝ᵥ gc x v t = 1 := by
  simp only [gc, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hx, hv, hxv, dotProduct_comm v x]
  nlinarith [sin_sq_add_cos_sq t]

/-- Differentiating `⟨b(x), x⟩ = 0` along a great circle: for a field tangent to the unit sphere
and differentiable at `x`, `⟨Db(x) v, x⟩ = -⟨b(x), v⟩` for every unit tangent vector `v`. -/
lemma tangent_deriv {b : V3 → V3} (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) {x v : V3}
    (hdb : DifferentiableAt ℝ b x) (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ v = 1) (hxv : x ⬝ᵥ v = 0) :
    fderiv ℝ b x v ⬝ᵥ x = -(b x ⬝ᵥ v) := by
  have hγ := hasDerivAt_gc x v 0
  simp only [sin_zero, neg_zero, zero_smul, cos_zero, one_smul, zero_add] at hγ
  have hdb' : DifferentiableAt ℝ b (gc x v 0) := by rwa [gc_zero]
  have hb' := hdb'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hγ
  rw [gc_zero] at hb'
  have hd := hasDerivAt_dot hb' hγ
  have hconst : (fun t => (b ∘ gc x v) t ⬝ᵥ gc x v t) = fun _ => (0:ℝ) := by
    funext t; exact htan _ (gc_unit hx hv hxv t)
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  simp only [Function.comp_apply, gc_zero] at h0
  linarith

/-! ## Bochner's integral identity (`eq:bochnerint`)

For an ambient `C²` field `b` tangent to the unit sphere and any `C¹` weight `χ`, the exact
coordinate divergence form
`sin θ (2 (χ + |b|²χ')(|b|²) det ∇b - |b|² χ(|b|²)) = ∂_θ P + ∂_φ Q`, with
`P = sin θ χ(|b|²) ⟨n, b ⨯₃ Db eφ⟩` and `Q = χ(|b|²) ⟨n, Db eθ ⨯₃ b⟩`,
holds pointwise (symmetry of the second derivative removes all second-order terms), so the sky
mean of the left side vanishes. For `χ = 1` this is Bochner's integral identity
`⟨2 det ∇b⟩ = ⟨|b|²⟩`; for `b ↦ φ(|b|²) b` it is the identity used for `prop:green`. -/

/-- `∂_θ b(n) = Db(n) eθ`. -/
def Bθ (b : V3 → V3) (θ φ : ℝ) : V3 := fderiv ℝ b (nVec θ φ) (eθ θ φ)

/-- `(sin θ)⁻¹ ∂_φ b(n) = Db(n) eφ`. -/
def Bφ (b : V3 → V3) (θ φ : ℝ) : V3 := fderiv ℝ b (nVec θ φ) (eφ θ φ)

/-- The tangential determinant `det ∇b = ⟨n, Db eθ ⨯₃ Db eφ⟩`. -/
def detS (b : V3 → V3) (θ φ : ℝ) : ℝ := triple (nVec θ φ) (Bθ b θ φ) (Bφ b θ φ)

/-- `|b(n)|²`. -/
def sqS (b : V3 → V3) (θ φ : ℝ) : ℝ := b (nVec θ φ) ⬝ᵥ b (nVec θ φ)

/-- `det ∇b = H₁₁H₂₂ - H₁₂H₂₁` with `Hᵢⱼ = ⟨Db eⱼ, eᵢ⟩` in the frame `(eθ, eφ)`. -/
lemma detS_eq (b : V3 → V3) (θ φ : ℝ) : detS b θ φ =
    (Bθ b θ φ ⬝ᵥ eθ θ φ) * (Bφ b θ φ ⬝ᵥ eφ θ φ) - (Bφ b θ φ ⬝ᵥ eθ θ φ) * (Bθ b θ φ ⬝ᵥ eφ θ φ) := by
  rw [detS, (frameS θ φ).triple_eq]
  simp only [nVec_dot_eθ, nVec_dot_eφ, nVec_dot_self]
  ring

/-- `div_S b = H₁₁ + H₂₂`. -/
lemma divS_eq (b : V3 → V3) (θ φ : ℝ) :
    divS b θ φ = (Bθ b θ φ ⬝ᵥ eθ θ φ) + (Bφ b θ φ ⬝ᵥ eφ θ φ) := rfl

/-- `curl_S b = H₂₁ - H₁₂`. -/
lemma curlS_eq (b : V3 → V3) (θ φ : ℝ) :
    curlS b θ φ = (Bθ b θ φ ⬝ᵥ eφ θ φ) - (Bφ b θ φ ⬝ᵥ eθ θ φ) := rfl

/-- A two-dimensional Lagrange identity in a frame: for `β ⟂ n`,
`⟨β,X⟩⟨n, β ⨯₃ Y⟩ + ⟨β,Y⟩⟨n, X ⨯₃ β⟩ = |β|² ⟨n, X ⨯₃ Y⟩`. -/
lemma Frame.lagrange {u v n β X Y : V3} (F : Frame u v n) (hβ : β ⬝ᵥ n = 0) :
    (β ⬝ᵥ X) * triple n β Y + (β ⬝ᵥ Y) * triple n X β = (β ⬝ᵥ β) * triple n X Y := by
  have hnu : n ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact F.hux
  have hnv : n ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact F.hvx
  rw [F.dot_eq β X, F.dot_eq β Y, F.dot_eq β β, F.triple_eq n β Y, F.triple_eq n X β,
    F.triple_eq n X Y]
  simp only [hnu, hnv, F.hxx, hβ]
  ring

/-- The curvature term in a frame: for `β ⟂ n` with `⟨X, n⟩ = -⟨β, u⟩` and `⟨Y, n⟩ = -⟨β, v⟩`
(the tangency constraint differentiated along `u` and `v`),
`⟨u, β ⨯₃ Y⟩ + ⟨v, X ⨯₃ β⟩ = -|β|²` (Gauss curvature `+1`). -/
lemma Frame.curvature {u v n β X Y : V3} (F : Frame u v n) (hβ : β ⬝ᵥ n = 0)
    (hX : X ⬝ᵥ n = -(β ⬝ᵥ u)) (hY : Y ⬝ᵥ n = -(β ⬝ᵥ v)) :
    triple u β Y + triple v X β = -(β ⬝ᵥ β) := by
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact F.huv
  rw [F.triple_eq u β Y, F.triple_eq v X β, F.dot_eq β β]
  simp only [F.hu, F.hv, F.huv, F.hux, F.hvx, hvu, hβ, hX, hY]
  ring

section BochnerIntegral

variable {b : V3 → V3} (hb : ContDiff ℝ 2 b)
include hb

lemma contDiff_one_of_two : ContDiff ℝ 1 b := hb.of_le (by norm_num)

lemma contDiff_fderiv_of_two : ContDiff ℝ 1 (fderiv ℝ b) := hb.fderiv_right (by norm_num)

/-- The chain rule for `Db` along a curve: `∂ₜ Db(γ) w = D²b(γ)(γ', w) + Db(γ) w'`. -/
lemma hasDerivAt_fderiv_comp {γ w : ℝ → V3} {γ' w' : V3} {t : ℝ} (hγ : HasDerivAt γ γ' t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun t => fderiv ℝ b (γ t) (w t))
      (fderiv ℝ (fderiv ℝ b) (γ t) γ' (w t) + fderiv ℝ b (γ t) w') t := by
  have hc : HasDerivAt (fun t => fderiv ℝ b (γ t)) (fderiv ℝ (fderiv ℝ b) (γ t) γ') t :=
    (((contDiff_fderiv_of_two hb).differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt
      t hγ
  exact hc.clm_apply hw

/-- Symmetry of the second derivative of a `C²` field. -/
lemma fderiv2_symm (x v w : V3) :
    fderiv ℝ (fderiv ℝ b) x v w = fderiv ℝ (fderiv ℝ b) x w v :=
  (hb.contDiffAt.isSymmSndFDerivAt (by simp)) v w

lemma hasDerivAt_bn_θ (θ φ : ℝ) : HasDerivAt (fun θ => b (nVec θ φ)) (Bθ b θ φ) θ :=
  hasDerivAt_comp_θ (contDiff_one_of_two hb) θ φ

lemma hasDerivAt_bn_φ (θ φ : ℝ) :
    HasDerivAt (fun φ => b (nVec θ φ)) (sin θ • Bφ b θ φ) φ := by
  have := hasDerivAt_comp_φ (contDiff_one_of_two hb) θ φ
  rwa [map_smul] at this

lemma hasDerivAt_sqS_θ (θ φ : ℝ) :
    HasDerivAt (fun θ => sqS b θ φ) (2 * (b (nVec θ φ) ⬝ᵥ Bθ b θ φ)) θ := by
  have := hasDerivAt_dot (hasDerivAt_bn_θ hb θ φ) (hasDerivAt_bn_θ hb θ φ)
  show HasDerivAt (fun θ => b (nVec θ φ) ⬝ᵥ b (nVec θ φ)) _ θ
  convert this using 1
  rw [dotProduct_comm (Bθ b θ φ)]; ring

lemma hasDerivAt_sqS_φ (θ φ : ℝ) :
    HasDerivAt (fun φ => sqS b θ φ) (2 * sin θ * (b (nVec θ φ) ⬝ᵥ Bφ b θ φ)) φ := by
  have := hasDerivAt_dot (hasDerivAt_bn_φ hb θ φ) (hasDerivAt_bn_φ hb θ φ)
  show HasDerivAt (fun φ => b (nVec θ φ) ⬝ᵥ b (nVec θ φ)) _ φ
  convert this using 1
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (Bφ b θ φ)]; ring

lemma hasDerivAt_Bφ_θ (θ φ : ℝ) :
    HasDerivAt (fun θ => Bφ b θ φ) (fderiv ℝ (fderiv ℝ b) (nVec θ φ) (eθ θ φ) (eφ θ φ)) θ := by
  have := hasDerivAt_fderiv_comp hb (hasDerivAt_nVec_θ θ φ) (hasDerivAt_eφ_θ θ φ)
  rwa [map_zero, add_zero] at this

lemma hasDerivAt_Bθ_φ (θ φ : ℝ) :
    HasDerivAt (fun φ => Bθ b θ φ)
      (sin θ • fderiv ℝ (fderiv ℝ b) (nVec θ φ) (eφ θ φ) (eθ θ φ) + cos θ • Bφ b θ φ) φ := by
  have := hasDerivAt_fderiv_comp hb (hasDerivAt_nVec_φ θ φ) (hasDerivAt_eθ_φ θ φ)
  show HasDerivAt (fun φ => fderiv ℝ b (nVec θ φ) (eθ θ φ)) _ φ
  convert this using 1
  rw [map_smul, map_smul, smul_apply]; rfl

lemma continuous_sqS : Continuous fun p : ℝ × ℝ => sqS b p.1 p.2 :=
  (continuous_comp_nVec (contDiff_one_of_two hb)).dotProduct
    (continuous_comp_nVec (contDiff_one_of_two hb))

lemma continuous_Bθ : Continuous fun p : ℝ × ℝ => Bθ b p.1 p.2 :=
  continuous_fderiv_frame (contDiff_one_of_two hb) continuous_eθ

lemma continuous_Bφ : Continuous fun p : ℝ × ℝ => Bφ b p.1 p.2 :=
  continuous_fderiv_frame (contDiff_one_of_two hb) continuous_eφ

lemma continuous_fderiv2_frame {v w : ℝ × ℝ → V3} (hv : Continuous v) (hw : Continuous w) :
    Continuous fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ b) (nVec p.1 p.2) (v p) (w p) :=
    ((((contDiff_fderiv_of_two hb).continuous_fderiv one_ne_zero).comp
      continuous_nVec).clm_apply hv).clm_apply hw

variable {χ χ' : ℝ → ℝ} {U : Set ℝ}

/-- The weighted `θ`-flux `P = sin θ χ(|b|²) ⟨n, b ⨯₃ Db eφ⟩`. -/
def bochP (b : V3 → V3) (χ : ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  sin θ * (χ (sqS b θ φ) * triple (nVec θ φ) (b (nVec θ φ)) (Bφ b θ φ))

/-- The weighted `φ`-flux `Q = χ(|b|²) ⟨n, Db eθ ⨯₃ b⟩`. -/
def bochQ (b : V3 → V3) (χ : ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  χ (sqS b θ φ) * triple (nVec θ φ) (Bθ b θ φ) (b (nVec θ φ))

omit hb in
/-- `∂_θ P`. -/
def bochP' (b : V3 → V3) (χ χ' : ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  cos θ * (χ (sqS b θ φ) * triple (nVec θ φ) (b (nVec θ φ)) (Bφ b θ φ)) +
    sin θ * (χ' (sqS b θ φ) * (2 * (b (nVec θ φ) ⬝ᵥ Bθ b θ φ)) *
        triple (nVec θ φ) (b (nVec θ φ)) (Bφ b θ φ) +
      χ (sqS b θ φ) * (triple (eθ θ φ) (b (nVec θ φ)) (Bφ b θ φ) +
        triple (nVec θ φ) (Bθ b θ φ) (Bφ b θ φ) +
        triple (nVec θ φ) (b (nVec θ φ)) (fderiv ℝ (fderiv ℝ b) (nVec θ φ) (eθ θ φ) (eφ θ φ))))

omit hb in
/-- `∂_φ Q`. -/
def bochQ' (b : V3 → V3) (χ χ' : ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  χ' (sqS b θ φ) * (2 * sin θ * (b (nVec θ φ) ⬝ᵥ Bφ b θ φ)) *
      triple (nVec θ φ) (Bθ b θ φ) (b (nVec θ φ)) +
    χ (sqS b θ φ) * (triple (sin θ • eφ θ φ) (Bθ b θ φ) (b (nVec θ φ)) +
      triple (nVec θ φ) (sin θ • fderiv ℝ (fderiv ℝ b) (nVec θ φ) (eφ θ φ) (eθ θ φ) +
        cos θ • Bφ b θ φ) (b (nVec θ φ)) +
      triple (nVec θ φ) (Bθ b θ φ) (sin θ • Bφ b θ φ))

lemma hasDerivAt_bochP (hχ : ∀ y ∈ U, HasDerivAt χ (χ' y) y) (hU : ∀ θ φ, sqS b θ φ ∈ U)
    (θ φ : ℝ) : HasDerivAt (fun θ => bochP b χ θ φ) (bochP' b χ χ' θ φ) θ := by
  have h1 : HasDerivAt (fun θ => χ (sqS b θ φ)) _ θ :=
    (hχ _ (hU θ φ)).comp θ (hasDerivAt_sqS_θ hb θ φ)
  have h2 := hasDerivAt_triple (hasDerivAt_nVec_θ θ φ) (hasDerivAt_bn_θ hb θ φ)
    (hasDerivAt_Bφ_θ hb θ φ)
  have h3 := (hasDerivAt_sin θ).fun_mul (h1.fun_mul h2)
  unfold bochP
  convert h3 using 1
  unfold bochP'
  ring

lemma hasDerivAt_bochQ (hχ : ∀ y ∈ U, HasDerivAt χ (χ' y) y) (hU : ∀ θ φ, sqS b θ φ ∈ U)
    (θ φ : ℝ) : HasDerivAt (fun φ => bochQ b χ θ φ) (bochQ' b χ χ' θ φ) φ := by
  have h1 : HasDerivAt (fun φ => χ (sqS b θ φ)) _ φ :=
    (hχ _ (hU θ φ)).comp φ (hasDerivAt_sqS_φ hb θ φ)
  have h2 := hasDerivAt_triple (hasDerivAt_nVec_φ θ φ) (hasDerivAt_Bθ_φ hb θ φ)
    (hasDerivAt_bn_φ hb θ φ)
  have h3 := h1.fun_mul h2
  unfold bochQ
  convert h3 using 1
  unfold bochQ'
  ring

/-- **The weighted Bochner divergence identity**, pointwise:
`∂_θ P + ∂_φ Q = sin θ (2(χ + |b|²χ') det ∇b - |b|² χ)`. -/
theorem bochner_pointwise (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (θ φ : ℝ) :
    bochP' b χ χ' θ φ + bochQ' b χ χ' θ φ =
      sin θ * (2 * (χ (sqS b θ φ) + sqS b θ φ * χ' (sqS b θ φ)) * detS b θ φ -
        sqS b θ φ * χ (sqS b θ φ)) := by
  have F := frameS θ φ
  have hdb := (contDiff_one_of_two hb).differentiable one_ne_zero (nVec θ φ)
  have hβ : b (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := htan _ (nVec_dot_self θ φ)
  have hX : Bθ b θ φ ⬝ᵥ nVec θ φ = -(b (nVec θ φ) ⬝ᵥ eθ θ φ) :=
    tangent_deriv htan hdb (nVec_dot_self θ φ) (eθ_dot_self θ φ) (nVec_dot_eθ θ φ)
  have hY : Bφ b θ φ ⬝ᵥ nVec θ φ = -(b (nVec θ φ) ⬝ᵥ eφ θ φ) :=
    tangent_deriv htan hdb (nVec_dot_self θ φ) (eφ_dot_self θ φ) (nVec_dot_eφ θ φ)
  have hL := F.lagrange (X := Bθ b θ φ) (Y := Bφ b θ φ) hβ
  have hC := F.curvature hβ hX hY
  have hsym := fderiv2_symm hb (nVec θ φ) (eφ θ φ) (eθ θ φ)
  have hs1 := triple_swap23 (nVec θ φ) (b (nVec θ φ)) (Bφ b θ φ)
  have hs2 := triple_swap23 (nVec θ φ) (b (nVec θ φ))
    (fderiv ℝ (fderiv ℝ b) (nVec θ φ) (eθ θ φ) (eφ θ φ))
  unfold bochP' bochQ' detS sqS
  rw [hsym, triple_smul_left, triple_add_mid, triple_smul_mid, triple_smul_mid,
    triple_smul_right]
  linear_combination (cos θ * χ (b (nVec θ φ) ⬝ᵥ b (nVec θ φ))) * hs1 +
    (sin θ * χ (b (nVec θ φ) ⬝ᵥ b (nVec θ φ))) * hs2 +
    (2 * sin θ * χ' (b (nVec θ φ) ⬝ᵥ b (nVec θ φ))) * hL +
    (sin θ * χ (b (nVec θ φ) ⬝ᵥ b (nVec θ φ))) * hC

lemma continuous_bochP' (hχc : ContinuousOn χ U) (hχ' : ContinuousOn χ' U)
    (hU : ∀ θ φ, sqS b θ φ ∈ U) : Continuous (Function.uncurry (bochP' b χ χ')) := by
  have cn := continuous_nVec
  have cb := continuous_comp_nVec (contDiff_one_of_two hb)
  have cX := continuous_Bθ hb
  have cY := continuous_Bφ hb
  have cZ := continuous_fderiv2_frame hb continuous_eθ continuous_eφ
  have cχ : Continuous fun p : ℝ × ℝ => χ (sqS b p.1 p.2) :=
    hχc.comp_continuous (continuous_sqS hb) fun p => hU p.1 p.2
  have cχ' : Continuous fun p : ℝ × ℝ => χ' (sqS b p.1 p.2) :=
    hχ'.comp_continuous (continuous_sqS hb) fun p => hU p.1 p.2
  show Continuous fun p : ℝ × ℝ => bochP' b χ χ' p.1 p.2
  unfold bochP'
  exact ((continuous_cos.comp continuous_fst).mul (cχ.mul (cont_triple cn cb cY))).add
    ((continuous_sin.comp continuous_fst).mul
      (((cχ'.mul (continuous_const.mul (cb.dotProduct cX))).mul (cont_triple cn cb cY)).add
        (cχ.mul (((cont_triple continuous_eθ cb cY).add (cont_triple cn cX cY)).add
          (cont_triple cn cb cZ)))))

lemma continuous_bochQ' (hχc : ContinuousOn χ U) (hχ' : ContinuousOn χ' U)
    (hU : ∀ θ φ, sqS b θ φ ∈ U) : Continuous (Function.uncurry (bochQ' b χ χ')) := by
  have cn := continuous_nVec
  have cb := continuous_comp_nVec (contDiff_one_of_two hb)
  have cX := continuous_Bθ hb
  have cY := continuous_Bφ hb
  have cZ := continuous_fderiv2_frame hb continuous_eφ continuous_eθ
  have cs := continuous_sin.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have cc := continuous_cos.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have cχ : Continuous fun p : ℝ × ℝ => χ (sqS b p.1 p.2) :=
    hχc.comp_continuous (continuous_sqS hb) fun p => hU p.1 p.2
  have cχ' : Continuous fun p : ℝ × ℝ => χ' (sqS b p.1 p.2) :=
    hχ'.comp_continuous (continuous_sqS hb) fun p => hU p.1 p.2
  show Continuous fun p : ℝ × ℝ => bochQ' b χ χ' p.1 p.2
  unfold bochQ'
  exact ((cχ'.mul ((continuous_const.mul cs).mul (cb.dotProduct cY))).mul (cont_triple cn cX cb)).add
    (cχ.mul (((cont_triple (cs.smul continuous_eφ) cX cb).add
      (cont_triple cn ((cs.smul cZ).add (cc.smul cY)) cb)).add (cont_triple cn cX (cs.smul cY))))

/-- **Weighted Bochner integral identity.** For an ambient `C²` field tangent to the unit sphere
and a weight `χ` differentiable on a set `U` containing the values `|b|²` with `χ'` continuous
on `U`, `∫∫ sin θ (2 (χ + |b|²χ')(|b|²) det ∇b - |b|² χ(|b|²)) dφ dθ = 0`. -/
theorem bochner_integral_weighted (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
    (hχ : ∀ y ∈ U, HasDerivAt χ (χ' y) y) (hχ' : ContinuousOn χ' U)
    (hU : ∀ θ φ, sqS b θ φ ∈ U) :
    ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π,
      sin θ * (2 * (χ (sqS b θ φ) + sqS b θ φ * χ' (sqS b θ φ)) * detS b θ φ -
        sqS b θ φ * χ (sqS b θ φ)) = 0 := by
  have hχc : ContinuousOn χ U := fun y hy => (hχ y hy).continuousAt.continuousWithinAt
  have key := stokes_coord (P := bochP b χ) (W := bochQ b χ) (P' := bochP' b χ χ')
    (W' := bochQ' b χ χ') (fun θ φ => hasDerivAt_bochP hb hχ hU θ φ)
    (fun θ φ => hasDerivAt_bochQ hb hχ hU θ φ) (continuous_bochP' hb hχc hχ' hU)
    (continuous_bochQ' hb hχc hχ' hU) (fun φ => by simp [bochP]) (fun φ => by simp [bochP])
    (fun θ => by
      unfold bochQ sqS Bθ
      rw [← zero_add (2 * π), nVec_periodic, eθ_periodic])
  rw [← key]
  congr 1; ext θ; congr 1; ext φ
  rw [bochner_pointwise hb htan]

/-- The integrand of the weighted identity is continuous on the sky. -/
lemma continuous_bochner_integrand (hχ : ∀ y ∈ U, HasDerivAt χ (χ' y) y)
    (hχ' : ContinuousOn χ' U) (hU : ∀ θ φ, sqS b θ φ ∈ U) :
    Continuous fun p : ℝ × ℝ =>
      2 * (χ (sqS b p.1 p.2) + sqS b p.1 p.2 * χ' (sqS b p.1 p.2)) * detS b p.1 p.2 -
        sqS b p.1 p.2 * χ (sqS b p.1 p.2) := by
  have hχc : ContinuousOn χ U := fun y hy => (hχ y hy).continuousAt.continuousWithinAt
  have cχ : Continuous fun p : ℝ × ℝ => χ (sqS b p.1 p.2) :=
    hχc.comp_continuous (continuous_sqS hb) fun p => hU p.1 p.2
  have cχ' : Continuous fun p : ℝ × ℝ => χ' (sqS b p.1 p.2) :=
    hχ'.comp_continuous (continuous_sqS hb) fun p => hU p.1 p.2
  have cs := continuous_sqS hb
  have cd : Continuous fun p : ℝ × ℝ => detS b p.1 p.2 :=
    cont_triple continuous_nVec (continuous_Bθ hb) (continuous_Bφ hb)
  exact ((continuous_const.mul (cχ.add (cs.mul cχ'))).mul cd).sub (cs.mul cχ)

/-- **Weighted Bochner integral identity on the sky probability space.**
`⟨2 (χ + |b|²χ')(|b|²) det ∇b - |b|² χ(|b|²)⟩ = 0`. -/
theorem bochner_skyProb_weighted (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0)
    (hχ : ∀ y ∈ U, HasDerivAt χ (χ' y) y) (hχ' : ContinuousOn χ' U)
    (hU : ∀ θ φ, sqS b θ φ ∈ U) :
    ∫ p, (2 * (χ (sqS b p.1 p.2) + sqS b p.1 p.2 * χ' (sqS b p.1 p.2)) * detS b p.1 p.2 -
        sqS b p.1 p.2 * χ (sqS b p.1 p.2)) ∂skyProb = 0 := by
  rw [integral_skyProb (continuous_bochner_integrand hb hχ hχ' hU).continuousOn]
  simp only
  rw [bochner_integral_weighted hb htan hχ hχ' hU, mul_zero]

/-- **Bochner's integral identity `eq:bochnerint`.** For every ambient `C²` field tangent to the
unit sphere, `⟨2 det ∇b⟩ = ⟨|b|²⟩`, i.e. `∫ ((div b)² - tr (∇b)²) dΩ = ∫ |b|² dΩ`. -/
theorem bochner_integral (htan : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) :
    ∫ p, (2 * detS b p.1 p.2 - sqS b p.1 p.2) ∂skyProb = 0 := by
  have h := bochner_skyProb_weighted (χ := fun _ => 1) (χ' := fun _ => 0) (U := Set.univ) hb htan
    (fun y _ => hasDerivAt_const y 1) continuousOn_const (fun _ _ => Set.mem_univ _)
  simpa using h

end BochnerIntegral


/-! ## The homotopy identity and the degree of a sphere homotopy (`eq:bochnerint`, eq. (53))

For a `C²` family `Φ(t, θ, φ)` of points of the unit sphere,
`∂_t⟨Φ, Φ_θ ⨯₃ Φ_φ⟩ = ∂_θ⟨Φ, Φ_t ⨯₃ Φ_φ⟩ + ∂_φ⟨Φ, Φ_θ ⨯₃ Φ_t⟩` pointwise. Differentiating
`|Φ|² = 1` makes `Φ_t, Φ_θ, Φ_φ` coplanar, so their triple product vanishes, and the
remaining terms cancel by symmetry of the second derivative. Integrating over the coordinate
rectangle, the pulled-back area of a homotopy from the identity that fixes the coordinate poles
and is `2π`-periodic stays equal to `4π`. -/

section Homotopy

/-- Parameter space `(t, θ, φ)`. -/
abbrev E3 := ℝ × ℝ × ℝ

/-- The coordinate directions of `(t, θ, φ)`. -/
def vT : E3 := (1, 0, 0)
def vΘ : E3 := (0, 1, 0)
def vΦ : E3 := (0, 0, 1)

/-- The pulled-back area density `⟨Φ, Φ_θ ⨯₃ Φ_φ⟩`. -/
def areaJ (Φ : E3 → V3) (y : E3) : ℝ := triple (Φ y) (fderiv ℝ Φ y vΘ) (fderiv ℝ Φ y vΦ)

/-- The `θ`-flux `⟨Φ, Φ_t ⨯₃ Φ_φ⟩`. -/
def fluxΘ (Φ : E3 → V3) (y : E3) : ℝ := triple (Φ y) (fderiv ℝ Φ y vT) (fderiv ℝ Φ y vΦ)

/-- The `φ`-flux `⟨Φ, Φ_θ ⨯₃ Φ_t⟩`. -/
def fluxΦ (Φ : E3 → V3) (y : E3) : ℝ := triple (Φ y) (fderiv ℝ Φ y vΘ) (fderiv ℝ Φ y vT)

/-- The directional derivative of `y ↦ ⟨Φ, DΦ v₁ ⨯₃ DΦ v₂⟩` along `w`. -/
def tripleDeriv (Φ : E3 → V3) (y w v₁ v₂ : E3) : ℝ :=
  triple (fderiv ℝ Φ y w) (fderiv ℝ Φ y v₁) (fderiv ℝ Φ y v₂) +
    triple (Φ y) (fderiv ℝ (fderiv ℝ Φ) y w v₁) (fderiv ℝ Φ y v₂) +
    triple (Φ y) (fderiv ℝ Φ y v₁) (fderiv ℝ (fderiv ℝ Φ) y w v₂)

lemma hasDerivAt_lineT (θ φ t : ℝ) : HasDerivAt (fun t : ℝ => ((t, θ, φ) : E3)) vT t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t (θ, φ))

lemma hasDerivAt_lineΘ (t φ θ : ℝ) : HasDerivAt (fun θ : ℝ => ((t, θ, φ) : E3)) vΘ θ :=
  (hasDerivAt_const θ t).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ))

lemma hasDerivAt_lineΦ (t θ φ : ℝ) : HasDerivAt (fun φ : ℝ => ((t, θ, φ) : E3)) vΦ φ :=
  (hasDerivAt_const φ t).prodMk ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ))

lemma continuous_lineT (θ φ : ℝ) : Continuous fun t : ℝ => ((t, θ, φ) : E3) := by fun_prop

variable {Φ : E3 → V3} (hΦ : ContDiff ℝ 2 Φ)
include hΦ

lemma hasDerivAt_curve {γ : ℝ → E3} {w : E3} {s : ℝ} (hγ : HasDerivAt γ w s) :
    HasDerivAt (fun s => Φ (γ s)) (fderiv ℝ Φ (γ s) w) s :=
  ((hΦ.differentiable (by norm_num)) (γ s)).hasFDerivAt.comp_hasDerivAt s hγ

lemma hasDerivAt_curve_fderiv {γ : ℝ → E3} {w : E3} {s : ℝ} (hγ : HasDerivAt γ w s) (v : E3) :
    HasDerivAt (fun s => fderiv ℝ Φ (γ s) v) (fderiv ℝ (fderiv ℝ Φ) (γ s) w v) s := by
  have hc : HasDerivAt (fun s => fderiv ℝ Φ (γ s)) (fderiv ℝ (fderiv ℝ Φ) (γ s) w) s :=
    (((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (γ s)).hasFDerivAt
      |>.comp_hasDerivAt s hγ
  have := hc.clm_apply (hasDerivAt_const s v)
  simpa using this

/-- Derivative of `⟨Φ, DΦ v₁ ⨯₃ DΦ v₂⟩` along a curve. -/
lemma hasDerivAt_tripleCurve {γ : ℝ → E3} {w : E3} {s : ℝ} (hγ : HasDerivAt γ w s) (v₁ v₂ : E3) :
    HasDerivAt (fun s => triple (Φ (γ s)) (fderiv ℝ Φ (γ s) v₁) (fderiv ℝ Φ (γ s) v₂))
      (tripleDeriv Φ (γ s) w v₁ v₂) s :=
  hasDerivAt_triple (hasDerivAt_curve hΦ hγ) (hasDerivAt_curve_fderiv hΦ hγ v₁)
    (hasDerivAt_curve_fderiv hΦ hγ v₂)

/-- Differentiating `|Φ|² = 1`: every first derivative of `Φ` is orthogonal to `Φ`. -/
lemma orth_fderiv (hunit : ∀ y, Φ y ⬝ᵥ Φ y = 1) (y w : E3) : Φ y ⬝ᵥ fderiv ℝ Φ y w = 0 := by
  have hγ : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
  have h := hasDerivAt_dot (hasDerivAt_curve hΦ hγ) (hasDerivAt_curve hΦ hγ)
  have hc : (fun s : ℝ => Φ (y + s • w) ⬝ᵥ Φ (y + s • w)) = fun _ => (1:ℝ) := funext fun s => hunit _
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  simp only [zero_smul, add_zero] at h0
  rw [dotProduct_comm] at h0
  linarith

lemma fderiv2_symm' (y v w : E3) :
    fderiv ℝ (fderiv ℝ Φ) y v w = fderiv ℝ (fderiv ℝ Φ) y w v :=
  (hΦ.contDiffAt.isSymmSndFDerivAt (by simp)) v w

/-- **The homotopy identity, pointwise.** -/
theorem homotopy_pointwise (hunit : ∀ y, Φ y ⬝ᵥ Φ y = 1) (y : E3) :
    tripleDeriv Φ y vT vΘ vΦ = tripleDeriv Φ y vΘ vT vΦ + tripleDeriv Φ y vΦ vΘ vT := by
  have hT0 : triple (fderiv ℝ Φ y vT) (fderiv ℝ Φ y vΘ) (fderiv ℝ Φ y vΦ) = 0 :=
    triple_eq_zero_of_orth (hunit y) (orth_fderiv hΦ hunit y vT) (orth_fderiv hΦ hunit y vΘ)
      (orth_fderiv hΦ hunit y vΦ)
  unfold tripleDeriv
  rw [fderiv2_symm' hΦ y vΘ vT, fderiv2_symm' hΦ y vΦ vT, fderiv2_symm' hΦ y vΦ vΘ,
    triple_swap12 (fderiv ℝ Φ y vT), triple_swap13 (fderiv ℝ Φ y vT),
    triple_swap23 (Φ y) (fderiv ℝ Φ y vT)]
  linear_combination 3 * hT0

/-- **The homotopy identity (`eq:bochnerint`, eq. (53)).** For a `C²` family of points of the
unit sphere, `∂_t⟨Φ, Φ_θ ⨯₃ Φ_φ⟩ = ∂_θ⟨Φ, Φ_t ⨯₃ Φ_φ⟩ + ∂_φ⟨Φ, Φ_θ ⨯₃ Φ_t⟩`. -/
theorem homotopy_identity (hunit : ∀ y, Φ y ⬝ᵥ Φ y = 1) (t θ φ : ℝ) :
    ∃ Jt Fθ Fφ : ℝ, HasDerivAt (fun t => areaJ Φ (t, θ, φ)) Jt t ∧
      HasDerivAt (fun θ => fluxΘ Φ (t, θ, φ)) Fθ θ ∧
      HasDerivAt (fun φ => fluxΦ Φ (t, θ, φ)) Fφ φ ∧ Jt = Fθ + Fφ :=
  ⟨_, _, _, hasDerivAt_tripleCurve hΦ (hasDerivAt_lineT θ φ t) vΘ vΦ,
    hasDerivAt_tripleCurve hΦ (hasDerivAt_lineΘ t φ θ) vT vΦ,
    hasDerivAt_tripleCurve hΦ (hasDerivAt_lineΦ t θ φ) vΘ vT, homotopy_pointwise hΦ hunit _⟩

lemma continuous_tripleDeriv (w v₁ v₂ : E3) : Continuous fun y => tripleDeriv Φ y w v₁ v₂ := by
  have c0 := hΦ.continuous
  have c1 := hΦ.continuous_fderiv (by norm_num)
  have c2 := (hΦ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have a := fun v : E3 => c1.clm_apply (continuous_const (y := v))
  have b2 := fun v₁ v₂ : E3 => (c2.clm_apply (continuous_const (y := v₁))).clm_apply
    (continuous_const (y := v₂))
  unfold tripleDeriv
  exact ((cont_triple (a w) (a v₁) (a v₂)).add (cont_triple c0 (b2 w v₁) (a v₂))).add
    (cont_triple c0 (a v₁) (b2 w v₂))

lemma continuous_areaJ : Continuous (areaJ Φ) := by
  have c1 := hΦ.continuous_fderiv (by norm_num)
  exact cont_triple hΦ.continuous (c1.clm_apply continuous_const) (c1.clm_apply continuous_const)

/-- A derivative along a coordinate line is the corresponding coordinate derivative. -/
lemma fderiv_eq_of_line {γ : ℝ → E3} {w : E3} {s : ℝ} {V : V3} (hγ : HasDerivAt γ w s)
    (hV : HasDerivAt (fun s => Φ (γ s)) V s) : fderiv ℝ Φ (γ s) w = V :=
  (hasDerivAt_curve hΦ hγ).unique hV

/-- **Degree one.** Let `Φ(t, θ, φ)` be a `C²` family of points of the unit sphere with
`Φ(0, ·) = n` (the identity in spherical coordinates), constant on each coordinate pole and
`2π`-periodic in `φ`. Then the pulled-back area at `t = 1` is that of the round sphere:
`∫_0^π ∫_0^{2π} ⟨Φ, Φ_θ ⨯₃ Φ_φ⟩(1, θ, φ) dφ dθ = 4π`. -/
theorem degree_one (hunit : ∀ y, Φ y ⬝ᵥ Φ y = 1) (h0 : ∀ θ φ, Φ (0, θ, φ) = nVec θ φ)
    (hN : ∀ t φ, Φ (t, 0, φ) = Φ (t, 0, 0)) (hS : ∀ t φ, Φ (t, π, φ) = Φ (t, π, 0))
    (hper : ∀ t θ, Φ (t, θ, 2 * π) = Φ (t, θ, 0)) :
    ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, areaJ Φ (1, θ, φ) = 4 * π := by
  set G : ℝ → ℝ → ℝ → ℝ := fun t θ φ => tripleDeriv Φ (t, θ, φ) vT vΘ vΦ with hG
  have hGc : Continuous fun q : ℝ × ℝ × ℝ => G q.1 q.2.1 q.2.2 := by
    simpa [hG] using continuous_tripleDeriv hΦ vT vΘ vΦ
  -- Step 1: for each `t`, the sky integral of `∂_t J` vanishes (Stokes in coordinates).
  have hstep1 : ∀ t, ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, G t θ φ = 0 := by
    intro t
    have hpoleN : ∀ φ, fderiv ℝ Φ (t, 0, φ) vΦ = 0 := fun φ => by
      apply fderiv_eq_of_line hΦ (hasDerivAt_lineΦ t 0 φ)
      have : (fun φ : ℝ => Φ (t, 0, φ)) = fun _ => Φ (t, 0, 0) := funext (hN t)
      rw [this]; exact hasDerivAt_const _ _
    have hpoleS : ∀ φ, fderiv ℝ Φ (t, π, φ) vΦ = 0 := fun φ => by
      apply fderiv_eq_of_line hΦ (hasDerivAt_lineΦ t π φ)
      have : (fun φ : ℝ => Φ (t, π, φ)) = fun _ => Φ (t, π, 0) := funext (hS t)
      rw [this]; exact hasDerivAt_const _ _
    have hperΘ : ∀ θ, fderiv ℝ Φ (t, θ, 2 * π) vΘ = fderiv ℝ Φ (t, θ, 0) vΘ := fun θ => by
      apply fderiv_eq_of_line hΦ (hasDerivAt_lineΘ t (2 * π) θ)
      have : (fun θ : ℝ => Φ (t, θ, 2 * π)) = fun θ => Φ (t, θ, 0) := funext (hper t)
      rw [this]; exact hasDerivAt_curve hΦ (hasDerivAt_lineΘ t 0 θ)
    have hperT : ∀ θ, fderiv ℝ Φ (t, θ, 2 * π) vT = fderiv ℝ Φ (t, θ, 0) vT := fun θ => by
      apply fderiv_eq_of_line hΦ (hasDerivAt_lineT θ (2 * π) t)
      have : (fun t : ℝ => Φ (t, θ, 2 * π)) = fun t => Φ (t, θ, 0) :=
        funext fun t => hper t θ
      rw [this]; exact hasDerivAt_curve hΦ (hasDerivAt_lineT θ 0 t)
    have hcΘ : Continuous (Function.uncurry fun θ φ => tripleDeriv Φ (t, θ, φ) vΘ vT vΦ) :=
      (continuous_tripleDeriv hΦ vΘ vT vΦ).comp (by fun_prop)
    have hcΦ : Continuous (Function.uncurry fun θ φ => tripleDeriv Φ (t, θ, φ) vΦ vΘ vT) :=
      (continuous_tripleDeriv hΦ vΦ vΘ vT).comp (by fun_prop)
    have key := stokes_coord (P := fun θ φ => fluxΘ Φ (t, θ, φ))
      (W := fun θ φ => fluxΦ Φ (t, θ, φ))
      (fun θ φ => hasDerivAt_tripleCurve hΦ (hasDerivAt_lineΘ t φ θ) vT vΦ)
      (fun θ φ => hasDerivAt_tripleCurve hΦ (hasDerivAt_lineΦ t θ φ) vΘ vT) hcΘ hcΦ
      (fun φ => by simp only [fluxΘ, hpoleN, triple_zero_right])
      (fun φ => by simp only [fluxΘ, hpoleS, triple_zero_right])
      (fun θ => by simp only [fluxΦ, hper, hperΘ, hperT])
    rw [← key]
    congr 1; ext θ; congr 1; ext φ
    exact homotopy_pointwise hΦ hunit _
  -- Step 2: the fundamental theorem of calculus in `t`.
  have hstep2 : ∀ θ φ, areaJ Φ (1, θ, φ) - areaJ Φ (0, θ, φ) = ∫ t in (0:ℝ)..1, G t θ φ :=
    fun θ φ => by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_tripleCurve hΦ (hasDerivAt_lineT θ φ t) vΘ vΦ)
        ((hGc.comp (by fun_prop : Continuous fun t : ℝ => ((t, θ, φ) : E3))).intervalIntegrable
          _ _)]
      rfl
  -- Step 3: exchange the order of integration.
  have hJc : ∀ t, Continuous (Function.uncurry fun θ φ => areaJ Φ (t, θ, φ)) := fun t =>
    (continuous_areaJ hΦ).comp (by fun_prop)
  have hsub : (∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, areaJ Φ (1, θ, φ)) -
      ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, areaJ Φ (0, θ, φ) = 0 := by
    rw [← intervalIntegral.integral_sub
      ((continuous_inner_integral (hJc 1) _ _).intervalIntegrable _ _)
      ((continuous_inner_integral (hJc 0) _ _).intervalIntegrable _ _)]
    have h1 : ∀ θ, (∫ φ in (0:ℝ)..2 * π, areaJ Φ (1, θ, φ)) -
        ∫ φ in (0:ℝ)..2 * π, areaJ Φ (0, θ, φ) =
        ∫ t in (0:ℝ)..1, ∫ φ in (0:ℝ)..2 * π, G t θ φ := fun θ => by
      have hc1 : Continuous fun φ : ℝ => areaJ Φ (1, θ, φ) :=
        (continuous_areaJ hΦ).comp (by fun_prop)
      have hc0 : Continuous fun φ : ℝ => areaJ Φ (0, θ, φ) :=
        (continuous_areaJ hΦ).comp (by fun_prop)
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (hc0.intervalIntegrable _ _)]
      simp_rw [hstep2]
      have hc : Continuous (Function.uncurry fun φ t => G t θ φ) := by
        show Continuous fun p : ℝ × ℝ => G p.2 θ p.1
        exact hGc.comp (f := fun p : ℝ × ℝ => ((p.2, θ, p.1) : E3)) (by fun_prop)
      exact intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_prod hc _ _ _ _)
    simp_rw [h1]
    have hcin : Continuous fun p : (ℝ × ℝ) × ℝ => G p.1.2 p.1.1 p.2 :=
      hGc.comp (f := fun p : (ℝ × ℝ) × ℝ => ((p.1.2, p.1.1, p.2) : E3)) (by fun_prop)
    have hc : Continuous (Function.uncurry fun θ t => ∫ φ in (0:ℝ)..2 * π, G t θ φ) := by
      show Continuous fun q : ℝ × ℝ => ∫ φ in (0:ℝ)..2 * π, G q.2 q.1 φ
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) (φ : ℝ) => G q.2 q.1 φ) hcin _ _
    rw [intervalIntegral_intervalIntegral_swap (integrableOn_uIoc_prod hc _ _ _ _)]
    simp [hstep1]
  -- Step 4: the round sphere has pulled-back area `sin θ`.
  have hround : ∀ θ φ, areaJ Φ (0, θ, φ) = sin θ := fun θ φ => by
    have hθ : fderiv ℝ Φ (0, θ, φ) vΘ = eθ θ φ := by
      apply fderiv_eq_of_line hΦ (hasDerivAt_lineΘ 0 φ θ)
      have : (fun θ : ℝ => Φ (0, θ, φ)) = fun θ => nVec θ φ := funext fun θ => h0 θ φ
      rw [this]; exact hasDerivAt_nVec_θ θ φ
    have hφ : fderiv ℝ Φ (0, θ, φ) vΦ = sin θ • eφ θ φ := by
      apply fderiv_eq_of_line hΦ (hasDerivAt_lineΦ 0 θ φ)
      have : (fun φ : ℝ => Φ (0, θ, φ)) = fun φ => nVec θ φ := funext fun φ => h0 θ φ
      rw [this]; exact hasDerivAt_nVec_φ θ φ
    rw [areaJ, hθ, hφ, h0, triple_smul_right, triple, eθ_cross_eφ, nVec_dot_self, mul_one]
  have hJ0 : ∫ θ in (0:ℝ)..π, ∫ φ in (0:ℝ)..2 * π, areaJ Φ (0, θ, φ) = 4 * π := by
    simp_rw [hround]; exact integral_sin_sky
  linarith

end Homotopy

end

end NullPenrose.SphereCalculus
