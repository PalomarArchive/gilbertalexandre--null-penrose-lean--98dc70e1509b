module

public import Mathlib

/-!
# The conformal curvature equation in stereographic coordinates (`lem:unif`)

A metric on (a chart of) the sphere is conformally flat, `g = e^{2φ}(dx² + dy²)`; its Gauss curvature
is Liouville's `K[φ] = -e^{-2φ} Δφ`, its Laplace–Beltrami operator is `Δ_φ = e^{-2φ} Δ` and its area
density is `e^{2φ}`. Here `Δ` is the flat Laplacian `lap`, defined by iterated one-variable
derivatives along the coordinate lines.

* **The conformal law** (`gaussK_conformal`, `areaDensity_conformal`): under `q = e^{2u}g`,
  `K_q = e^{-2u}(K_g - Δ_g u)` and `dA_q = e^{2u} dA_g`. For the round metric this is
  `K = e^{-2u}(1 - Δ_γ u)` (`gaussK_round_conformal`).
* **The round sphere** (`gaussK_sphφ`): `φ_μ = log(2μ) - log(1 + μ²(x² + y²))`, the pull-back of
  the unit round metric by the dilation `x ↦ μx` of the stereographic chart (`μ = 1`: the round
  metric itself), has `K = 1` for every `μ > 0`.
* **Möbius non-uniqueness** (`mobius_uniformizes`): every `u_μ = φ_μ - φ_1` solves the
  uniformization equation `e^{-2u}(1 - Δ_γ u) = 1`; its first variation at `μ = 1` is the height
  `x₃ = (1 - r²)/(1 + r²)`, a first spherical harmonic (`hasDerivAt_mobius`), and it lies in the
  kernel of the linearized operator: `Δ_γ x₃ + 2x₃ = 0` (`lap_height`). This is why the
  normalization of `lem:unif` removes the first harmonics (the six conformal Killing fields).
* **The linearization** (`gaussK_linearization`): `d/dε K[φ_1 + εu]|_{ε=0} = -2u - Δ_γ u`, the
  operator `-Δ - 2` whose spectral inverse off `ℓ = 1` is `SpectralConformal.curvGreen`.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Real

/-! ## The flat Laplacian and Liouville's curvature -/

/-- The flat Laplacian `∂²_x f + ∂²_y f` through iterated one-variable derivatives. -/
def lap (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => f t y) s) x + deriv (fun s => deriv (fun t => f x t) s) y

/-- `f` is twice differentiable along every coordinate line. -/
def Diff2 (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, Differentiable ℝ (fun t => f t y) ∧ Differentiable ℝ (deriv fun t => f t y) ∧
    Differentiable ℝ (fun t => f x t) ∧ Differentiable ℝ (deriv fun t => f x t)

/-- **Gauss curvature of `e^{2φ}(dx² + dy²)`** (Liouville): `K[φ] = -e^{-2φ} Δφ`. -/
def gaussK (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := -Real.exp (-2 * φ x y) * lap φ x y

/-- **The Laplace–Beltrami operator of `e^{2φ}(dx² + dy²)`**: `Δ_φ u = e^{-2φ} Δu`. -/
def confLap (φ u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := Real.exp (-2 * φ x y) * lap u x y

/-- The area density `dA = e^{2φ} dx dy`. -/
def areaDensity (φ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := Real.exp (2 * φ x y)

lemma deriv_add_pt {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : deriv (fun t => f t + g t) x = deriv f x + deriv g x :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

lemma deriv_sub_pt {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : deriv (fun t => f t - g t) x = deriv f x - deriv g x :=
  (hf.hasDerivAt.sub hg.hasDerivAt).deriv

lemma deriv_const_mul_pt (c : ℝ) {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t => c * f t) x = c * deriv f x :=
  (hf.hasDerivAt.const_mul c).deriv

lemma deriv_add_line {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun t => f t + g t) = fun s => deriv f s + deriv g s :=
  funext fun s => deriv_add_pt (hf s) (hg s)

lemma deriv_sub_line {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    deriv (fun t => f t - g t) = fun s => deriv f s - deriv g s :=
  funext fun s => deriv_sub_pt (hf s) (hg s)

lemma deriv_const_mul_line (c : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun t => c * f t) = fun s => c * deriv f s :=
  funext fun s => deriv_const_mul_pt c (hf s)

/-- `Δ(φ + u) = Δφ + Δu`. -/
theorem lap_add {φ u : ℝ → ℝ → ℝ} (hφ : Diff2 φ) (hu : Diff2 u) (x y : ℝ) :
    lap (fun x y => φ x y + u x y) x y = lap φ x y + lap u x y := by
  obtain ⟨a1, a2, -, -⟩ := hφ x y
  obtain ⟨-, -, a3, a4⟩ := hφ x y
  obtain ⟨b1, b2, -, -⟩ := hu x y
  obtain ⟨-, -, b3, b4⟩ := hu x y
  unfold lap
  rw [deriv_add_line a1 b1, deriv_add_line a3 b3, deriv_add_pt (a2 x) (b2 x),
    deriv_add_pt (a4 y) (b4 y)]
  ring

/-- `Δ(c u) = c Δu`. -/
theorem lap_const_mul (c : ℝ) {u : ℝ → ℝ → ℝ} (hu : Diff2 u) (x y : ℝ) :
    lap (fun x y => c * u x y) x y = c * lap u x y := by
  obtain ⟨b1, b2, b3, b4⟩ := hu x y
  unfold lap
  rw [deriv_const_mul_line c b1, deriv_const_mul_line c b3, deriv_const_mul_pt c (b2 x),
    deriv_const_mul_pt c (b4 y)]
  ring

lemma diff2_const_mul (c : ℝ) {u : ℝ → ℝ → ℝ} (hu : Diff2 u) :
    Diff2 (fun x y => c * u x y) := fun x y => by
  obtain ⟨b1, b2, b3, b4⟩ := hu x y
  refine ⟨fun t => ((b1 t).hasDerivAt.const_mul c).differentiableAt, ?_,
    fun t => ((b3 t).hasDerivAt.const_mul c).differentiableAt, ?_⟩
  · rw [deriv_const_mul_line c b1]
    exact fun t => ((b2 t).hasDerivAt.const_mul c).differentiableAt
  · rw [deriv_const_mul_line c b3]
    exact fun t => ((b4 t).hasDerivAt.const_mul c).differentiableAt

/-- **The conformal law for the Gauss curvature.** For `q = e^{2u} g`, `g = e^{2φ}(dx² + dy²)`:
`K_q = e^{-2u}(K_g - Δ_g u)`. -/
theorem gaussK_conformal {φ u : ℝ → ℝ → ℝ} (hφ : Diff2 φ) (hu : Diff2 u) (x y : ℝ) :
    gaussK (fun x y => φ x y + u x y) x y =
      Real.exp (-2 * u x y) * (gaussK φ x y - confLap φ u x y) := by
  unfold gaussK confLap
  rw [lap_add hφ hu, show -2 * (φ x y + u x y) = -2 * u x y + -2 * φ x y by ring, Real.exp_add]
  ring

/-- **The conformal law for the area element**: `dA_q = e^{2u} dA_g`. -/
theorem areaDensity_conformal (φ u : ℝ → ℝ → ℝ) (x y : ℝ) :
    areaDensity (fun x y => φ x y + u x y) x y = Real.exp (2 * u x y) * areaDensity φ x y := by
  unfold areaDensity
  rw [show 2 * (φ x y + u x y) = 2 * u x y + 2 * φ x y by ring, Real.exp_add]

/-! ## The round sphere in stereographic coordinates -/

/-- `φ_μ = log(2μ) - log(1 + μ²(x² + y²))`: the round metric `4|dx|²/(1 + |x|²)²` pulled back by
`x ↦ μx` (`μ = 1`: the round metric). -/
def sphφ (μ : ℝ) (x y : ℝ) : ℝ := Real.log (2 * μ) - Real.log (1 + μ ^ 2 * (x ^ 2 + y ^ 2))

/-- The denominator `1 + μ²(t² + c)` is at least one. -/
lemma den_pos (μ t c : ℝ) (hc : 0 ≤ c) : 0 < 1 + μ ^ 2 * (t ^ 2 + c) := by positivity

lemma hasDerivAt_neg_mul (c t : ℝ) : HasDerivAt (fun t => -(c * t)) (-c) t :=
  (((hasDerivAt_id' t).const_mul c).neg).congr_deriv (by ring)

lemma hasDerivAt_den (μ t c : ℝ) :
    HasDerivAt (fun t => 1 + μ ^ 2 * (t ^ 2 + c)) (μ ^ 2 * (2 * t)) t :=
  ((((hasDerivAt_pow 2 t).add_const c).const_mul (μ ^ 2)).const_add 1).congr_deriv
    (by push_cast; ring)

/-- The first derivative of `φ_μ` along a coordinate line (`c` is the square of the other
coordinate). -/
lemma hasDerivAt_sph_line (μ c t : ℝ) (hc : 0 ≤ c) :
    HasDerivAt (fun t => Real.log (2 * μ) - Real.log (1 + μ ^ 2 * (t ^ 2 + c)))
      (-(2 * μ ^ 2 * t) / (1 + μ ^ 2 * (t ^ 2 + c))) t := by
  refine (((hasDerivAt_den μ t c).log (den_pos μ t c hc).ne').const_sub
    (Real.log (2 * μ))).congr_deriv ?_
  ring

/-- The second derivative of `φ_μ` along a coordinate line. -/
lemma hasDerivAt_sph_line' (μ c t : ℝ) (hc : 0 ≤ c) :
    HasDerivAt (fun t => -(2 * μ ^ 2 * t) / (1 + μ ^ 2 * (t ^ 2 + c)))
      (-(2 * μ ^ 2 * (1 + μ ^ 2 * (c - t ^ 2))) / (1 + μ ^ 2 * (t ^ 2 + c)) ^ 2) t := by
  have hD := den_pos μ t c hc
  refine ((hasDerivAt_neg_mul (2 * μ ^ 2) t).div (hasDerivAt_den μ t c) hD.ne').congr_deriv ?_
  field_simp
  ring

lemma deriv2_eq {f f₁ : ℝ → ℝ} {x c : ℝ} (hf : ∀ t, HasDerivAt f (f₁ t) t)
    (hf₁ : HasDerivAt f₁ c x) : deriv (fun s => deriv f s) x = c := by
  have : deriv f = f₁ := funext fun t => (hf t).deriv
  show deriv (deriv f) x = c
  rw [this]
  exact hf₁.deriv

lemma sphφ_line_x (μ y : ℝ) :
    (fun t => sphφ μ t y) = fun t => Real.log (2 * μ) - Real.log (1 + μ ^ 2 * (t ^ 2 + y ^ 2)) :=
  rfl

lemma sphφ_line_y (μ x : ℝ) :
    (fun t => sphφ μ x t) = fun t => Real.log (2 * μ) - Real.log (1 + μ ^ 2 * (t ^ 2 + x ^ 2)) := by
  funext t; unfold sphφ; ring_nf

/-- **`Δφ_μ = -4μ²/(1 + μ²|x|²)²`.** -/
theorem lap_sphφ (μ x y : ℝ) :
    lap (sphφ μ) x y = -(4 * μ ^ 2) / (1 + μ ^ 2 * (x ^ 2 + y ^ 2)) ^ 2 := by
  unfold lap
  rw [sphφ_line_x, sphφ_line_y,
    deriv2_eq (fun t => hasDerivAt_sph_line μ (y ^ 2) t (sq_nonneg y))
      (hasDerivAt_sph_line' μ (y ^ 2) x (sq_nonneg y)),
    deriv2_eq (fun t => hasDerivAt_sph_line μ (x ^ 2) t (sq_nonneg x))
      (hasDerivAt_sph_line' μ (x ^ 2) y (sq_nonneg x))]
  have hD := den_pos μ x (y ^ 2) (sq_nonneg y)
  rw [show 1 + μ ^ 2 * (y ^ 2 + x ^ 2) = 1 + μ ^ 2 * (x ^ 2 + y ^ 2) by ring]
  field_simp
  ring

lemma diff2_sphφ (μ : ℝ) : Diff2 (sphφ μ) := fun x y => by
  have h1 := fun t => hasDerivAt_sph_line μ (y ^ 2) t (sq_nonneg y)
  have h2 := fun t => hasDerivAt_sph_line μ (x ^ 2) t (sq_nonneg x)
  have e1 : (deriv fun t => sphφ μ t y) = fun t => -(2 * μ ^ 2 * t) / (1 + μ ^ 2 * (t ^ 2 + y ^ 2)) := by
    rw [sphφ_line_x]; exact funext fun t => (h1 t).deriv
  have e2 : (deriv fun t => sphφ μ x t) = fun t => -(2 * μ ^ 2 * t) / (1 + μ ^ 2 * (t ^ 2 + x ^ 2)) := by
    rw [sphφ_line_y]; exact funext fun t => (h2 t).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sphφ_line_x]; exact fun t => (h1 t).differentiableAt
  · rw [e1]; exact fun t => (hasDerivAt_sph_line' μ (y ^ 2) t (sq_nonneg y)).differentiableAt
  · rw [sphφ_line_y]; exact fun t => (h2 t).differentiableAt
  · rw [e2]; exact fun t => (hasDerivAt_sph_line' μ (x ^ 2) t (sq_nonneg x)).differentiableAt

/-- **The round sphere has `K = 1`**, in every dilated stereographic chart. -/
theorem gaussK_sphφ {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) : gaussK (sphφ μ) x y = 1 := by
  unfold gaussK
  rw [lap_sphφ]
  set D := 1 + μ ^ 2 * (x ^ 2 + y ^ 2) with hDdef
  have hD : 0 < D := den_pos μ x (y ^ 2) (sq_nonneg y)
  have h2μ : 0 < 2 * μ := by linarith
  have hexp : Real.exp (-2 * sphφ μ x y) = (D / (2 * μ)) ^ 2 := by
    unfold sphφ
    rw [← hDdef, show -2 * (Real.log (2 * μ) - Real.log D) =
        Real.log (D / (2 * μ)) + Real.log (D / (2 * μ)) by
          rw [Real.log_div hD.ne' h2μ.ne']; ring,
      Real.exp_add, Real.exp_log (div_pos hD h2μ)]
    ring
  rw [hexp]
  field_simp
  ring

/-- **The curvature equation over the round sphere**: `K_{e^{2u}γ} = e^{-2u}(1 - Δ_γ u)`. -/
theorem gaussK_round_conformal {u : ℝ → ℝ → ℝ} (hu : Diff2 u) (x y : ℝ) :
    gaussK (fun x y => sphφ 1 x y + u x y) x y =
      Real.exp (-2 * u x y) * (1 - confLap (sphφ 1) u x y) := by
  rw [gaussK_conformal (diff2_sphφ 1) hu, gaussK_sphφ one_pos]

/-! ## Möbius non-uniqueness and the first harmonics -/

/-- The conformal factor `u_μ = φ_μ - φ_1` of the dilation `x ↦ μx` relative to the round
metric. -/
def mobU (μ : ℝ) (x y : ℝ) : ℝ := sphφ μ x y - sphφ 1 x y

lemma diff2_sub {f g : ℝ → ℝ → ℝ} (hf : Diff2 f) (hg : Diff2 g) :
    Diff2 (fun x y => f x y - g x y) := by
  intro x y
  obtain ⟨a1, a2, a3, a4⟩ := hf x y
  obtain ⟨b1, b2, b3, b4⟩ := hg x y
  refine ⟨fun t => ((a1 t).hasDerivAt.sub (b1 t).hasDerivAt).differentiableAt, ?_,
    fun t => ((a3 t).hasDerivAt.sub (b3 t).hasDerivAt).differentiableAt, ?_⟩
  · rw [deriv_sub_line a1 b1]
    exact fun t => ((a2 t).hasDerivAt.sub (b2 t).hasDerivAt).differentiableAt
  · rw [deriv_sub_line a3 b3]
    exact fun t => ((a4 t).hasDerivAt.sub (b4 t).hasDerivAt).differentiableAt

/-- **Every dilation uniformizes**: `u_μ` solves `e^{-2u}(1 - Δ_γ u) = 1` for every `μ > 0`, so
the uniformization equation has (at least) a one-parameter family of solutions through `u = 0`. -/
theorem mobius_uniformizes {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) :
    Real.exp (-2 * mobU μ x y) * (1 - confLap (sphφ 1) (mobU μ) x y) = 1 := by
  have hu : Diff2 (mobU μ) := diff2_sub (diff2_sphφ μ) (diff2_sphφ 1)
  rw [← gaussK_round_conformal hu]
  have e : (fun x y => sphφ 1 x y + mobU μ x y) = sphφ μ := by
    funext x y; unfold mobU; ring
  rw [e, gaussK_sphφ hμ]

/-- **The first variation of the dilations is the height `x₃ = (1 - r²)/(1 + r²)`**, a first
spherical harmonic. -/
theorem hasDerivAt_mobius (x y : ℝ) :
    HasDerivAt (fun μ => mobU μ x y) ((1 - (x ^ 2 + y ^ 2)) / (1 + (x ^ 2 + y ^ 2))) 1 := by
  have hr : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hlog1 := ((hasDerivAt_id' (1 : ℝ)).const_mul (2 : ℝ)).log (by norm_num)
  have hden := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (x ^ 2 + y ^ 2)).const_add (1 : ℝ)
  have hlog2 := hden.log (by positivity)
  refine ((hlog1.sub hlog2).sub_const (sphφ 1 x y)).congr_deriv ?_
  have : (0 : ℝ) < 1 + (x ^ 2 + y ^ 2) := by positivity
  field_simp
  ring

/-- The height `x₃ = (1 - r²)/(1 + r²) = 2/(1 + r²) - 1`. -/
def height (x y : ℝ) : ℝ := (1 - (x ^ 2 + y ^ 2)) / (1 + (x ^ 2 + y ^ 2))

lemma height_line (c t : ℝ) (hc : 0 ≤ c) :
    (1 - (t ^ 2 + c)) / (1 + (t ^ 2 + c)) = 2 / (1 + (t ^ 2 + c)) - 1 := by
  have : 0 < 1 + (t ^ 2 + c) := by positivity
  field_simp
  ring

lemma hasDerivAt_height_line (c t : ℝ) (hc : 0 ≤ c) :
    HasDerivAt (fun t => 2 / (1 + (t ^ 2 + c)) - 1) (-(4 * t) / (1 + (t ^ 2 + c)) ^ 2) t := by
  have hD : (1 : ℝ) + (t ^ 2 + c) ≠ 0 := by positivity
  have hd : HasDerivAt (fun t => 1 + (t ^ 2 + c)) (2 * t) t :=
    (((hasDerivAt_pow 2 t).add_const c).const_add 1).congr_deriv (by push_cast; ring)
  refine (((hasDerivAt_const t (2 : ℝ)).div hd hD).sub_const 1).congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_height_line' (c t : ℝ) (hc : 0 ≤ c) :
    HasDerivAt (fun t => -(4 * t) / (1 + (t ^ 2 + c)) ^ 2)
      ((12 * t ^ 2 - 4 - 4 * c) / (1 + (t ^ 2 + c)) ^ 3) t := by
  have hD : (0 : ℝ) < 1 + (t ^ 2 + c) := by positivity
  have h0 : HasDerivAt (fun t => 1 + (t ^ 2 + c)) (2 * t) t :=
    (((hasDerivAt_pow 2 t).add_const c).const_add 1).congr_deriv (by push_cast; ring)
  have hd : HasDerivAt (fun t => (1 + (t ^ 2 + c)) ^ 2) (2 * (1 + (t ^ 2 + c)) * (2 * t)) t :=
    (h0.pow 2).congr_deriv (by push_cast; ring)
  refine ((hasDerivAt_neg_mul 4 t).div hd (by positivity)).congr_deriv ?_
  field_simp
  ring

/-- **The height lies in the kernel of the linearized curvature operator**:
`Δ_γ x₃ + 2x₃ = 0`, i.e. `Δx₃ = -8(1 - r²)/(1 + r²)³`. -/
theorem lap_height (x y : ℝ) :
    confLap (sphφ 1) height x y + 2 * height x y = 0 := by
  have ex : (fun t => height t y) = fun t => 2 / (1 + (t ^ 2 + y ^ 2)) - 1 := by
    funext t; unfold height; exact height_line (y ^ 2) t (sq_nonneg y)
  have ey : (fun t => height x t) = fun t => 2 / (1 + (t ^ 2 + x ^ 2)) - 1 := by
    funext t; unfold height
    rw [show x ^ 2 + t ^ 2 = t ^ 2 + x ^ 2 by ring]
    exact height_line (x ^ 2) t (sq_nonneg x)
  have hlap : lap height x y = 8 * ((x ^ 2 + y ^ 2) - 1) / (1 + (x ^ 2 + y ^ 2)) ^ 3 := by
    unfold lap
    rw [ex, ey,
      deriv2_eq (fun t => hasDerivAt_height_line (y ^ 2) t (sq_nonneg y))
        (hasDerivAt_height_line' (y ^ 2) x (sq_nonneg y)),
      deriv2_eq (fun t => hasDerivAt_height_line (x ^ 2) t (sq_nonneg x))
        (hasDerivAt_height_line' (x ^ 2) y (sq_nonneg x))]
    rw [show 1 + (y ^ 2 + x ^ 2) = 1 + (x ^ 2 + y ^ 2) by ring]
    have : (0 : ℝ) < 1 + (x ^ 2 + y ^ 2) := by positivity
    field_simp
    ring
  have hexp : Real.exp (-2 * sphφ 1 x y) = ((1 + (x ^ 2 + y ^ 2)) / 2) ^ 2 := by
    have hD : (0 : ℝ) < 1 + 1 ^ 2 * (x ^ 2 + y ^ 2) := den_pos 1 x (y ^ 2) (sq_nonneg y)
    unfold sphφ
    rw [show -2 * (Real.log (2 * 1) - Real.log (1 + 1 ^ 2 * (x ^ 2 + y ^ 2))) =
        Real.log ((1 + 1 ^ 2 * (x ^ 2 + y ^ 2)) / 2) +
          Real.log ((1 + 1 ^ 2 * (x ^ 2 + y ^ 2)) / 2) by
          rw [Real.log_div hD.ne' (by norm_num), mul_one]; ring,
      Real.exp_add, Real.exp_log (by positivity)]
    ring
  unfold confLap
  rw [hlap, hexp]
  unfold height
  have : (0 : ℝ) < 1 + (x ^ 2 + y ^ 2) := by positivity
  field_simp
  ring

/-! ## The linearization of the curvature at the round metric -/

/-- **The linearized curvature operator is `-Δ_γ - 2`**:
`d/dε K[φ_1 + εu]|_{ε = 0} = -2u - Δ_γ u`. -/
theorem gaussK_linearization {u : ℝ → ℝ → ℝ} (hu : Diff2 u) (x y : ℝ) :
    HasDerivAt (fun ε => gaussK (fun x y => sphφ 1 x y + ε * u x y) x y)
      (-2 * u x y - confLap (sphφ 1) u x y) 0 := by
  have hform : (fun ε => gaussK (fun x y => sphφ 1 x y + ε * u x y) x y) =
      fun ε => Real.exp (-2 * (ε * u x y)) * (1 - ε * confLap (sphφ 1) u x y) := by
    funext ε
    rw [gaussK_round_conformal (diff2_const_mul ε hu)]
    unfold confLap
    rw [lap_const_mul ε hu]
    ring
  rw [hform]
  have h1 : HasDerivAt (fun ε : ℝ => Real.exp (-2 * (ε * u x y)))
      (Real.exp (-2 * (0 * u x y)) * (-2 * u x y)) 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).mul_const (u x y)).const_mul (-2)).exp
    convert this using 1; ring
  have h2 : HasDerivAt (fun ε : ℝ => 1 - ε * confLap (sphφ 1) u x y)
      (-confLap (sphφ 1) u x y) 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).mul_const (confLap (sphφ 1) u x y)).const_sub 1
    convert this using 1; ring
  convert h1.mul h2 using 1
  simp
  ring

end

end NullPenrose.Uniformization
