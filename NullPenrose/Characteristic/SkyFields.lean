module

public import NullPenrose.NonzeroImpactAndBalance

/-!
# Ambient calculus on the sky for families of fields

Coordinate flux forms of gradients, Laplacians and divergences of ambient fields on `ℝ³`,
restricted to the unit sphere through `nVec θ φ`, for a single field and for a family of
fields depending jointly on an affine parameter `s`. These discharge the Stokes and
Gauss–Bonnet inputs of `NonzeroImpactAndBalance.BalanceDatum` from `SphereCalculus`.

* `grad f x`, `gx G p` — the ambient gradient of `f : ℝ³ → ℝ` and the `x`-gradient of
  `G : ℝ × ℝ³ → ℝ`, with `grad f x ⬝ᵥ v = Df(x) v` (`grad_dot`, `gx_dot`).
* `lapS f` — the spherical Laplacian `div_S ∇f - 2 ∂_n f`; its coordinate flux is
  `(sin θ ∂_θ f, ∂_φ f / sin θ)`, written without division (`hasDerivAt_gradFluxθ`).
* `jfθ G`, `jfφ G` — the coordinate fluxes `sin θ ⟨G(s, n), eθ⟩`, `⟨G(s, n), eφ⟩` of a jointly
  `C¹` family of ambient fields, jointly `C¹` in `(s, θ, φ)`, with `θ`- and `φ`-derivatives whose
  sum is `sin θ div_S G_s - 2 sin θ ⟨G_s, n⟩` (`jflux_sum`).
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance

/-! ## Coordinates of the sky -/

lemma contDiff_nVec : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => nVec p.1 p.2) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [nVec] <;> fun_prop

lemma contDiff_eθ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => eθ p.1 p.2) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [eθ] <;> fun_prop

lemma contDiff_eφ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => eφ p.1 p.2) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [eφ] <;> fun_prop

lemma contDiff_dot {n : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → V3} (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun x => u x ⬝ᵥ v x) := by
  have hu' := fun i => contDiff_pi.1 hu i
  have hv' := fun i => contDiff_pi.1 hv i
  simp only [dot3]
  exact (((hu' 0).mul (hv' 0)).add ((hu' 1).mul (hv' 1))).add ((hu' 2).mul (hv' 2))

lemma nVec_periodic0 (θ : ℝ) : nVec θ (2 * π) = nVec θ 0 := by
  have := nVec_periodic (θ := θ) (φ := 0); simpa using this

lemma eθ_periodic0 (θ : ℝ) : eθ θ (2 * π) = eθ θ 0 := by
  have := eθ_periodic (θ := θ) (φ := 0); simpa using this

lemma eφ_periodic0 (θ : ℝ) : eφ θ (2 * π) = eφ θ 0 := by
  have := eφ_periodic (θ := θ) (φ := 0); simpa using this

/-- A sky point is a unit vector. -/
lemma nVec_unit (θ φ : ℝ) : nVec θ φ ⬝ᵥ nVec θ φ = 1 := nVec_dot_self θ φ

/-! ## Linear functionals on `ℝ³` -/

lemma clm_expand (L : V3 →L[ℝ] ℝ) (v : V3) :
    L v = L (Pi.single 0 1) * v 0 + L (Pi.single 1 1) * v 1 + L (Pi.single 2 1) * v 2 := by
  have hv : v = v 0 • (Pi.single 0 1 : V3) + v 1 • (Pi.single 1 1 : V3) +
      v 2 • (Pi.single 2 1 : V3) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-! ## The gradient of an ambient function -/

/-- The ambient gradient `∇f(x) = (Df(x) e_i)_i`. -/
def grad (f : V3 → ℝ) (x : V3) : V3 := fun i => fderiv ℝ f x (Pi.single i 1)

lemma grad_dot (f : V3 → ℝ) (x v : V3) : grad f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [dot3, clm_expand (fderiv ℝ f x) v]
  simp only [grad]

lemma contDiff_grad {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (grad f) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  refine contDiff_pi.2 fun i => ?_
  exact hd.clm_apply contDiff_const

lemma hasDerivAt_comp_nVec_θ {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) (θ φ : ℝ) :
    HasDerivAt (fun θ => f (nVec θ φ)) (fderiv ℝ f (nVec θ φ) (eθ θ φ)) θ :=
  ((hf.differentiable one_ne_zero) (nVec θ φ)).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_nVec_θ θ φ)

lemma hasDerivAt_comp_nVec_φ {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) (θ φ : ℝ) :
    HasDerivAt (fun φ => f (nVec θ φ)) (fderiv ℝ f (nVec θ φ) (sin θ • eφ θ φ)) φ :=
  ((hf.differentiable one_ne_zero) (nVec θ φ)).hasFDerivAt.comp_hasDerivAt φ
    (hasDerivAt_nVec_φ θ φ)

lemma continuous_fderiv_nVec {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) {v : ℝ × ℝ → V3}
    (hv : Continuous v) : Continuous fun p : ℝ × ℝ => fderiv ℝ f (nVec p.1 p.2) (v p) :=
  ((hf.continuous_fderiv one_ne_zero).comp continuous_nVec).clm_apply hv

/-- The spherical Laplacian `Δ_S f = div_S ∇f - 2 ∂_n f` of an ambient function. -/
def lapS (f : V3 → ℝ) (θ φ : ℝ) : ℝ :=
  divS (grad f) θ φ - 2 * (grad f (nVec θ φ) ⬝ᵥ nVec θ φ)

/-- The `θ`-flux `sin θ ∂_θ f` of `∇f`. -/
def gFθ (f : V3 → ℝ) (θ φ : ℝ) : ℝ := sin θ * (grad f (nVec θ φ) ⬝ᵥ eθ θ φ)

/-- The `φ`-flux `⟨∇f, eφ⟩` of `∇f`. -/
def gFφ (f : V3 → ℝ) (θ φ : ℝ) : ℝ := grad f (nVec θ φ) ⬝ᵥ eφ θ φ

/-- `∂_θ` of the `θ`-flux of an ambient field `b`. -/
def bFθ' (b : V3 → V3) (θ φ : ℝ) : ℝ :=
  cos θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ) +
    sin θ * (fderiv ℝ b (nVec θ φ) (eθ θ φ) ⬝ᵥ eθ θ φ - b (nVec θ φ) ⬝ᵥ nVec θ φ)

/-- `∂_φ` of the `φ`-flux of an ambient field `b`. -/
def bFφ' (b : V3 → V3) (θ φ : ℝ) : ℝ :=
  sin θ * (fderiv ℝ b (nVec θ φ) (eφ θ φ) ⬝ᵥ eφ θ φ - b (nVec θ φ) ⬝ᵥ nVec θ φ) -
    cos θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ)

lemma bF_sum (b : V3 → V3) (θ φ : ℝ) :
    bFθ' b θ φ + bFφ' b θ φ = sin θ * divS b θ φ - 2 * sin θ * (b (nVec θ φ) ⬝ᵥ nVec θ φ) :=
  divergence_formula θ φ

lemma continuous_bFθ' {b : V3 → V3} (hb : ContDiff ℝ 1 b) : C2 (bFθ' b) := by
  have h1 := continuous_comp_nVec hb
  have h2 := continuous_fderiv_frame hb continuous_eθ
  exact ((continuous_cos.comp continuous_fst).mul (h1.dotProduct continuous_eθ)).add
    ((continuous_sin.comp continuous_fst).mul ((h2.dotProduct continuous_eθ).sub
      (h1.dotProduct continuous_nVec)))

lemma continuous_bFφ' {b : V3 → V3} (hb : ContDiff ℝ 1 b) : C2 (bFφ' b) := by
  have h1 := continuous_comp_nVec hb
  have h2 := continuous_fderiv_frame hb continuous_eφ
  exact ((continuous_sin.comp continuous_fst).mul ((h2.dotProduct continuous_eφ).sub
    (h1.dotProduct continuous_nVec))).sub
      ((continuous_cos.comp continuous_fst).mul (h1.dotProduct continuous_eθ))

/-- **The coordinate flux of an ambient `C¹` field is a `SkyFlux`.** -/
lemma skyFlux_field {b : V3 → V3} (hb : ContDiff ℝ 1 b) :
    SkyFlux (fun θ φ => sin θ * (b (nVec θ φ) ⬝ᵥ eθ θ φ)) (fun θ φ => b (nVec θ φ) ⬝ᵥ eφ θ φ)
      (bFθ' b) (bFφ' b) where
  hP θ φ := hasDerivAt_flux_θ hb θ φ
  hW θ φ := hasDerivAt_flux_φ hb θ φ
  hPc := (continuous_sin.comp continuous_fst).mul
    ((continuous_comp_nVec hb).dotProduct continuous_eθ)
  hWc := (continuous_comp_nVec hb).dotProduct continuous_eφ
  hPθc := continuous_bFθ' hb
  hWφc := continuous_bFφ' hb
  hP0 φ := by simp
  hPπ φ := by simp
  hWper θ := by rw [nVec_periodic0, eφ_periodic0]

lemma gFθ_eq (f : V3 → ℝ) (θ φ : ℝ) :
    gFθ f θ φ = sin θ * (grad f (nVec θ φ) ⬝ᵥ eθ θ φ) := rfl

/-- **The flux form of the spherical Laplacian**: `∂_θ(sin θ ∂_θ f) + ∂_φ ⟨∇f, eφ⟩ =
sin θ Δ_S f` for an ambient `C²` function. -/
lemma lap_flux {f : V3 → ℝ} (θ φ : ℝ) :
    bFθ' (grad f) θ φ + bFφ' (grad f) θ φ = sin θ * lapS f θ φ := by
  rw [bF_sum, lapS]; ring

lemma continuous_lapS {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) : C2 (lapS f) := by
  have hg := contDiff_grad hf
  exact (continuous_divS hg).sub (continuous_const.mul
    ((continuous_comp_nVec hg).dotProduct continuous_nVec))

/-! ## Tangential projection -/

/-- The tangential projection `v - ⟨v, x⟩x`. -/
def tproj (x v : V3) : V3 := v - (v ⬝ᵥ x) • x

lemma tproj_tangent {x : V3} (hx : x ⬝ᵥ x = 1) (v : V3) : tproj x v ⬝ᵥ x = 0 := by
  simp only [tproj, sub_dotProduct, smul_dotProduct, hx, smul_eq_mul, mul_one, sub_self]

lemma tproj_dot_tan {x w : V3} (hw : w ⬝ᵥ x = 0) (v : V3) : tproj x v ⬝ᵥ w = v ⬝ᵥ w := by
  simp only [tproj, sub_dotProduct, smul_dotProduct, dotProduct_comm x w, hw, smul_eq_mul,
    mul_zero, sub_zero]

lemma contDiff_tproj {n : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E → V3} (hx : ContDiff ℝ n x) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun y => tproj (x y) (v y)) :=
  hv.sub ((contDiff_dot hv hx).smul hx)

/-- The tangential gradient `∇_S f = ∇f - ∂_n f n`. -/
def tgrad (f : V3 → ℝ) (x : V3) : V3 := tproj x (grad f x)

lemma contDiff_tgrad {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (tgrad f) :=
  contDiff_tproj contDiff_id (contDiff_grad hf)

lemma tgrad_dot_eθ (f : V3 → ℝ) (θ φ : ℝ) :
    tgrad f (nVec θ φ) ⬝ᵥ eθ θ φ = fderiv ℝ f (nVec θ φ) (eθ θ φ) := by
  rw [tgrad, tproj_dot_tan, grad_dot]
  rw [dotProduct_comm]; exact nVec_dot_eθ θ φ

lemma tgrad_dot_eφ (f : V3 → ℝ) (θ φ : ℝ) :
    tgrad f (nVec θ φ) ⬝ᵥ eφ θ φ = fderiv ℝ f (nVec θ φ) (eφ θ φ) := by
  rw [tgrad, tproj_dot_tan, grad_dot]
  rw [dotProduct_comm]; exact nVec_dot_eφ θ φ

/-! ## Families of fields depending on an affine parameter -/

section Joint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Derivative of a slice** `x ↦ G(s, x)` of a jointly differentiable map. -/
lemma fderiv_slice {G : ℝ × V3 → F} {s : ℝ} {x : V3} (hG : DifferentiableAt ℝ G (s, x))
    (v : V3) : fderiv ℝ (fun y => G (s, y)) x v = fderiv ℝ G (s, x) (0, v) := by
  have h : HasFDerivAt (fun y => G (s, y))
      ((fderiv ℝ G (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ V3)) x :=
    hG.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
  rw [h.fderiv]
  rfl

lemma contDiff_slice {n : WithTop ℕ∞} {G : ℝ × V3 → F} (hG : ContDiff ℝ n G) (s : ℝ) :
    ContDiff ℝ n (fun y => G (s, y)) :=
  hG.comp (contDiff_const.prodMk contDiff_id)

/-- The `x`-gradient `(DG(s, x)(0, e_i))_i` of a function on the cylinder. -/
def gx (G : ℝ × V3 → ℝ) (p : ℝ × V3) : V3 := fun i => fderiv ℝ G p (0, Pi.single i 1)

lemma gx_dot (G : ℝ × V3 → ℝ) (p : ℝ × V3) (v : V3) :
    gx G p ⬝ᵥ v = fderiv ℝ G p (0, v) := by
  have e := clm_expand ((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ V3)) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at e
  rw [dot3, e]
  simp only [gx]

lemma contDiff_gx {G : ℝ × V3 → ℝ} (hG : ContDiff ℝ 2 G) : ContDiff ℝ 1 (gx G) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  exact contDiff_pi.2 fun i => hd.clm_apply contDiff_const

/-- The slice gradient is the `x`-gradient. -/
lemma grad_slice {G : ℝ × V3 → ℝ} (hG : Differentiable ℝ G) (s : ℝ) :
    grad (fun y => G (s, y)) = fun y => gx G (s, y) := by
  funext y i
  exact fderiv_slice (hG (s, y)) _

/-- The `s`-derivative `∂_s G = DG(s, x)(1, 0)`. -/
def ds (G : ℝ × V3 → ℝ) (p : ℝ × V3) : ℝ := fderiv ℝ G p (1, 0)

lemma hasDerivAt_ds {G : ℝ × V3 → ℝ} (hG : Differentiable ℝ G) (s : ℝ) (x : V3) :
    HasDerivAt (fun s => G (s, x)) (ds G (s, x)) s := by
  have h := (hG (s, x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  exact h

lemma continuous_ds {G : ℝ × V3 → ℝ} (hG : ContDiff ℝ 1 G) : Continuous (ds G) :=
  (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **Chain rule along a graph** `x ↦ G(T(x), x)`. -/
lemma fderiv_graph {G : ℝ × V3 → ℝ} {T : V3 → ℝ} {x : V3} (hG : DifferentiableAt ℝ G (T x, x))
    (hT : DifferentiableAt ℝ T x) (v : V3) :
    fderiv ℝ (fun y => G (T y, y)) x v = ds G (T x, x) * fderiv ℝ T x v + gx G (T x, x) ⬝ᵥ v := by
  have hc : HasFDerivAt (fun y => (T y, y)) ((fderiv ℝ T x).prod (ContinuousLinearMap.id ℝ V3)) x :=
    hT.hasFDerivAt.prodMk (hasFDerivAt_id x)
  have h : HasFDerivAt (fun y => G (T y, y))
      ((fderiv ℝ G (T x, x)).comp ((fderiv ℝ T x).prod (ContinuousLinearMap.id ℝ V3))) x :=
    hG.hasFDerivAt.comp (f := fun y => (T y, y)) x hc
  rw [h.fderiv, gx_dot, ds]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  have e : ((fderiv ℝ T x v, v) : ℝ × V3) = fderiv ℝ T x v • ((1 : ℝ), (0 : V3)) + (0, v) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul, mul_comm]

/-! ### Joint coordinate fluxes of a family of ambient fields -/

/-- The joint `θ`-flux `sin θ ⟨G(s, n), eθ⟩`. -/
def jfθ (G : ℝ × V3 → V3) (s θ φ : ℝ) : ℝ := sin θ * (G (s, nVec θ φ) ⬝ᵥ eθ θ φ)

/-- The joint `φ`-flux `⟨G(s, n), eφ⟩`. -/
def jfφ (G : ℝ × V3 → V3) (s θ φ : ℝ) : ℝ := G (s, nVec θ φ) ⬝ᵥ eφ θ φ

/-- `∂_θ` of the joint `θ`-flux. -/
def jfθ' (G : ℝ × V3 → V3) (s θ φ : ℝ) : ℝ :=
  cos θ * (G (s, nVec θ φ) ⬝ᵥ eθ θ φ) +
    sin θ * (fderiv ℝ G (s, nVec θ φ) (0, eθ θ φ) ⬝ᵥ eθ θ φ - G (s, nVec θ φ) ⬝ᵥ nVec θ φ)

/-- `∂_φ` of the joint `φ`-flux. -/
def jfφ' (G : ℝ × V3 → V3) (s θ φ : ℝ) : ℝ :=
  sin θ * (fderiv ℝ G (s, nVec θ φ) (0, eφ θ φ) ⬝ᵥ eφ θ φ - G (s, nVec θ φ) ⬝ᵥ nVec θ φ) -
    cos θ * (G (s, nVec θ φ) ⬝ᵥ eθ θ φ)

/-- The spherical divergence `div_S G_s` of the slice at `s`. -/
def jdiv (G : ℝ × V3 → V3) (s θ φ : ℝ) : ℝ :=
  fderiv ℝ G (s, nVec θ φ) (0, eθ θ φ) ⬝ᵥ eθ θ φ + fderiv ℝ G (s, nVec θ φ) (0, eφ θ φ) ⬝ᵥ eφ θ φ

variable {G : ℝ × V3 → V3} (hG : ContDiff ℝ 1 G)
include hG

lemma hasDerivAt_jfθ (s θ φ : ℝ) : HasDerivAt (fun θ => jfθ G s θ φ) (jfθ' G s θ φ) θ := by
  have h := hasDerivAt_flux_θ (contDiff_slice hG s) θ φ
  rw [fderiv_slice ((hG.differentiable one_ne_zero) _)] at h
  exact h

lemma hasDerivAt_jfφ (s θ φ : ℝ) : HasDerivAt (fun φ => jfφ G s θ φ) (jfφ' G s θ φ) φ := by
  have h := hasDerivAt_flux_φ (contDiff_slice hG s) θ φ
  rw [fderiv_slice ((hG.differentiable one_ne_zero) _)] at h
  exact h

omit hG in
lemma jflux_sum (s θ φ : ℝ) : jfθ' G s θ φ + jfφ' G s θ φ =
    sin θ * jdiv G s θ φ - 2 * sin θ * (G (s, nVec θ φ) ⬝ᵥ nVec θ φ) := by
  unfold jfθ' jfφ' jdiv; ring

lemma contDiff_jfθ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => jfθ G q.1 q.2.1 q.2.2) := by
  have hn : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => nVec q.2.1 q.2.2) :=
    (contDiff_nVec.of_le le_top).comp contDiff_snd
  have he : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => eθ q.2.1 q.2.2) :=
    (contDiff_eθ.of_le le_top).comp contDiff_snd
  have hGq : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => G (q.1, nVec q.2.1 q.2.2)) :=
    hG.comp (contDiff_fst.prodMk hn)
  exact (contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).mul (contDiff_dot hGq he)

lemma contDiff_jfφ : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => jfφ G q.1 q.2.1 q.2.2) := by
  have hn : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => nVec q.2.1 q.2.2) :=
    (contDiff_nVec.of_le le_top).comp contDiff_snd
  have he : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => eφ q.2.1 q.2.2) :=
    (contDiff_eφ.of_le le_top).comp contDiff_snd
  have hGq : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ => G (q.1, nVec q.2.1 q.2.2)) :=
    hG.comp (contDiff_fst.prodMk hn)
  exact contDiff_dot hGq he

lemma continuous_jG : Continuous (fun q : ℝ × ℝ × ℝ => G (q.1, nVec q.2.1 q.2.2)) :=
  hG.continuous.comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))

lemma continuous_jdG {v : ℝ × ℝ → V3} (hv : Continuous v) :
    Continuous (fun q : ℝ × ℝ × ℝ => fderiv ℝ G (q.1, nVec q.2.1 q.2.2) (0, v q.2)) :=
  ((hG.continuous_fderiv one_ne_zero).comp (continuous_fst.prodMk
    (continuous_nVec.comp continuous_snd))).clm_apply
      (continuous_const.prodMk (hv.comp continuous_snd))

lemma continuous_jfθ' : C3 (jfθ' G) := by
  have h1 := continuous_jG hG
  have h2 := continuous_jdG hG continuous_eθ
  have hn : Continuous fun q : ℝ × ℝ × ℝ => nVec q.2.1 q.2.2 := continuous_nVec.comp continuous_snd
  have he : Continuous fun q : ℝ × ℝ × ℝ => eθ q.2.1 q.2.2 := continuous_eθ.comp continuous_snd
  exact ((continuous_cos.comp (continuous_fst.comp continuous_snd)).mul (h1.dotProduct he)).add
    ((continuous_sin.comp (continuous_fst.comp continuous_snd)).mul
      ((h2.dotProduct he).sub (h1.dotProduct hn)))

lemma continuous_jfφ' : C3 (jfφ' G) := by
  have h1 := continuous_jG hG
  have h2 := continuous_jdG hG continuous_eφ
  have hn : Continuous fun q : ℝ × ℝ × ℝ => nVec q.2.1 q.2.2 := continuous_nVec.comp continuous_snd
  have he : Continuous fun q : ℝ × ℝ × ℝ => eφ q.2.1 q.2.2 := continuous_eφ.comp continuous_snd
  have hθ : Continuous fun q : ℝ × ℝ × ℝ => eθ q.2.1 q.2.2 := continuous_eθ.comp continuous_snd
  exact ((continuous_sin.comp (continuous_fst.comp continuous_snd)).mul
    ((h2.dotProduct he).sub (h1.dotProduct hn))).sub
      ((continuous_cos.comp (continuous_fst.comp continuous_snd)).mul (h1.dotProduct hθ))

lemma continuous_jdiv : C3 (jdiv G) := by
  have he : Continuous fun q : ℝ × ℝ × ℝ => eθ q.2.1 q.2.2 := continuous_eθ.comp continuous_snd
  have hf : Continuous fun q : ℝ × ℝ × ℝ => eφ q.2.1 q.2.2 := continuous_eφ.comp continuous_snd
  exact ((continuous_jdG hG continuous_eθ).dotProduct he).add
    ((continuous_jdG hG continuous_eφ).dotProduct hf)

omit hG in
lemma jfθ_zero (s φ : ℝ) : jfθ G s 0 φ = 0 := by simp [jfθ]

omit hG in
lemma jfθ_pi (s φ : ℝ) : jfθ G s π φ = 0 := by simp [jfθ]

omit hG in
lemma jfφ_per (s θ : ℝ) : jfφ G s θ (2 * π) = jfφ G s θ 0 := by
  simp only [jfφ, nVec_periodic0, eφ_periodic0]

end Joint

end

end NullPenrose.Characteristic
