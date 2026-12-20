module

public import NullPenrose.Characteristic.SkyFields

/-!
# `lem:balance` on smooth shear-free null sheets, with every flux identity derived

`NonzeroImpactAndBalance.BalanceDatum` takes the coordinate forms of the Stokes and Gauss–Bonnet
identities across a moving break (`hdivw`, `hgb`, `hgbg`, `hdGamma`, `hlap`, `hdivZ`, `hgZ`,
`hgu`, `hwg`, `hgraph`) as record fields. Here they are theorems.

A **`SmoothBalanceSheet`** is a null sheet with conformally round affine levels
`q(s) = r(s, x)² γ` (zero shear), given by ambient data on `ℝ × ℝ³`:

* the logarithm `ℓ = log r` of the area radius, jointly `C²` (so `r = exp ℓ > 0` everywhere);
* a `C²` break `T > 0` on the sphere (the last cut `S₁ = {s = T(x)}`), with the normalization
  `θ = 2/R̃` there, i.e. `r'(T) = 1`;
* a jointly `C¹` tangent connection one-form `w` of the levels, matter energy `e`, null energy
  `j ≥ 0` with the focusing equation `r'' = -j r` (`eq:focus`, `σ = 0`) on `0 < s < T`, and an
  initial transverse expansion `p₀`.

All other fields of `BalanceDatum` are computed:

* `K_q = (1 - Δ_S log r)/r²` (Gauss curvature of `r²γ`), with `eq:gb` from the flux form of
  `Δ_S` (`hgb`), and likewise `K_{q₁} = (1 - Δ_S log R₁)/R₁²` on the graph (`hgbg`);
* `div_q w = div_S w / r²` (conformal invariance in dimension two), `|w|_q² = |w|²/r²` (`hdivw`);
* `p` by integrating `eq:cross` from `p₀` (`hcross`, by the fundamental theorem of calculus);
* the graph: `R₁ = r(T)`, `u = R₁ - T`, `q(k_T, w)`, `(qB)(k_T, k_T) = |dT|²/R₁³` (since
  `B = Id/R₁` at the break), `Z = w(T) + du/R₁` (`w_g = Z - d log R₁`), and `eq:dGamma`
  from the chain rule `d log R₁ = (d log r)(T) + dT/R₁` (`hdGamma`);
* `p_g` from the section change `eq:graph`.

Hence **`lem:balance`** `2𝓔 = 2𝓔_* + ν⟨u³ + 3∫_0^T((s + u)² - r²)⟩` (`balance`), and, since
focusing makes `r` concave on `[0, T]` with `r'(T) = 1`, so `r ≤ s + u` and `r_i ≤ u`, the
**unconditional inequality** `2𝓔 ≥ 2𝓔_* + ν a∘³` with `a∘ = ⟨r_i²⟩^{1/2}` (`balance_ge`), with
the exact defect and the equality criterion (`balance_eq_iff`).

**Witness** (`exists_moving_break_sheet`): `T = 1 + x₃/4` (a genuinely moving break),
`u = 1 + x₃/8`, the nonzero tangent current `w = (u - s)∇u/(s + u)²`, `ν = 1`.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.NonzeroImpactAndBalance

/-! ## Two-dimensional frame vectors -/

/-- The frame vector `(a, b)` in the round tangent plane. -/
def mkE2 (a b : ℝ) : E2 := a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1

@[simp] lemma mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := by simp [mkE2]

@[simp] lemma mkE2_one (a b : ℝ) : mkE2 a b 1 = b := by simp [mkE2]

lemma inner_E2' (v w : E2) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma inner_mkE2 (a b c d : ℝ) : inner ℝ (mkE2 a b) (mkE2 c d) = a * c + b * d := by
  rw [inner_E2']; simp

lemma norm_sq_mkE2 (a b : ℝ) : ‖mkE2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mkE2]; ring

lemma mkE2_sub (a b c d : ℝ) : mkE2 a b - mkE2 c d = mkE2 (a - c) (b - d) := by
  ext i; fin_cases i <;> simp [mkE2]

lemma smul_mkE2 (k a b : ℝ) : k • mkE2 a b = mkE2 (k * a) (k * b) := by
  ext i; fin_cases i <;> simp [mkE2]

lemma continuous_mkE2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => mkE2 (f x) (g x) :=
  (hf.smul continuous_const).add (hg.smul continuous_const)

/-! ## The sheet -/

/-- **A smooth shear-free null sheet between two cuts, for `lem:balance`.** The affine levels are
conformally round, `q(s) = r(s, x)²γ` with `r = exp ℓ`; `T` is the last cut, `w` the connection
one-form of the levels, `e ≥` the matter energy `T(ℓ, n)`, `j ≥ 0` the null energy, `p₀` the
transverse expansion of the first cut. The hypotheses are smoothness, tangency of `w`, the
focusing equation `eq:focus` `r'' = -j r` on `0 < s < T`, and the normalization `r'(T) = 1`. -/
structure SmoothBalanceSheet where
  ν : ℝ
  T : V3 → ℝ
  hT : ContDiff ℝ 2 T
  hTpos : ∀ θ φ, 0 < T (nVec θ φ)
  /-- the logarithm of the area radius `r = exp ℓ` -/
  ℓ : ℝ × V3 → ℝ
  hℓ : ContDiff ℝ 2 ℓ
  /-- the connection one-form `w` of the levels -/
  W : ℝ × V3 → V3
  hW : ContDiff ℝ 1 W
  hWtan : ∀ s θ φ, W (s, nVec θ φ) ⬝ᵥ nVec θ φ = 0
  /-- the matter energy `e = T(ℓ, n)` -/
  e : ℝ × V3 → ℝ
  he : Continuous e
  /-- the null energy `2j = T(ℓ, ℓ) ≥ 0` -/
  j : ℝ × V3 → ℝ
  hj : ∀ s θ φ, 0 ≤ j (s, nVec θ φ)
  /-- the transverse expansion of the first cut -/
  p0 : V3 → ℝ
  hp0 : Continuous p0
  /-- `eq:focus` with zero shear: `r'' = -j r` on `0 < s < T` -/
  focus : ∀ θ φ, ∀ s ∈ Ioo 0 (T (nVec θ φ)),
    HasDerivAt (fun s => exp (ℓ (s, nVec θ φ)) * ds ℓ (s, nVec θ φ))
      (-(j (s, nVec θ φ)) * exp (ℓ (s, nVec θ φ))) s
  /-- `θ = 2/R̃` on the last cut: `r'(T) = 1` -/
  slope : ∀ θ φ, exp (ℓ (T (nVec θ φ), nVec θ φ)) * ds ℓ (T (nVec θ φ), nVec θ φ) = 1

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

/-! ### The levels -/

/-- The area radius `r = exp ℓ`. -/
def r (s θ φ : ℝ) : ℝ := exp (S.ℓ (s, nVec θ φ))

lemma r_pos (s θ φ : ℝ) : 0 < S.r s θ φ := exp_pos _

lemma r_ne (s θ φ : ℝ) : S.r s θ φ ≠ 0 := (S.r_pos s θ φ).ne'

lemma hℓ1 : ContDiff ℝ 1 S.ℓ := S.hℓ.of_le (by norm_num)

lemma hT1 : ContDiff ℝ 1 S.T := S.hT.of_le (by norm_num)

lemma C3_r : C3 S.r :=
  continuous_exp.comp (S.hℓ.continuous.comp (continuous_fst.prodMk
    (continuous_nVec.comp continuous_snd)))

/-- `Δ_S log r` on the level `s`. -/
def lapL (s θ φ : ℝ) : ℝ :=
  jdiv (gx S.ℓ) s θ φ - 2 * (gx S.ℓ (s, nVec θ φ) ⬝ᵥ nVec θ φ)

/-- The Gauss curvature `K_q = (1 - Δ_S log r)/r²` of `q = r²γ`. -/
def Kq (s θ φ : ℝ) : ℝ := (1 - S.lapL s θ φ) / S.r s θ φ ^ 2

/-- `div_q w = div_S w/r²`. -/
def divw (s θ φ : ℝ) : ℝ := jdiv S.W s θ φ / S.r s θ φ ^ 2

/-- `|w|_q² = |w|²/r²`. -/
def wq2 (s θ φ : ℝ) : ℝ := (S.W (s, nVec θ φ) ⬝ᵥ S.W (s, nVec θ φ)) / S.r s θ φ ^ 2

/-- The matter energy on the cylinder. -/
def ee (s θ φ : ℝ) : ℝ := S.e (s, nVec θ φ)

/-- The right side of `eq:cross`, `r²(-K_q + div_q w + |w|_q² + e - 3ν)`. -/
def crossI (s θ φ : ℝ) : ℝ :=
  S.r s θ φ ^ 2 * (-S.Kq s θ φ + S.divw s θ φ + S.wq2 s θ φ + S.ee s θ φ - 3 * S.ν)

/-- `r²p`, by integrating `eq:cross` from the first cut. -/
def rp2 (s θ φ : ℝ) : ℝ := S.r 0 θ φ ^ 2 * S.p0 (nVec θ φ) + ∫ t in (0:ℝ)..s, S.crossI t θ φ

/-- The transverse expansion `p` of the levels. -/
def p (s θ φ : ℝ) : ℝ := S.rp2 s θ φ / S.r s θ φ ^ 2

lemma hgxℓ : ContDiff ℝ 1 (gx S.ℓ) := contDiff_gx S.hℓ

lemma C3_lapL : C3 S.lapL :=
  (continuous_jdiv S.hgxℓ).sub (continuous_const.mul
    ((continuous_jG S.hgxℓ).dotProduct (continuous_nVec.comp continuous_snd)))

lemma C3_Kq : C3 S.Kq :=
  (continuous_const.sub S.C3_lapL).div (S.C3_r.pow 2) fun _ => pow_ne_zero 2 (S.r_ne _ _ _)

lemma C3_divw : C3 S.divw :=
  (continuous_jdiv S.hW).div (S.C3_r.pow 2) fun _ => pow_ne_zero 2 (S.r_ne _ _ _)

lemma C3_wq2 : C3 S.wq2 :=
  ((continuous_jG S.hW).dotProduct (continuous_jG S.hW)).div (S.C3_r.pow 2)
    fun _ => pow_ne_zero 2 (S.r_ne _ _ _)

lemma C3_ee : C3 S.ee :=
  S.he.comp (continuous_fst.prodMk (continuous_nVec.comp continuous_snd))

lemma C3_crossI : C3 S.crossI :=
  (S.C3_r.pow 2).mul (((((S.C3_Kq.neg).add S.C3_divw).add S.C3_wq2).add S.C3_ee).sub
    continuous_const)

lemma C3_rp2 : C3 S.rp2 := by
  have hr0 : Continuous fun q : ℝ × ℝ × ℝ => S.r 0 q.2.1 q.2.2 :=
    Continuous.comp (g := fun q : ℝ × ℝ × ℝ => S.r q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × ℝ × ℝ => ((0 : ℝ), q.2)) S.C3_r (continuous_const.prodMk continuous_snd)
  have h0 : Continuous fun q : ℝ × ℝ × ℝ => S.r 0 q.2.1 q.2.2 ^ 2 * S.p0 (nVec q.2.1 q.2.2) :=
    (hr0.pow 2).mul (S.hp0.comp (continuous_nVec.comp continuous_snd))
  have hmap : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ => (p.2, p.1.2) :=
    continuous_snd.prodMk (continuous_snd.comp continuous_fst)
  have hf : Continuous fun p : (ℝ × ℝ × ℝ) × ℝ => S.crossI p.2 p.1.2.1 p.1.2.2 :=
    Continuous.comp (g := fun q : ℝ × ℝ × ℝ => S.crossI q.1 q.2.1 q.2.2)
      (f := fun p : (ℝ × ℝ × ℝ) × ℝ => (p.2, p.1.2)) S.C3_crossI hmap
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => ∫ t in (0:ℝ)..q.1, S.crossI t q.2.1 q.2.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (q : ℝ × ℝ × ℝ) t => S.crossI t q.2.1 q.2.2) hf continuous_fst
  exact h0.add h1

lemma C3_p : C3 S.p := S.C3_rp2.div (S.C3_r.pow 2) fun _ => pow_ne_zero 2 (S.r_ne _ _ _)

/-- `eq:cross`, derived by the fundamental theorem of calculus. -/
lemma hcross (θ φ s : ℝ) : HasDerivAt (fun s => S.r s θ φ ^ 2 * S.p s θ φ)
    (S.r s θ φ ^ 2 * (-S.Kq s θ φ + S.divw s θ φ + S.wq2 s θ φ + S.ee s θ φ - 3 * S.ν)) s := by
  have he : (fun s => S.r s θ φ ^ 2 * S.p s θ φ) = fun s => S.rp2 s θ φ := by
    funext s; unfold p; field_simp [S.r_ne s θ φ]
  rw [he]
  have hc : Continuous fun t => S.crossI t θ φ :=
    Continuous.comp (g := fun q : ℝ × ℝ × ℝ => S.crossI q.1 q.2.1 q.2.2)
      (f := fun t : ℝ => (t, θ, φ)) S.C3_crossI (continuous_id.prodMk continuous_const)
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (h.const_add _)

/-- **`eq:gb` on the levels**: `sin θ r²K_q = sin θ - ∂_θ P_η - ∂_φ W_η`, with the relative
connection form `η` the flux of `∇ log r`. -/
lemma hgb (s θ φ : ℝ) : sin θ * (S.r s θ φ ^ 2 * S.Kq s θ φ) =
    sin θ - (jfθ' (gx S.ℓ) s θ φ + jfφ' (gx S.ℓ) s θ φ) := by
  rw [jflux_sum]
  have : S.r s θ φ ^ 2 * S.Kq s θ φ = 1 - S.lapL s θ φ := by
    unfold Kq; field_simp [S.r_ne s θ φ]
  rw [this, lapL]; ring

/-- **The divergence of `w` in flux form**: `sin θ r² div_q w = ∂_θ P_w + ∂_φ W_w`. -/
lemma hdivw (s θ φ : ℝ) : sin θ * (S.r s θ φ ^ 2 * S.divw s θ φ) =
    jfθ' S.W s θ φ + jfφ' S.W s θ φ := by
  rw [jflux_sum, S.hWtan]
  have : S.r s θ φ ^ 2 * S.divw s θ φ = jdiv S.W s θ φ := by
    unfold divw; field_simp [S.r_ne s θ φ]
  rw [this]; ring

/-! ### The last cut -/

/-- `log R₁ = ℓ(T(x), x)` as an ambient function. -/
def L1 (x : V3) : ℝ := S.ℓ (S.T x, x)

/-- The terminal radius `R₁ = r(T)`. -/
def R1a (x : V3) : ℝ := exp (S.L1 x)

/-- `u = R₁ - T`. -/
def ua (x : V3) : ℝ := S.R1a x - S.T x

lemma hL1 : ContDiff ℝ 2 S.L1 := S.hℓ.comp (S.hT.prodMk contDiff_id)

lemma hR1a : ContDiff ℝ 2 S.R1a := contDiff_exp.comp S.hL1

lemma hua : ContDiff ℝ 2 S.ua := S.hR1a.sub S.hT

lemma R1a_pos (x : V3) : 0 < S.R1a x := exp_pos _

lemma R1a_ne (x : V3) : S.R1a x ≠ 0 := (S.R1a_pos x).ne'

lemma T_add_ua (x : V3) : S.T x + S.ua x = S.R1a x := by unfold ua; ring

lemma r_T (θ φ : ℝ) : S.r (S.T (nVec θ φ)) θ φ = S.R1a (nVec θ φ) := rfl

/-- `Df = Dθ f eθ + Dφ f eφ` components. -/
def dT (θ φ : ℝ) (v : V3) : ℝ := fderiv ℝ S.T (nVec θ φ) v

lemma fderiv_ua (x v : V3) :
    fderiv ℝ S.ua x v = fderiv ℝ S.R1a x v - fderiv ℝ S.T x v := by
  have h1 := ((S.hR1a.differentiable (by norm_num)) x).hasFDerivAt
  have h2 := ((S.hT.differentiable (by norm_num)) x).hasFDerivAt
  have h : HasFDerivAt (fun x => S.R1a x - S.T x) (fderiv ℝ S.R1a x - fderiv ℝ S.T x) x :=
    h1.sub h2
  rw [show S.ua = fun x => S.R1a x - S.T x from rfl, h.fderiv]
  rfl

/-- `DR₁ = R₁ D log R₁`. -/
lemma fderiv_R1a (x v : V3) : fderiv ℝ S.R1a x v = S.R1a x * fderiv ℝ S.L1 x v := by
  have h : HasFDerivAt (fun x => exp (S.L1 x)) (exp (S.L1 x) • fderiv ℝ S.L1 x) x :=
    (hasDerivAt_exp (S.L1 x)).comp_hasFDerivAt x
      ((S.hL1.differentiable (by norm_num)) x).hasFDerivAt
  rw [show S.R1a = fun x => exp (S.L1 x) from rfl, h.fderiv]
  simp

/-- **The chain rule along the last cut**: `D log R₁ = (D_x log r)(T) + ∂_s log r(T) DT`, and
`∂_s log r(T) = 1/R₁` by the normalization. -/
lemma fderiv_L1 (θ φ : ℝ) (v : V3) : fderiv ℝ S.L1 (nVec θ φ) v =
    fderiv ℝ S.T (nVec θ φ) v / S.R1a (nVec θ φ) + gx S.ℓ (S.T (nVec θ φ), nVec θ φ) ⬝ᵥ v := by
  have h := fderiv_graph (G := S.ℓ) (T := S.T) (x := nVec θ φ)
    ((S.hℓ.differentiable (by norm_num)) _) ((S.hT.differentiable (by norm_num)) _) v
  rw [show S.L1 = fun y => S.ℓ (S.T y, y) from rfl, h]
  have hs := S.slope θ φ
  have hds : ds S.ℓ (S.T (nVec θ φ), nVec θ φ) = 1 / S.R1a (nVec θ φ) := by
    rw [R1a, L1, eq_div_iff (exp_pos _).ne']; linarith
  rw [hds]; ring

/-! ### Fields on the last cut -/

/-- `q₁(k_T, w)` on the last cut. -/
def wk (θ φ : ℝ) : ℝ :=
  (fderiv ℝ S.T (nVec θ φ) (eθ θ φ) * (S.W (S.T (nVec θ φ), nVec θ φ) ⬝ᵥ eθ θ φ) +
    fderiv ℝ S.T (nVec θ φ) (eφ θ φ) * (S.W (S.T (nVec θ φ), nVec θ φ) ⬝ᵥ eφ θ φ)) /
    S.R1a (nVec θ φ) ^ 2

/-- `d R₁` in the round frame. -/
def dR1 (θ φ : ℝ) : E2 :=
  mkE2 (fderiv ℝ S.R1a (nVec θ φ) (eθ θ φ)) (fderiv ℝ S.R1a (nVec θ φ) (eφ θ φ))

/-- `du` in the round frame. -/
def du (θ φ : ℝ) : E2 :=
  mkE2 (fderiv ℝ S.ua (nVec θ φ) (eθ θ φ)) (fderiv ℝ S.ua (nVec θ φ) (eφ θ φ))

/-- `|k_T|²_γ = |dT|²`. -/
def k2 (θ φ : ℝ) : ℝ := ‖S.dR1 θ φ - S.du θ φ‖ ^ 2

lemma k2_eq (θ φ : ℝ) : S.k2 θ φ =
    fderiv ℝ S.T (nVec θ φ) (eθ θ φ) ^ 2 + fderiv ℝ S.T (nVec θ φ) (eφ θ φ) ^ 2 := by
  rw [k2, dR1, du, mkE2_sub, norm_sq_mkE2, S.fderiv_ua, S.fderiv_ua]
  ring

/-- `(qB)(k_T, k_T) = |dT|²/R₁³`, since `B = Id/R₁` at the break. -/
def bkk (θ φ : ℝ) : ℝ := S.k2 θ φ / S.R1a (nVec θ φ) ^ 3

/-- The Gauss curvature `K_{q₁} = (1 - Δ_S log R₁)/R₁²` of the last cut. -/
def Kg (θ φ : ℝ) : ℝ := (1 - lapS S.L1 θ φ) / S.R1a (nVec θ φ) ^ 2

/-- The graph flux `Z = w(T) + ∇u/R₁` (ambient). -/
def Zamb (x : V3) : V3 := S.W (S.T x, x) + (1 / S.R1a x) • tgrad S.ua x

lemma hZamb : ContDiff ℝ 1 S.Zamb := by
  have h1 : ContDiff ℝ 1 fun x => S.W (S.T x, x) := S.hW.comp (S.hT1.prodMk contDiff_id)
  have h2 : ContDiff ℝ 1 fun x => 1 / S.R1a x :=
    contDiff_const.div (S.hR1a.of_le (by norm_num)) S.R1a_ne
  exact h1.add (h2.smul (contDiff_tgrad S.hua))

lemma Zamb_tan (θ φ : ℝ) : S.Zamb (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := by
  rw [Zamb, add_dotProduct, smul_dotProduct, S.hWtan, tgrad,
    tproj_tangent (nVec_unit θ φ)]
  simp

lemma Zamb_eθ (θ φ : ℝ) : S.Zamb (nVec θ φ) ⬝ᵥ eθ θ φ =
    S.W (S.T (nVec θ φ), nVec θ φ) ⬝ᵥ eθ θ φ +
      fderiv ℝ S.ua (nVec θ φ) (eθ θ φ) / S.R1a (nVec θ φ) := by
  rw [Zamb, add_dotProduct, smul_dotProduct, tgrad_dot_eθ, smul_eq_mul]; ring

lemma Zamb_eφ (θ φ : ℝ) : S.Zamb (nVec θ φ) ⬝ᵥ eφ θ φ =
    S.W (S.T (nVec θ φ), nVec θ φ) ⬝ᵥ eφ θ φ +
      fderiv ℝ S.ua (nVec θ φ) (eφ θ φ) / S.R1a (nVec θ φ) := by
  rw [Zamb, add_dotProduct, smul_dotProduct, tgrad_dot_eφ, smul_eq_mul]; ring

/-- `Z` in the round frame. -/
def Zf (θ φ : ℝ) : E2 := mkE2 (S.Zamb (nVec θ φ) ⬝ᵥ eθ θ φ) (S.Zamb (nVec θ φ) ⬝ᵥ eφ θ φ)

/-- `R₁² Δ_{q₁} T = Δ_S T`. -/
def lapT (θ φ : ℝ) : ℝ := lapS S.T θ φ

/-- The transverse expansion of the last cut, from the section change `eq:graph`. -/
def pg (θ φ : ℝ) : ℝ :=
  S.p (S.T (nVec θ φ)) θ φ + (S.lapT θ φ + 2 * S.R1a (nVec θ φ) ^ 2 * S.wk θ φ -
    S.k2 θ φ / S.R1a (nVec θ φ)) / S.R1a (nVec θ φ) ^ 2

/-! ### Continuity on the last cut -/

lemma C2_comp {f : V3 → ℝ} (hf : Continuous f) : C2 fun θ φ => f (nVec θ φ) :=
  hf.comp continuous_nVec

lemma C2_fd {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) {v : ℝ × ℝ → V3} (hv : Continuous v) :
    C2 fun θ φ => fderiv ℝ f (nVec θ φ) (v (θ, φ)) :=
  continuous_fderiv_nVec hf hv

lemma C2_R1 : C2 fun θ φ => S.R1a (nVec θ φ) := C2_comp S.hR1a.continuous

lemma C2_Wt {v : ℝ × ℝ → V3} (hv : Continuous v) :
    C2 fun θ φ => S.W (S.T (nVec θ φ), nVec θ φ) ⬝ᵥ v (θ, φ) := by
  have h : Continuous fun p : ℝ × ℝ => S.W (S.T (nVec p.1 p.2), nVec p.1 p.2) :=
    Continuous.comp (g := S.W) (f := fun p : ℝ × ℝ => (S.T (nVec p.1 p.2), nVec p.1 p.2))
      S.hW.continuous ((S.hT.continuous.comp continuous_nVec).prodMk continuous_nVec)
  exact h.dotProduct hv

lemma C2_wk : C2 S.wk := by
  have hT1 := S.hT1
  exact ((((C2_fd hT1 continuous_eθ).mul (S.C2_Wt continuous_eθ)).add
    ((C2_fd hT1 continuous_eφ).mul (S.C2_Wt continuous_eφ)))).div (S.C2_R1.pow 2)
      fun _ => pow_ne_zero 2 (S.R1a_ne _)

lemma C2_k2 : C2 S.k2 := by
  have e : S.k2 = fun θ φ =>
      fderiv ℝ S.T (nVec θ φ) (eθ θ φ) ^ 2 + fderiv ℝ S.T (nVec θ φ) (eφ θ φ) ^ 2 := by
    funext θ φ; exact S.k2_eq θ φ
  unfold C2; rw [e]
  exact ((C2_fd S.hT1 continuous_eθ).pow 2).add ((C2_fd S.hT1 continuous_eφ).pow 2)

lemma C2_bkk : C2 S.bkk :=
  S.C2_k2.div (S.C2_R1.pow 3) fun _ => pow_ne_zero 3 (S.R1a_ne _)

lemma C2_Kg : C2 S.Kg :=
  (continuous_const.sub (continuous_lapS S.hL1)).div (S.C2_R1.pow 2)
    fun _ => pow_ne_zero 2 (S.R1a_ne _)

lemma C2_lapT : C2 S.lapT := continuous_lapS S.hT

lemma C2_pT : C2 fun θ φ => S.p (S.T (nVec θ φ)) θ φ :=
  Continuous.comp (g := fun q : ℝ × ℝ × ℝ => S.p q.1 q.2.1 q.2.2)
    (f := fun p : ℝ × ℝ => (S.T (nVec p.1 p.2), p)) S.C3_p
    ((S.hT.continuous.comp continuous_nVec).prodMk continuous_id)

lemma C2_pg : C2 S.pg := by
  have h1 : Continuous fun p : ℝ × ℝ => S.lapT p.1 p.2 := S.C2_lapT
  have h2 : Continuous fun p : ℝ × ℝ => S.R1a (nVec p.1 p.2) := S.C2_R1
  have h3 : Continuous fun p : ℝ × ℝ => S.wk p.1 p.2 := S.C2_wk
  have h4 : Continuous fun p : ℝ × ℝ => S.k2 p.1 p.2 := S.C2_k2
  have h5 : Continuous fun p : ℝ × ℝ => S.p (S.T (nVec p.1 p.2)) p.1 p.2 := S.C2_pT
  have hR : ∀ p : ℝ × ℝ, S.R1a (nVec p.1 p.2) ≠ 0 := fun p => S.R1a_ne _
  have h6 : Continuous fun p : ℝ × ℝ => S.k2 p.1 p.2 / S.R1a (nVec p.1 p.2) := h4.div h2 hR
  have h7 : Continuous fun p : ℝ × ℝ => (S.lapT p.1 p.2 + 2 * S.R1a (nVec p.1 p.2) ^ 2 *
      S.wk p.1 p.2 - S.k2 p.1 p.2 / S.R1a (nVec p.1 p.2)) / S.R1a (nVec p.1 p.2) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero 2 (hR p)
  exact h5.add h7

lemma C2_divZ : C2 (divS S.Zamb) := continuous_divS S.hZamb

lemma C2_Zf : Continuous fun q : ℝ × ℝ => S.Zf q.1 q.2 :=
  continuous_mkE2 ((continuous_comp_nVec S.hZamb).dotProduct continuous_eθ)
    ((continuous_comp_nVec S.hZamb).dotProduct continuous_eφ)

lemma C2_du : Continuous fun q : ℝ × ℝ => S.du q.1 q.2 :=
  continuous_mkE2 (C2_fd (S.hua.of_le (by norm_num)) continuous_eθ)
    (C2_fd (S.hua.of_le (by norm_num)) continuous_eφ)

lemma C2_dR1 : Continuous fun q : ℝ × ℝ => S.dR1 q.1 q.2 :=
  continuous_mkE2 (C2_fd (S.hR1a.of_le (by norm_num)) continuous_eθ)
    (C2_fd (S.hR1a.of_le (by norm_num)) continuous_eφ)

/-! ### The identities on the last cut -/

lemma map_smul_eφ (f : V3 → ℝ) (θ φ : ℝ) :
    fderiv ℝ f (nVec θ φ) (sin θ • eφ θ φ) = sin θ * fderiv ℝ f (nVec θ φ) (eφ θ φ) := by
  rw [map_smul, smul_eq_mul]

/-- `dT ∧ *_q w = q(k_T, w) dA_q`. -/
lemma hwk (θ φ : ℝ) :
    fderiv ℝ S.T (nVec θ φ) (eθ θ φ) * jfθ S.W (S.T (nVec θ φ)) θ φ +
      fderiv ℝ S.T (nVec θ φ) (sin θ • eφ θ φ) * jfφ S.W (S.T (nVec θ φ)) θ φ =
    sin θ * ((S.T (nVec θ φ) + S.ua (nVec θ φ)) ^ 2 * S.wk θ φ) := by
  rw [S.T_add_ua, map_smul_eφ, wk, jfθ, jfφ]
  field_simp [S.R1a_ne (nVec θ φ)]

/-- **`eq:gb` on the last cut.** -/
lemma hgbg (θ φ : ℝ) : sin θ * ((S.T (nVec θ φ) + S.ua (nVec θ φ)) ^ 2 * S.Kg θ φ) =
    sin θ - (bFθ' (grad S.L1) θ φ + bFφ' (grad S.L1) θ φ) := by
  rw [S.T_add_ua, lap_flux, Kg]
  field_simp [S.R1a_ne (nVec θ φ)]

/-- **`eq:dGamma` wedged with `k_T`**, from the chain rule and `B = Id/R₁` at the break. -/
lemma hdGamma (θ φ : ℝ) :
    fderiv ℝ S.T (nVec θ φ) (eθ θ φ) * (gFθ S.L1 θ φ - jfθ (gx S.ℓ) (S.T (nVec θ φ)) θ φ) +
      fderiv ℝ S.T (nVec θ φ) (sin θ • eφ θ φ) *
        (gFφ S.L1 θ φ - jfφ (gx S.ℓ) (S.T (nVec θ φ)) θ φ) =
    sin θ * ((S.T (nVec θ φ) + S.ua (nVec θ φ)) ^ 2 *
      (2 * S.k2 θ φ / (S.T (nVec θ φ) + S.ua (nVec θ φ)) ^ 3 - S.bkk θ φ)) := by
  rw [S.T_add_ua, map_smul_eφ, gFθ, gFφ, jfθ, jfφ, grad_dot, grad_dot, S.fderiv_L1,
    S.fderiv_L1, bkk, S.k2_eq]
  field_simp [S.R1a_ne (nVec θ φ)]
  ring

/-- The graph Laplacian is a divergence. -/
lemma hlap (θ φ : ℝ) : sin θ * S.lapT θ φ = bFθ' (grad S.T) θ φ + bFφ' (grad S.T) θ φ :=
  (lap_flux θ φ).symm

/-- **`eq:graph`.** -/
lemma hgraph (θ φ : ℝ) : (S.T (nVec θ φ) + S.ua (nVec θ φ)) ^ 2 * S.pg θ φ =
    (S.T (nVec θ φ) + S.ua (nVec θ φ)) ^ 2 * S.p (S.T (nVec θ φ)) θ φ + S.lapT θ φ +
      2 * (S.T (nVec θ φ) + S.ua (nVec θ φ)) ^ 2 * S.wk θ φ -
      S.k2 θ φ / (S.T (nVec θ φ) + S.ua (nVec θ φ)) := by
  rw [S.T_add_ua, pg]
  field_simp [S.R1a_ne (nVec θ φ)]
  ring

lemma hdivZ (θ φ : ℝ) : sin θ * divS S.Zamb θ φ = bFθ' S.Zamb θ φ + bFφ' S.Zamb θ φ := by
  rw [bF_sum, S.Zamb_tan]; ring

lemma hgZ (θ φ : ℝ) :
    (fderiv ℝ S.T (nVec θ φ) (eθ θ φ) + fderiv ℝ S.ua (nVec θ φ) (eθ θ φ)) *
        (sin θ * (S.Zamb (nVec θ φ) ⬝ᵥ eθ θ φ)) +
      (fderiv ℝ S.T (nVec θ φ) (sin θ • eφ θ φ) + fderiv ℝ S.ua (nVec θ φ) (sin θ • eφ θ φ)) *
        (S.Zamb (nVec θ φ) ⬝ᵥ eφ θ φ) =
    sin θ * inner ℝ (S.dR1 θ φ) (S.Zf θ φ) := by
  rw [dR1, Zf, inner_mkE2, map_smul_eφ, map_smul_eφ, S.fderiv_ua, S.fderiv_ua]
  ring

lemma hgu (θ φ : ℝ) :
    fderiv ℝ S.ua (nVec θ φ) (eθ θ φ) * gFθ S.L1 θ φ +
      fderiv ℝ S.ua (nVec θ φ) (sin θ • eφ θ φ) * gFφ S.L1 θ φ =
    sin θ * (inner ℝ (S.du θ φ) (S.dR1 θ φ) / (S.T (nVec θ φ) + S.ua (nVec θ φ))) := by
  rw [S.T_add_ua, du, dR1, inner_mkE2, map_smul_eφ, gFθ, gFφ, grad_dot, grad_dot,
    S.fderiv_R1a, S.fderiv_R1a]
  field_simp [S.R1a_ne (nVec θ φ)]

lemma hwg (θ φ : ℝ) : (S.T (nVec θ φ) + S.ua (nVec θ φ)) ^ 2 * (S.wk θ φ - S.bkk θ φ) =
    inner ℝ (S.Zf θ φ - (1 / (S.T (nVec θ φ) + S.ua (nVec θ φ))) • S.dR1 θ φ)
      (S.dR1 θ φ - S.du θ φ) := by
  rw [S.T_add_ua, Zf, dR1, du, smul_mkE2, mkE2_sub, mkE2_sub, inner_mkE2, S.Zamb_eθ,
    S.Zamb_eφ, wk, bkk, S.k2_eq, S.fderiv_ua, S.fderiv_ua]
  field_simp [S.R1a_ne (nVec θ φ)]
  ring

/-! ### The balance datum -/

/-- **Every field of `BalanceDatum`, computed from the sheet.** -/
def toDatum : BalanceDatum where
  ν := S.ν
  T θ φ := S.T (nVec θ φ)
  Tθ θ φ := fderiv ℝ S.T (nVec θ φ) (eθ θ φ)
  Tφ θ φ := fderiv ℝ S.T (nVec θ φ) (sin θ • eφ θ φ)
  u θ φ := S.ua (nVec θ φ)
  uθ θ φ := fderiv ℝ S.ua (nVec θ φ) (eθ θ φ)
  uφ θ φ := fderiv ℝ S.ua (nVec θ φ) (sin θ • eφ θ φ)
  hT θ φ := hasDerivAt_comp_nVec_θ S.hT1 θ φ
  hT' θ φ := hasDerivAt_comp_nVec_φ S.hT1 θ φ
  hu θ φ := hasDerivAt_comp_nVec_θ (S.hua.of_le (by norm_num)) θ φ
  hu' θ φ := hasDerivAt_comp_nVec_φ (S.hua.of_le (by norm_num)) θ φ
  hTc := C2_comp S.hT.continuous
  hTθc := C2_fd S.hT1 continuous_eθ
  hTφc := C2_fd S.hT1 ((continuous_sin.comp continuous_fst).smul continuous_eφ)
  huc := C2_comp S.hua.continuous
  huθc := C2_fd (S.hua.of_le (by norm_num)) continuous_eθ
  huφc := C2_fd (S.hua.of_le (by norm_num))
    ((continuous_sin.comp continuous_fst).smul continuous_eφ)
  hTper θ := by simp only [nVec_periodic0]
  huper θ := by simp only [nVec_periodic0]
  hTpos := S.hTpos
  hR1 θ φ := by rw [S.T_add_ua]; exact S.R1a_pos _
  r := S.r
  p := S.p
  Kq := S.Kq
  divw := S.divw
  wq2 := S.wq2
  e := S.ee
  hrc := S.C3_r
  hpc := S.C3_p
  hKqc := S.C3_Kq
  hdivwc := S.C3_divw
  hwq2c := S.C3_wq2
  hec := S.C3_ee
  hcross θ φ s _ := S.hcross θ φ s
  hrT θ φ := by rw [S.T_add_ua]; rfl
  Pw := jfθ S.W
  Ww := jfφ S.W
  Pwθ := jfθ' S.W
  Wwφ := jfφ' S.W
  hPw := contDiff_jfθ S.hW
  hWw := contDiff_jfφ S.hW
  hPwθ s θ φ := hasDerivAt_jfθ S.hW s θ φ
  hWwφ s θ φ := hasDerivAt_jfφ S.hW s θ φ
  hPwθc := continuous_jfθ' S.hW
  hWwφc := continuous_jfφ' S.hW
  hPw0 := jfθ_zero
  hPwπ := jfθ_pi
  hWwper := jfφ_per
  hdivw := S.hdivw
  wk := S.wk
  hwkc := S.C2_wk
  hwk := S.hwk
  Pη := jfθ (gx S.ℓ)
  Wη := jfφ (gx S.ℓ)
  Pηθ := jfθ' (gx S.ℓ)
  Wηφ := jfφ' (gx S.ℓ)
  hPη := contDiff_jfθ S.hgxℓ
  hWη := contDiff_jfφ S.hgxℓ
  hPηθ s θ φ := hasDerivAt_jfθ S.hgxℓ s θ φ
  hWηφ s θ φ := hasDerivAt_jfφ S.hgxℓ s θ φ
  hPηθc := continuous_jfθ' S.hgxℓ
  hWηφc := continuous_jfφ' S.hgxℓ
  hPη0 := jfθ_zero
  hPηπ := jfθ_pi
  hWηper := jfφ_per
  hgb := S.hgb
  Kg := S.Kg
  pg := S.pg
  divZ := divS S.Zamb
  k2 := S.k2
  bkk := S.bkk
  hKgc := S.C2_Kg
  hpgc := S.C2_pg
  hdivZc := S.C2_divZ
  hk2c := S.C2_k2
  hbkkc := S.C2_bkk
  Pg := gFθ S.L1
  Wg := gFφ S.L1
  Pgθ := bFθ' (grad S.L1)
  Wgφ := bFφ' (grad S.L1)
  hg := skyFlux_field (contDiff_grad S.hL1)
  hgbg := S.hgbg
  hdGamma := S.hdGamma
  lapT := S.lapT
  PL := gFθ S.T
  WL := gFφ S.T
  PLθ := bFθ' (grad S.T)
  WLφ := bFφ' (grad S.T)
  hL := skyFlux_field (contDiff_grad S.hT)
  hlapc := S.C2_lapT
  hlap := S.hlap
  hgraph := S.hgraph
  Z := S.Zf
  du := S.du
  dR1 := S.dR1
  hZc := S.C2_Zf
  hduc := S.C2_du
  hdR1c := S.C2_dR1
  PZ θ φ := sin θ * (S.Zamb (nVec θ φ) ⬝ᵥ eθ θ φ)
  WZ θ φ := S.Zamb (nVec θ φ) ⬝ᵥ eφ θ φ
  PZθ := bFθ' S.Zamb
  WZφ := bFφ' S.Zamb
  hZ := skyFlux_field S.hZamb
  hdivZ := S.hdivZ
  hgZ := S.hgZ
  hgu := S.hgu
  hk2 _ _ := rfl
  hwg := S.hwg

/-- **`lem:balance` for a smooth sheet**: `2𝓔 = 2𝓔_* + ν⟨u³ + 3∫_0^T((s + u)² - r²)⟩`, with every
flux identity derived from the sheet. -/
theorem balance : S.toDatum.En2 = S.toDatum.Estar2 + S.ν * S.toDatum.cosmo :=
  S.toDatum.balance

/-! ### Focusing and the cone comparison -/

/-- `r' = r ∂_s ℓ`. -/
def rdot (s : ℝ) (x : V3) : ℝ := exp (S.ℓ (s, x)) * ds S.ℓ (s, x)

lemma hasDerivAt_r (s : ℝ) (x : V3) :
    HasDerivAt (fun s => exp (S.ℓ (s, x))) (S.rdot s x) s :=
  (hasDerivAt_ds (S.hℓ.differentiable (by norm_num)) s x).exp

lemma continuous_rdot (x : V3) : Continuous fun s => S.rdot s x :=
  (continuous_exp.comp (S.hℓ.continuous.comp (continuous_id.prodMk continuous_const))).mul
    ((continuous_ds S.hℓ1).comp (continuous_id.prodMk continuous_const))

/-- **Focusing makes `r` lie below its tangent at the break**: `r ≤ s + u` on `[0, T]`. -/
theorem r_le (θ φ : ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    S.r s θ φ ≤ s + S.ua (nVec θ φ) := by
  set x := nVec θ φ
  set Tx := S.T x
  have hT0 : 0 < Tx := S.hTpos θ φ
  -- `r'` is antitone on `[0, T]`
  have hanti : AntitoneOn (fun s => S.rdot s x) (Icc 0 Tx) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 Tx)
      (S.continuous_rdot x).continuousOn (f' := fun s => -(S.j (s, x)) * exp (S.ℓ (s, x)))
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (S.focus θ φ t ht).hasDerivWithinAt
    · have := S.hj t θ φ
      have := exp_pos (S.ℓ (t, x))
      nlinarith
  -- hence `r' ≥ r'(T) = 1` there
  have hge : ∀ t ∈ Icc 0 Tx, 1 ≤ S.rdot t x := fun t ht => by
    have h := hanti ht ⟨hT0.le, le_rfl⟩ ht.2
    have hs1 : S.rdot Tx x = 1 := S.slope θ φ
    simp only at h; linarith
  -- so `r - s` is monotone on `[0, T]`
  have hmono : MonotoneOn (fun s => exp (S.ℓ (s, x)) - s) (Icc 0 Tx) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 Tx)
      (((continuous_exp.comp (S.hℓ.continuous.comp (continuous_id.prodMk continuous_const))).sub
        continuous_id).continuousOn) (f' := fun s => S.rdot s x - 1) (fun t _ => ?_)
      (fun t ht => ?_)
    · exact ((S.hasDerivAt_r t x).sub (hasDerivAt_id t)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have := hge t ⟨ht.1.le, ht.2.le⟩
      linarith
  have h := hmono hs ⟨hT0.le, le_rfl⟩ hs.2
  simp only at h
  have hR : exp (S.ℓ (Tx, x)) = S.R1a x := rfl
  rw [hR] at h
  show exp (S.ℓ (s, x)) ≤ s + S.ua x
  unfold ua; linarith

/-- `r_i ≤ u`, hence `u > 0`. -/
lemma ri_le_u (θ φ : ℝ) : S.r 0 θ φ ≤ S.ua (nVec θ φ) := by
  have := S.r_le θ φ ⟨le_rfl, (S.hTpos θ φ).le⟩
  linarith

lemma ua_pos (θ φ : ℝ) : 0 < S.ua (nVec θ φ) := lt_of_lt_of_le (S.r_pos 0 θ φ) (S.ri_le_u θ φ)

/-- The initial area radius `a∘ = ⟨r_i²⟩^{1/2}`. -/
def aC : ℝ := Real.sqrt (∫ ω, S.r 0 ω.1 ω.2 ^ 2 ∂skyProb)

lemma aC_nonneg : 0 ≤ S.aC := Real.sqrt_nonneg _

lemma aC_sq : S.aC ^ 2 = ∫ ω, S.r 0 ω.1 ω.2 ^ 2 ∂skyProb :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma C2_ri : C2 fun θ φ => S.r 0 θ φ := S.C3_r.comp (continuous_const.prodMk continuous_id)

lemma aC_sq_le : S.aC ^ 2 ≤ ∫ ω, S.ua (nVec ω.1 ω.2) ^ 2 ∂skyProb := by
  rw [S.aC_sq]
  refine integral_mono (integrable_skyProb (S.C2_ri.pow 2).continuousOn)
    (integrable_skyProb ((C2_comp S.hua.continuous).pow 2).continuousOn) fun ω => ?_
  exact pow_le_pow_left₀ (S.r_pos 0 ω.1 ω.2).le (S.ri_le_u ω.1 ω.2) 2

/-- **`lem:balance`, unconditional for smooth sheets**: for `ν ≥ 0`,
`2𝓔 ≥ 2𝓔_* + ν a∘³` with `a∘ = ⟨r_i²⟩^{1/2}`. The cone comparison `r ≤ s + u` and
`a∘² ≤ ⟨u²⟩` are derived from focusing. -/
theorem balance_ge (hν : 0 ≤ S.ν) : S.toDatum.Estar2 + S.ν * S.aC ^ 3 ≤ S.toDatum.En2 := by
  refine S.toDatum.balance_ge hν (fun θ φ => (S.ua_pos θ φ).le) (fun θ φ s hs => ?_)
    S.aC_nonneg S.aC_sq_le
  have h := S.r_le θ φ hs
  exact pow_le_pow_left₀ (S.r_pos s θ φ).le h 2

/-- The two nonnegative parts of the defect: the power-mean gap `⟨u³⟩ - a∘³` and the cone
volume `⟨3∫_0^T((s + u)² - r²)⟩`. -/
def volDef : ℝ := ∫ ω : ℝ × ℝ, (3 * ∫ s in (0:ℝ)..S.T (nVec ω.1 ω.2),
  ((s + S.ua (nVec ω.1 ω.2)) ^ 2 - S.r s ω.1 ω.2 ^ 2)) ∂skyProb

lemma int_u3 : Integrable (fun ω : ℝ × ℝ => S.ua (nVec ω.1 ω.2) ^ 3) skyProb :=
  integrable_skyProb ((C2_comp S.hua.continuous).pow 3).continuousOn

lemma int_vol : Integrable (fun ω : ℝ × ℝ => 3 * ∫ s in (0:ℝ)..S.T (nVec ω.1 ω.2),
    ((s + S.ua (nVec ω.1 ω.2)) ^ 2 - S.r s ω.1 ω.2 ^ 2)) skyProb :=
  integrable_skyProb (continuous_const.mul S.toDatum.C2_Cc).continuousOn

lemma cosmo_split : S.toDatum.cosmo =
    (∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb) + S.volDef := by
  rw [volDef, ← integral_add S.int_u3 S.int_vol]; rfl

lemma volDef_nonneg : 0 ≤ S.volDef := by
  refine integral_nonneg fun ω => mul_nonneg (by norm_num) ?_
  exact intervalIntegral.integral_nonneg (S.hTpos ω.1 ω.2).le fun s hs =>
    sub_nonneg.2 (pow_le_pow_left₀ (S.r_pos s ω.1 ω.2).le (S.r_le ω.1 ω.2 hs) 2)

lemma cube_gap : S.aC ^ 3 ≤ ∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb :=
  FiniteInequality.cube_mean_ge (P := skyProb) (u := fun ω : ℝ × ℝ => S.ua (nVec ω.1 ω.2))
    S.aC_nonneg (fun ω => (S.ua_pos ω.1 ω.2).le)
    (integrable_skyProb ((C2_comp S.hua.continuous).pow 2).continuousOn) S.int_u3 S.aC_sq_le

/-- **The exact defect of `lem:balance`**:
`2𝓔 - 2𝓔_* - ν a∘³ = ν(⟨u³⟩ - a∘³) + ν⟨3∫_0^T((s + u)² - r²)⟩`, both parts nonnegative. -/
theorem balance_defect : S.toDatum.En2 - S.toDatum.Estar2 - S.ν * S.aC ^ 3 =
    S.ν * ((∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb) - S.aC ^ 3) + S.ν * S.volDef := by
  rw [S.balance, S.cosmo_split]; ring

/-- **Equality in `lem:balance`** (`ν > 0`): `2𝓔 = 2𝓔_* + ν a∘³` iff the power mean is tight,
`⟨u³⟩ = a∘³`, and the cone volume vanishes, `⟨∫_0^T((s + u)² - r²)⟩ = 0`. -/
theorem balance_eq_iff (hν : 0 < S.ν) :
    S.toDatum.En2 = S.toDatum.Estar2 + S.ν * S.aC ^ 3 ↔
      (∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb) = S.aC ^ 3 ∧ S.volDef = 0 := by
  have hd := S.balance_defect
  have h1 := S.cube_gap
  have h2 := S.volDef_nonneg
  constructor
  · intro h
    have h0 : S.ν * ((∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb) - S.aC ^ 3) + S.ν * S.volDef = 0 := by
      linarith
    have ha : 0 ≤ S.ν * ((∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb) - S.aC ^ 3) :=
      mul_nonneg hν.le (by linarith)
    have hb : 0 ≤ S.ν * S.volDef := mul_nonneg hν.le h2
    have ha0 : S.ν * ((∫ ω, S.ua (nVec ω.1 ω.2) ^ 3 ∂skyProb) - S.aC ^ 3) = 0 := by linarith
    have hb0 : S.ν * S.volDef = 0 := by linarith
    refine ⟨?_, (mul_eq_zero.1 hb0).resolve_left hν.ne'⟩
    have := (mul_eq_zero.1 ha0).resolve_left hν.ne'
    linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at hd
    linarith

end SmoothBalanceSheet

/-! ## A witness with a genuinely moving break -/

section Witness

/-- A smooth positive function equal to the identity on `[1/2, ∞)`. -/
def Fid (t : ℝ) : ℝ := t * smoothTransition (4 * t - 1) + (1 - smoothTransition (4 * t - 1)) / 4

lemma contDiff_Fid : ContDiff ℝ 2 Fid := by
  have h : ContDiff ℝ 2 fun t : ℝ => smoothTransition (4 * t - 1) :=
    (smoothTransition.contDiff (n := 2)).comp (by fun_prop)
  unfold Fid
  exact (contDiff_id.mul h).add ((contDiff_const.sub h).div_const 4)

lemma Fid_eq {t : ℝ} (ht : 1 / 2 ≤ t) : Fid t = t := by
  rw [Fid, smoothTransition.one_of_one_le (by linarith)]; ring

lemma Fid_pos (t : ℝ) : 0 < Fid t := by
  have h0 := smoothTransition.nonneg (4 * t - 1)
  have h1 := smoothTransition.le_one (4 * t - 1)
  rcases le_or_gt t (1 / 4) with ht | ht
  · rw [Fid, smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · unfold Fid; nlinarith

/-- `Fid` is the identity near every `t > 1/2`. -/
lemma Fid_eventually {t : ℝ} (ht : 1 / 2 < t) : Fid =ᶠ[𝓝 t] id := by
  filter_upwards [eventually_gt_nhds ht] with y hy using Fid_eq hy.le

/-- The break `T = 1 + x₃/4`. -/
def wT (x : V3) : ℝ := 1 + x 2 / 4

/-- The terminal delay `u = 1 + x₃/8`. -/
def wu (x : V3) : ℝ := 1 + x 2 / 8

/-- `ℓ = log r` with `r = s + u` for `s ≥ -1/4`, smoothly positive below. -/
def wℓ (p : ℝ × V3) : ℝ := Real.log (Fid (p.1 + wu p.2))

/-- The vertical vector `e₃`. -/
def e3 : V3 := ![0, 0, 1]

/-- The connection one-form `w = (u - s)∇u/(s + u)²`. -/
def wW (p : ℝ × V3) : V3 :=
  exp (-2 * wℓ p) • ((wu p.2 - p.1) • tgrad wu p.2)

lemma nVec_two (θ φ : ℝ) : nVec θ φ 2 = cos θ := by simp [nVec]

lemma wu_ge (θ φ : ℝ) : 7 / 8 ≤ wu (nVec θ φ) := by
  rw [wu, nVec_two]; have := neg_one_le_cos θ; linarith

lemma wT_ge (θ φ : ℝ) : 3 / 4 ≤ wT (nVec θ φ) := by
  rw [wT, nVec_two]; have := neg_one_le_cos θ; linarith

lemma contDiff_wu : ContDiff ℝ 2 wu := by
  unfold wu
  exact contDiff_const.add ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)).div_const 8)

lemma contDiff_wT : ContDiff ℝ 2 wT := by
  unfold wT
  exact contDiff_const.add ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (2 : Fin 3)).div_const 4)

lemma contDiff_wℓ : ContDiff ℝ 2 wℓ := by
  have h : ContDiff ℝ 2 fun p : ℝ × V3 => Fid (p.1 + wu p.2) :=
    contDiff_Fid.comp (contDiff_fst.add (contDiff_wu.comp contDiff_snd))
  exact h.log fun p => (Fid_pos _).ne'

lemma contDiff_wW : ContDiff ℝ 1 wW := by
  have h : ContDiff ℝ 1 fun p : ℝ × V3 => exp (-2 * wℓ p) :=
    contDiff_exp.comp (contDiff_const.mul (contDiff_wℓ.of_le (by norm_num)))
  exact h.smul ((((contDiff_wu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
    contDiff_snd).sub contDiff_fst).smul ((contDiff_tgrad contDiff_wu).comp contDiff_snd))

lemma wW_tan (s θ φ : ℝ) : wW (s, nVec θ φ) ⬝ᵥ nVec θ φ = 0 := by
  simp only [wW, smul_dotProduct, tgrad, tproj_tangent (nVec_unit θ φ), smul_zero]

lemma wW_ne : wW (0, nVec (π / 2) 0) ≠ 0 := by
  have hu : 0 < wu (nVec (π / 2) 0) := by linarith [wu_ge (π / 2) 0]
  have h1 := hasDerivAt_comp_nVec_θ (contDiff_wu.of_le (by norm_num)) (π / 2) 0
  have h2 : HasDerivAt (fun t => wu (nVec t 0)) (-sin (π / 2) / 8) (π / 2) := by
    simpa only [wu, nVec_two] using ((hasDerivAt_cos (π / 2)).div_const 8).const_add 1
  have hd := h1.unique h2
  intro he
  have h := congrArg (fun v => v ⬝ᵥ eθ (π / 2) 0) he
  simp only [wW, smul_dotProduct, tgrad_dot_eθ, smul_eq_mul, hd, sin_pi_div_two,
    zero_dotProduct, sub_zero] at h
  exact (mul_ne_zero (exp_pos _).ne' (mul_ne_zero hu.ne' (by norm_num))) h

/-- The example solves both tangential components of the zero-shear, zero-null-flux
momentum constraint, including away from the equator and at the polar generators. -/
lemma wW_momentum (s θ φ : ℝ) : HasDerivAt
    (fun t => exp (wℓ (t, nVec θ φ)) ^ 2 • wW (t, nVec θ φ)) (-tgrad wu (nVec θ φ)) s := by
  have hf : (fun t => exp (wℓ (t, nVec θ φ)) ^ 2 • wW (t, nVec θ φ)) =
      fun t => (wu (nVec θ φ) - t) • tgrad wu (nVec θ φ) := by
    funext t
    rw [wW, smul_smul, sq, ← Real.exp_add, ← Real.exp_add,
      show wℓ (t, nVec θ φ) + wℓ (t, nVec θ φ) + -2 * wℓ (t, nVec θ φ) = 0 by ring,
      Real.exp_zero, one_smul]
  rw [hf]
  simpa using (((hasDerivAt_id' s).const_sub (wu (nVec θ φ))).smul_const (tgrad wu (nVec θ φ)))

/-- On the sphere, `r = exp ℓ` has `r' = 1` for `s > -1/4`. -/
lemma w_rdot {s θ φ : ℝ} (hs : -1 / 4 < s) :
    exp (wℓ (s, nVec θ φ)) * ds wℓ (s, nVec θ φ) = 1 := by
  set x := nVec θ φ
  have hpos : 1 / 2 < s + wu x := by have := wu_ge θ φ; linarith
  have hd := hasDerivAt_ds (contDiff_wℓ.differentiable (by norm_num)) s x
  have hlog : HasDerivAt (fun s => Real.log (s + wu x)) (1 / (s + wu x)) s := by
    have := ((hasDerivAt_id s).add_const (wu x)).log (show s + wu x ≠ 0 by linarith)
    simpa using this
  have hev : (fun s => wℓ (s, x)) =ᶠ[𝓝 s] fun s => Real.log (s + wu x) := by
    have hc : Tendsto (fun t : ℝ => t + wu x) (𝓝 s) (𝓝 (s + wu x)) :=
      (continuous_id.add continuous_const).tendsto s
    filter_upwards [hc.eventually (eventually_gt_nhds hpos)] with t ht
    simp only [wℓ, Fid_eq ht.le]
  have huniq := hd.unique (hlog.congr_of_eventuallyEq hev)
  rw [huniq]
  simp only [wℓ, Fid_eq hpos.le]
  rw [exp_log (by linarith)]
  field_simp

/-- **The moving-break sheet**: `T = 1 + x₃/4`, `r = s + 1 + x₃/8` on `s ≥ 0`, `w = (u - s)∇u/(s + u)²`,
`e = j = p₀ = 0`, `ν = 1`. -/
def movingSheet : SmoothBalanceSheet where
  ν := 1
  T := wT
  hT := contDiff_wT
  hTpos θ φ := by have := wT_ge θ φ; linarith
  ℓ := wℓ
  hℓ := contDiff_wℓ
  W := wW
  hW := contDiff_wW
  hWtan := wW_tan
  e _ := 0
  he := continuous_const
  j _ := 0
  hj _ _ _ := le_rfl
  p0 _ := 0
  hp0 := continuous_const
  focus θ φ s hs := by
    have hconst : (fun s => exp (wℓ (s, nVec θ φ)) * ds wℓ (s, nVec θ φ)) =ᶠ[𝓝 s]
        fun _ => (1 : ℝ) := by
      filter_upwards [eventually_gt_nhds (show (-1 / 4 : ℝ) < s by linarith [hs.1])] with t ht
      exact w_rdot ht
    simpa using (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hconst
  slope θ φ := w_rdot (by have := wT_ge θ φ; linarith)

lemma movingSheet_ua (θ φ : ℝ) : movingSheet.ua (nVec θ φ) = wu (nVec θ φ) := by
  have hpos : 1 / 2 ≤ wT (nVec θ φ) + wu (nVec θ φ) := by
    have := wT_ge θ φ; have := wu_ge θ φ; linarith
  simp only [SmoothBalanceSheet.ua, SmoothBalanceSheet.R1a, SmoothBalanceSheet.L1, movingSheet,
    wℓ]
  rw [Fid_eq hpos, exp_log (by linarith)]
  ring

/-- **Non-vacuity of the unconditional `lem:balance`**: a smooth sheet with a genuinely moving
break (`T(0, 0) = 5/4 ≠ 3/4 = T(π, 0)`), a non-constant terminal delay
(`u(0, 0) = 9/8 ≠ 7/8 = u(π, 0)`), a nonzero tangent connection one-form, and `ν = 1 > 0`,
satisfying `2𝓔 ≥ 2𝓔_* + ν a∘³` with every flux identity derived. -/
theorem exists_moving_break_sheet : ∃ S : SmoothBalanceSheet,
    S.ν = 1 ∧ S.T (nVec 0 0) = 5 / 4 ∧ S.T (nVec π 0) = 3 / 4 ∧
    S.ua (nVec 0 0) = 9 / 8 ∧ S.ua (nVec π 0) = 7 / 8 ∧ S.W (0, nVec (π / 2) 0) ≠ 0 ∧
    S.toDatum.Estar2 + S.ν * S.aC ^ 3 ≤ S.toDatum.En2 := by
  refine ⟨movingSheet, rfl, ?_, ?_, ?_, ?_, ?_, movingSheet.balance_ge zero_le_one⟩
  · simp [movingSheet, wT, nVec_two]; norm_num
  · simp [movingSheet, wT, nVec_two]; norm_num
  · rw [movingSheet_ua]; simp [wu, nVec_two]; norm_num
  · rw [movingSheet_ua]; simp [wu, nVec_two]; norm_num
  · exact wW_ne

end Witness

end

end NullPenrose.Characteristic
