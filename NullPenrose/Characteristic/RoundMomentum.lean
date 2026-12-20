module

public import NullPenrose.Characteristic.ChargedSheet
public import NullPenrose.Potential.Theorem12Unconditional

/-!
# The momentum equation on a shear-free characteristic cylinder

For `q = r²γ` the optical shape operator is `ρ Id`, where `ρ = ∂ₛ log r`. Hence
`−div B + dθ = dρ`. `Momentum` uses this derivative at fixed affine parameter and
the mixed dominant-energy constraint. It makes no assumption on the solution of
the transport equation, on the fitting equations or on the measured charges.

If `j = 0`, focusing and terminal normalization force `r = s + u`. Differentiating
`ρ = (s + u)⁻¹` tangentially at fixed `s < T(x)` is legitimate on the open cap
`{y | s < T(y)}`. The two tangential components of the momentum equation then give
`(r²w)' = −du`. The conserved vector `r²w + r du` fixes the entire current, including
the continuation beyond the moving graph. All ambient fields descend to the sphere.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential.Unconditional

/-- The two definitions of the tangent gradient agree, including at the poles. -/
lemma tgrad_eq_gradS (f : V3 → ℝ) (θ φ : ℝ) :
    tgrad f (nVec θ φ) = SkyTransport.gradS f θ φ := by
  have h := (frameS θ φ).decomp (tgrad f (nVec θ φ))
  rw [tgrad_dot_eθ, tgrad_dot_eφ, show tgrad f (nVec θ φ) ⬝ᵥ nVec θ φ = 0 from
    tproj_tangent (nVec_unit θ φ) _, zero_smul, add_zero] at h
  exact h

/-- A tangential derivative uses only the restriction to the sphere. -/
lemma tgrad_congr_S2 {f g : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (he : ∀ θ φ, f (nVec θ φ) = g (nVec θ φ)) (θ φ : ℝ) :
    tgrad f (nVec θ φ) = tgrad g (nVec θ φ) := by
  have hd (v : V3) (hv : v ⬝ᵥ v = 1) (hvx : nVec θ φ ⬝ᵥ v = 0) :
      fderiv ℝ f (nVec θ φ) v = fderiv ℝ g (nVec θ φ) v := by
    have he' : f ∘ gc (nVec θ φ) v = g ∘ gc (nVec θ φ) v := by
      funext t
      obtain ⟨p, _, h⟩ := exists_skyDomain_nVec (gc_unit (nVec_unit θ φ) hv hvx t)
      simp only [Function.comp_apply, ← h, he]
    have hd' (F : V3 → ℝ) (hF : ContDiff ℝ 1 F) : HasDerivAt (F ∘ gc (nVec θ φ) v)
        (fderiv ℝ F (nVec θ φ) v) 0 :=
      ((hF.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (hasDerivAt_gc_zero _ _) (gc_zero _ _).symm
    exact (he' ▸ hd' f hf : HasDerivAt (g ∘ gc (nVec θ φ) v)
      (fderiv ℝ f (nVec θ φ) v) 0).unique (hd' g hg)
  rw [tgrad_eq_gradS, tgrad_eq_gradS, SkyTransport.gradS, SkyTransport.gradS,
    hd _ (eθ_dot_self θ φ) (nVec_dot_eθ θ φ), hd _ (eφ_dot_self θ φ) (nVec_dot_eφ θ φ)]

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

/-- Vanishing null energy is required only between the two cuts. -/
def NoNullFlux : Prop :=
  ∀ θ φ, ∀ s ∈ Ioo 0 (S.T (nVec θ φ)), S.j (s, nVec θ φ) = 0

/-- Half the expansion, at fixed affine parameter. -/
def rate (s : ℝ) (x : V3) : ℝ := ds S.ℓ (s, x)

lemma rate_C1 (s : ℝ) : ContDiff ℝ 1 (S.rate s) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ S.ℓ) := S.hℓ.fderiv_right (by norm_num)
  exact contDiff_slice (hd.clm_apply contDiff_const) s

/-- The densitized level connection. -/
def flux (s : ℝ) (x : V3) : V3 := exp (S.ℓ (s, x)) ^ 2 • S.W (s, x)

/-- The full mixed-current equation for `q = r²γ` with `|J|_q² ≤ 4je`. The vector `J`
represents the two components of the one-form after raising its index with `γ`. -/
def Momentum : Prop :=
  ∀ θ φ, ∀ s ∈ Ioo 0 (S.T (nVec θ φ)),
    let x := nVec θ φ
    ∃ J : V3, J ⬝ᵥ x = 0 ∧ J ⬝ᵥ J ≤ 4 * S.j (s, x) * S.e (s, x) * S.r s θ φ ^ 2 ∧
      HasDerivAt (fun t => S.flux t x) (S.r s θ φ ^ 2 • (tgrad (S.rate s) x + J)) s

/-- Integrating the focusing equation backwards from the moving cut. -/
lemma rdot_eq_one (hj : S.NoNullFlux) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec θ φ))) : S.rdot s (nVec θ φ) = 1 := by
  have hd : ∀ t ∈ Ioo 0 (S.T (nVec θ φ)), HasDerivAt (fun t => S.rdot t (nVec θ φ)) 0 t := by
    intro t ht
    simpa only [rdot, hj θ φ t ht, neg_zero, zero_mul] using S.focus θ φ t ht
  have h₁ := const_on_Icc (S.continuous_rdot _) hd hs
  have h₂ := const_on_Icc (S.continuous_rdot _) hd ⟨(S.hTpos θ φ).le, le_rfl⟩
  exact h₁.trans (h₂.symm.trans (S.slope θ φ))

lemma r_eq_add (hj : S.NoNullFlux) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec θ φ))) : S.r s θ φ = s + S.ua (nVec θ φ) := by
  have hc : Continuous fun t => S.r t θ φ - t := (S.C3_r.slice θ φ).sub continuous_id
  have hd : ∀ t ∈ Ioo 0 (S.T (nVec θ φ)), HasDerivAt (fun t => S.r t θ φ - t) 0 t := by
    intro t ht
    have h := (S.hasDerivAt_r t (nVec θ φ)).sub (hasDerivAt_id' t)
    rw [S.rdot_eq_one hj θ φ ⟨ht.1.le, ht.2.le⟩, sub_self] at h
    exact h
  have he := (const_on_Icc hc hd hs).trans
    (const_on_Icc hc hd ⟨(S.hTpos θ φ).le, le_rfl⟩).symm
  simp only [S.r_T] at he
  unfold ua
  linarith

lemma ri_eq_ua (hj : S.NoNullFlux) (θ φ : ℝ) : S.r 0 θ φ = S.ua (nVec θ φ) := by
  simpa only [zero_add] using S.r_eq_add hj θ φ ⟨le_rfl, (S.hTpos θ φ).le⟩

lemma rate_eq_inv (hj : S.NoNullFlux) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    S.rate s (nVec θ φ) = (s + S.ua (nVec θ φ))⁻¹ := by
  rw [← S.r_eq_add hj θ φ hs, ← one_div, eq_div_iff (S.r_ne _ _ _), mul_comm]
  exact S.rdot_eq_one hj θ φ hs

/-- Differentiate the inverse radius along a great circle that stays strictly
inside the domain of the fixed affine level. No graph derivative is taken. -/
lemma d_rate (hj : S.NoNullFlux) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Ioo 0 (S.T (nVec θ φ))) {v : V3} (hv : v ⬝ᵥ v = 1)
    (hvx : nVec θ φ ⬝ᵥ v = 0) :
    fderiv ℝ (S.rate s) (nVec θ φ) v =
      -fderiv ℝ S.ua (nVec θ φ) v / (s + S.ua (nVec θ φ)) ^ 2 := by
  set x := nVec θ φ
  have hv₀ := hasDerivAt_gc_zero x v
  have hu : HasDerivAt (S.ua ∘ gc x v) (fderiv ℝ S.ua x v) 0 :=
    ((S.hua.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv₀
      (gc_zero _ _).symm
  have hd : HasDerivAt (S.rate s ∘ gc x v) (fderiv ℝ (S.rate s) x v) 0 :=
    (((S.rate_C1 s).differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv₀
      (gc_zero _ _).symm
  have hcont : Tendsto (S.T ∘ gc x v) (𝓝 0) (𝓝 (S.T x)) := by
    have := (S.hT.continuous.continuousAt.comp hv₀.continuousAt)
    simpa only [ContinuousAt, Function.comp_apply, gc_zero] using this
  have he : (S.rate s ∘ gc x v) =ᶠ[𝓝 0] (fun t => (s + S.ua (gc x v t))⁻¹) := by
    filter_upwards [hcont.eventually (eventually_gt_nhds hs.2)] with t ht
    obtain ⟨ω, _, hω⟩ := exists_skyDomain_nVec (gc_unit (nVec_unit θ φ) hv hvx t)
    change s < S.T (gc x v t) at ht
    change S.rate s (gc x v t) = _
    rw [← hω] at ht ⊢
    exact S.rate_eq_inv hj _ _ ⟨hs.1.le, ht.le⟩
  have hne : s + (S.ua ∘ gc x v) 0 ≠ 0 := by
    simp only [Function.comp_apply, gc_zero]
    exact (add_pos hs.1 (S.ua_pos θ φ)).ne'
  have h := hd.unique (((hu.const_add s).inv hne).congr_of_eventuallyEq he)
  simpa only [Function.comp_apply, gc_zero] using h

lemma grad_rate (hj : S.NoNullFlux) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Ioo 0 (S.T (nVec θ φ))) :
    S.r s θ φ ^ 2 • tgrad (S.rate s) (nVec θ φ) = -tgrad S.ua (nVec θ φ) := by
  have hr := S.r_eq_add hj θ φ ⟨hs.1.le, hs.2.le⟩
  have hn := (add_pos hs.1 (S.ua_pos θ φ)).ne'
  rw [hr, tgrad_eq_gradS, tgrad_eq_gradS, SkyTransport.gradS, SkyTransport.gradS,
    S.d_rate hj θ φ hs (eθ_dot_self θ φ) (nVec_dot_eθ θ φ),
    S.d_rate hj θ φ hs (eφ_dot_self θ φ) (nVec_dot_eφ θ φ),
    smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (pow_ne_zero 2 hn),
    mul_div_cancel₀ _ (pow_ne_zero 2 hn), neg_smul, neg_smul, neg_add]

/-- At zero null energy the dominant-energy bound forces the entire mixed current
to vanish. In particular the transport law is an equality of tangent vectors. -/
theorem momentum_iff (hj : S.NoNullFlux) :
    S.Momentum ↔ ∀ θ φ, ∀ s ∈ Ioo 0 (S.T (nVec θ φ)),
      HasDerivAt (fun t => S.flux t (nVec θ φ)) (-tgrad S.ua (nVec θ φ)) s := by
  constructor
  · intro h θ φ s hs
    obtain ⟨J, _, hJ, hd⟩ := h θ φ s hs
    simp only [hj θ φ s hs, mul_zero, zero_mul] at hJ
    rw [eq_zero_of_dot_self_le hJ, add_zero, S.grad_rate hj θ φ hs] at hd
    exact hd
  · intro h θ φ s hs
    refine ⟨0, zero_dotProduct _, ?_, ?_⟩
    · simp [hj θ φ s hs]
    · rw [add_zero, S.grad_rate hj θ φ hs]
      exact h θ φ s hs

/-- The transport constant `R₁² Z` is the value of `r² w + r du` on every level. -/
lemma conserved (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    S.flux s (nVec θ φ) + (s + S.ua (nVec θ φ)) • tgrad S.ua (nVec θ φ) =
      S.R1a (nVec θ φ) ^ 2 • S.Zamb (nVec θ φ) := by
  set x := nVec θ φ
  let f : ℝ → V3 := fun t => S.flux t x + (t + S.ua x) • tgrad S.ua x
  have hc : Continuous f := by
    have h1 := S.hℓ.continuous
    have h2 := S.hW.continuous
    unfold f flux
    fun_prop
  have hd : ∀ t ∈ Ioo 0 (S.T x), HasDerivAt f 0 t := by
    intro t ht
    have h0 := (S.momentum_iff hj).mp hm θ φ t ht
    have h1 := h0.add (((hasDerivAt_id' t).add_const (S.ua x)).smul_const (tgrad S.ua x))
    rw [one_smul, show tgrad S.ua x = tgrad S.ua (nVec θ φ) from rfl, neg_add_cancel] at h1
    exact h1
  have he : f s = f (S.T x) := by
    ext i
    have hc' : Continuous fun t => f t i := (continuous_apply _).comp hc
    have hd' : ∀ t ∈ Ioo 0 (S.T x), HasDerivAt (fun t => f t i) 0 t :=
      fun t ht => hasDerivAt_pi.mp (hd t ht) i
    exact (const_on_Icc hc' hd' hs).trans (const_on_Icc hc' hd' ⟨(S.hTpos θ φ).le, le_rfl⟩).symm
  refine he.trans ?_
  simp only [f, Zamb, smul_add, smul_smul, S.T_add_ua]
  have hc' : S.R1a x ^ 2 * (1 / S.R1a x) = S.R1a x := by field_simp [S.R1a_ne x]
  rw [hc']
  rfl

end SmoothBalanceSheet

lemma movingSheet_noNull : movingSheet.NoNullFlux := fun _ _ _ _ => rfl

theorem movingSheet_momentum : movingSheet.Momentum := by
  rw [movingSheet.momentum_iff movingSheet_noNull]
  intro θ φ s _
  rw [tgrad_congr_S2 (movingSheet.hua.of_le (by norm_num)) (contDiff_wu.of_le (by norm_num))
    movingSheet_ua]
  exact wW_momentum _ _ _

theorem chargedMoving_momentum : chargedMovingSheet.Momentum :=
  (chargedMovingSheet.momentum_iff (fun _ _ _ _ => rfl)).mpr
    ((movingSheet.momentum_iff movingSheet_noNull).mp movingSheet_momentum)

theorem rnSheet_momentum : rnSheet.Momentum := by
  rw [rnSheet.momentum_iff (fun _ _ _ _ => rfl), rn_ua]
  intro θ φ s _
  have hg : grad (fun _ : V3 => (1 : ℝ)) (nVec θ φ) = 0 := by ext i; simp [grad]
  simp only [SmoothBalanceSheet.flux, rnSheet, smul_zero, tgrad, hg, tproj, zero_dotProduct,
    zero_smul, sub_zero, neg_zero]
  exact hasDerivAt_const _ _

end

end NullPenrose.Characteristic
