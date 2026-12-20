module

public import NullPenrose.Characteristic.FiniteRound

/-!
# Spherical derivatives on a cylinder with a moving upper cut

Differentiating a conservation law at fixed affine time uses only neighboring
directions whose generators have reached that time. We compute on this open
cap and use continuity for the end values in the radial integration. The
identities are intrinsic to the sphere even at the polar coordinate singularities.
-/

@[expose] public section

namespace NullPenrose.Characteristic

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.ShearedComplete
open NullPenrose.NonzeroImpactAndBalance NullPenrose.Theorem12Fit
open NullPenrose.Schwarzschild NullPenrose.Potential

/-- Tangential derivatives agree on an open subset of the round sphere. -/
lemma fderiv_cap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : V3 → F} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {T : V3 → ℝ} (hT : Continuous T) {s : ℝ}
    (he : ∀ θ φ, s < T (nVec θ φ) → f (nVec θ φ) = g (nVec θ φ))
    {θ φ : ℝ} (hs : s < T (nVec θ φ)) {v : V3} (hv : v ⬝ᵥ v = 1)
    (hvx : nVec θ φ ⬝ᵥ v = 0) :
    fderiv ℝ f (nVec θ φ) v = fderiv ℝ g (nVec θ φ) v := by
  set x := nVec θ φ
  have hv₀ := hasDerivAt_gc_zero x v
  have ht : Tendsto (T ∘ gc x v) (𝓝 0) (𝓝 (T x)) := by
    simpa only [ContinuousAt, Function.comp_apply, gc_zero] using
      (hT.continuousAt.comp hv₀.continuousAt)
  have he' : (f ∘ gc x v) =ᶠ[𝓝 0] (g ∘ gc x v) := by
    filter_upwards [ht.eventually (eventually_gt_nhds hs)] with t ht'
    obtain ⟨ω, _, hω⟩ := exists_skyDomain_nVec (gc_unit (show x ⬝ᵥ x = 1 from nVec_unit θ φ) hv hvx t)
    simp only [Function.comp_apply, ← hω] at ht' ⊢
    exact he _ _ ht'
  have hd (b : V3 → F) (hb : ContDiff ℝ 1 b) : HasDerivAt (b ∘ gc x v)
      (fderiv ℝ b x v) 0 :=
    ((hb.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv₀
      (gc_zero _ _).symm
  exact (hd f hf).unique ((hd g hg).congr_of_eventuallyEq he')

lemma tgrad_cap {f g : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {T : V3 → ℝ} (hT : Continuous T) {s : ℝ}
    (he : ∀ θ φ, s < T (nVec θ φ) → f (nVec θ φ) = g (nVec θ φ))
    {θ φ : ℝ} (hs : s < T (nVec θ φ)) :
    tgrad f (nVec θ φ) = tgrad g (nVec θ φ) := by
  rw [tgrad_eq_gradS, tgrad_eq_gradS, SkyTransport.gradS, SkyTransport.gradS,
    fderiv_cap hf hg hT he hs (eθ_dot_self θ φ) (nVec_dot_eθ θ φ),
    fderiv_cap hf hg hT he hs (eφ_dot_self θ φ) (nVec_dot_eφ θ φ)]

lemma divS_cap {f g : V3 → V3} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {T : V3 → ℝ} (hT : Continuous T) {s : ℝ}
    (he : ∀ θ φ, s < T (nVec θ φ) → f (nVec θ φ) = g (nVec θ φ))
    {θ φ : ℝ} (hs : s < T (nVec θ φ)) :
    divS f θ φ = divS g θ φ := by
  rw [divS, divS,
    fderiv_cap hf hg hT he hs (eθ_dot_self θ φ) (nVec_dot_eθ θ φ),
    fderiv_cap hf hg hT he hs (eφ_dot_self θ φ) (nVec_dot_eφ θ φ)]

lemma divS_congr_S2 {f g : V3 → V3} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (he : ∀ θ φ, f (nVec θ φ) = g (nVec θ φ)) (θ φ : ℝ) :
    divS f θ φ = divS g θ φ :=
  divS_cap hf hg (T := fun _ => 1) continuous_const (fun θ φ _ => he θ φ) zero_lt_one

lemma tgrad_dot_tan {x v : V3} (hv : v ⬝ᵥ x = 0) (f : V3 → ℝ) :
    tgrad f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [tgrad, tproj_dot_tan hv, grad_dot]

lemma tgrad_tan (f : V3 → ℝ) (x : V3) (hx : x ⬝ᵥ x = 1) : tgrad f x ⬝ᵥ x = 0 :=
  tproj_tangent hx _

lemma tgrad_add {f g : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    tgrad (fun y => f y + g y) = fun y => tgrad f y + tgrad g y := by
  funext x
  have h : grad (fun y => f y + g y) x = grad f x + grad g x := by
    ext i
    erw [grad, (((hf.differentiable one_ne_zero) x).hasFDerivAt.add
      ((hg.differentiable one_ne_zero) x).hasFDerivAt).fderiv]
    rfl
  rw [tgrad, h, tgrad, tgrad, tproj, tproj, tproj, add_dotProduct, add_smul]
  abel

lemma tgrad_mul {f g : V3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    tgrad (fun y => f y * g y) = fun y => f y • tgrad g y + g y • tgrad f y := by
  funext x
  have h : grad (fun y => f y * g y) x = f x • grad g x + g x • grad f x := by
    ext i
    erw [grad, (((hf.differentiable one_ne_zero) x).hasFDerivAt.mul
      ((hg.differentiable one_ne_zero) x).hasFDerivAt).fderiv]
    rfl
  rw [tgrad, h, tgrad, tgrad, tproj, tproj, tproj, add_dotProduct,
    smul_dotProduct, smul_dotProduct, add_smul, smul_sub, smul_sub, smul_smul, smul_smul]
  simp only [smul_eq_mul]
  abel

lemma tgrad_exp {f : V3 → ℝ} (hf : ContDiff ℝ 1 f) :
    tgrad (fun y => exp (f y)) = fun y => exp (f y) • tgrad f y := by
  funext x
  have h : grad (fun y => exp (f y)) x = exp (f x) • grad f x := by
    ext i
    erw [grad, ((hasDerivAt_exp (f x)).comp_hasFDerivAt x
      ((hf.differentiable one_ne_zero) x).hasFDerivAt).fderiv]
    rfl
  rw [tgrad, h, tgrad, tproj, tproj, smul_dotProduct, smul_sub, smul_smul, smul_eq_mul]

lemma tgrad_const (c : ℝ) : tgrad (fun _ => c) = 0 := by
  funext x
  have hd : grad (fun _ => c) x = 0 := by ext i; simp [grad]
  simp [tgrad, hd, tproj]

lemma divS_scale {f : V3 → ℝ} {b : V3 → V3} (hf : ContDiff ℝ 1 f)
    (hb : ContDiff ℝ 1 b) (ht : ∀ x, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (θ φ : ℝ) :
    divS (fun x => f x • b x) θ φ = f (nVec θ φ) * divS b θ φ +
      tgrad f (nVec θ φ) ⬝ᵥ b (nVec θ φ) := by
  rw [divS_smul_field hf hb ht, tgrad_dot_tan (ht _ (nVec_unit _ _))]

lemma divS_sq {f : V3 → ℝ} {b : V3 → V3} (hf : ContDiff ℝ 1 f)
    (hb : ContDiff ℝ 1 b) (ht : ∀ x, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0) (θ φ : ℝ) :
    divS (fun x => f x ^ 2 • b x) θ φ = f (nVec θ φ) ^ 2 * divS b θ φ +
      2 * f (nVec θ φ) * (tgrad f (nVec θ φ) ⬝ᵥ b (nVec θ φ)) := by
  simp only [pow_two]
  rw [divS_scale (hf.mul hf) hb ht, tgrad_mul hf hf]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

lemma lapS_div {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    lapS f θ φ = divS (tgrad f) θ φ := by
  let h := fun x => grad f x ⬝ᵥ x
  have hh : ContDiff ℝ 1 h := contDiff_dot (contDiff_grad hf) contDiff_id
  have hd (x : V3) := (((contDiff_grad hf).differentiable one_ne_zero) x).hasFDerivAt.sub
    (hasFDerivAt_smul_field hh (contDiff_id (E := V3)) x)
  have he : tgrad f = grad f - fun x => h x • id x := rfl
  rw [lapS, he, divS, divS, (hd _).fderiv]
  simp only [sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_id, ContinuousLinearMap.id_apply, id_eq, sub_dotProduct, add_dotProduct,
    smul_dotProduct, nVec_dot_eθ, nVec_dot_eφ, eθ_dot_self, eφ_dot_self, smul_eq_mul, h]
  ring

lemma lapS_add {f g : V3 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (θ φ : ℝ) : lapS (fun x => f x + g x) θ φ = lapS f θ φ + lapS g θ φ := by
  rw [lapS_div (hf.add hg), tgrad_add (hf.of_le (by norm_num)) (hg.of_le (by norm_num)),
    divS_add (contDiff_tgrad hf) (contDiff_tgrad hg), lapS_div hf, lapS_div hg]

lemma lapS_exp {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    lapS (fun x => exp (f x)) θ φ =
      exp (f (nVec θ φ)) * lapS f θ φ +
      exp (f (nVec θ φ)) * (tgrad f (nVec θ φ) ⬝ᵥ tgrad f (nVec θ φ)) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have he : ContDiff ℝ 2 (fun x => exp (f x)) := contDiff_exp.comp hf
  have he₁ : ContDiff ℝ 1 (fun x => exp (f x)) := he.of_le (by norm_num)
  rw [lapS_div he, tgrad_exp hf₁,
    divS_scale he₁ (contDiff_tgrad hf) (tgrad_tan f),
    lapS_div hf]
  rw [tgrad_exp hf₁, smul_dotProduct, smul_eq_mul]

lemma jdiv_slice {b : ℝ × V3 → V3} (hb : ContDiff ℝ 1 b) (s θ φ : ℝ) :
    jdiv b s θ φ = divS (fun x => b (s, x)) θ φ := by
  rw [divS, fderiv_slice ((hb.differentiable one_ne_zero) _),
    fderiv_slice ((hb.differentiable one_ne_zero) _)]
  rfl

namespace SmoothBalanceSheet

variable (S : SmoothBalanceSheet)

lemma hTransported : ContDiff ℝ 1 S.transported :=
  (((S.hR1a.of_le (by norm_num) : ContDiff ℝ 1 S.R1a).pow 2).smul S.hZamb)

lemma hW_tan (s : ℝ) (x : V3) (hx : x ⬝ᵥ x = 1) : S.W (s, x) ⬝ᵥ x = 0 := by
  obtain ⟨ω, _, rfl⟩ := exists_skyDomain_nVec hx
  exact S.hWtan _ _ _

lemma hZ_tan (x : V3) (hx : x ⬝ᵥ x = 1) : S.Zamb x ⬝ᵥ x = 0 := by
  obtain ⟨ω, _, rfl⟩ := exists_skyDomain_nVec hx
  exact S.Zamb_tan _ _

lemma tangent_level (s : ℝ) (x : V3) (hx : x ⬝ᵥ x = 1) :
    (S.W (s, x) + tgrad (fun y => S.ℓ (s, y)) x) ⬝ᵥ x = 0 := by
  rw [add_dotProduct, S.hW_tan _ _ hx, tgrad_tan _ _ hx, add_zero]

lemma tgrad_shift (s : ℝ) : tgrad (fun y => s + S.ua y) = tgrad S.ua := by
  rw [tgrad_add contDiff_const (S.hua.of_le (by norm_num)), tgrad_const]
  simp

lemma tgrad_level (hj : S.NoNullFlux) {s : ℝ} (hs : 0 ≤ s)
    (θ φ : ℝ) (ht : s < S.T (nVec θ φ)) :
    S.r s θ φ • tgrad (fun y => S.ℓ (s, y)) (nVec θ φ) = tgrad S.ua (nVec θ φ) := by
  have he : ContDiff ℝ 1 (fun y => exp (S.ℓ (s, y))) :=
    contDiff_exp.comp (contDiff_slice S.hℓ1 s)
  have h := tgrad_cap he (contDiff_const.add (S.hua.of_le (by norm_num))) S.hT.continuous
    (fun a b hab => S.r_eq_add hj a b ⟨hs, hab.le⟩) ht
  rw [tgrad_exp (contDiff_slice S.hℓ1 s), S.tgrad_shift] at h
  exact h

lemma lapL_eq (s θ φ : ℝ) :
    S.lapL s θ φ = divS (tgrad (fun y => S.ℓ (s, y))) θ φ := by
  rw [← lapS_div (contDiff_slice S.hℓ s), lapS, grad_slice (S.hℓ1.differentiable one_ne_zero),
    lapL, jdiv_slice S.hgxℓ]

lemma divA_graph (θ φ : ℝ) :
    divS S.transported θ φ =
      S.R1a (nVec θ φ) ^ 2 * divS S.Zamb θ φ + 2 * S.R1a (nVec θ φ) *
        (tgrad S.R1a (nVec θ φ) ⬝ᵥ S.Zamb (nVec θ φ)) :=
  divS_sq (S.hR1a.of_le (by norm_num)) S.hZamb S.hZ_tan θ φ

lemma transported_level (hj : S.NoNullFlux) (hm : S.Momentum) {s : ℝ} (hs : 0 ≤ s)
    (θ φ : ℝ) (ht : s < S.T (nVec θ φ)) :
    S.transported (nVec θ φ) = (s + S.ua (nVec θ φ)) ^ 2 •
      (S.W (s, nVec θ φ) + tgrad (fun x => S.ℓ (s, x)) (nVec θ φ)) := by
  have he := S.conserved hj hm θ φ ⟨hs, ht.le⟩
  rw [transported, ← he, ← S.r_eq_add hj θ φ ⟨hs, ht.le⟩, smul_add,
    show S.r s θ φ ^ 2 = S.r s θ φ * S.r s θ φ from pow_two _,
    ← smul_smul, ← smul_smul, S.tgrad_level hj hs θ φ ht]
  rw [smul_smul, ← pow_two]
  rfl

/-- Divergence at fixed affine time of the vector conserved along each generator.
The derivative of the angular domain boundary never enters this identity. -/
theorem divA_level (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) {s : ℝ}
    (hs : 0 ≤ s) (ht : s < S.T (nVec θ φ)) :
    divS S.transported θ φ =
      S.r s θ φ ^ 2 * (jdiv S.W s θ φ + S.lapL s θ φ) +
      2 / S.r s θ φ * (tgrad S.ua (nVec θ φ) ⬝ᵥ S.transported (nVec θ φ)) := by
  have hV := contDiff_slice S.hW s
  have hL := contDiff_tgrad (contDiff_slice S.hℓ s)
  have hu : ContDiff ℝ 1 (fun x => s + S.ua x) :=
    contDiff_const.add (S.hua.of_le (by norm_num))
  have he := divS_cap S.hTransported ((hu.pow 2).smul (hV.add hL)) S.hT.continuous
    (S.transported_level hj hm hs) ht
  erw [he, divS_sq hu (hV.add hL) (S.tangent_level s), divS_add hV hL, S.tgrad_shift,
    S.transported_level hj hm hs θ φ ht, ← S.r_eq_add hj θ φ ⟨hs, ht.le⟩,
    jdiv_slice S.hW, S.lapL_eq, dotProduct_smul, smul_eq_mul]
  field_simp [S.r_ne s θ φ]

lemma transported_initial (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) :
    S.transported (nVec θ φ) = S.ua (nVec θ φ) ^ 2 • S.W (0, nVec θ φ) +
      S.ua (nVec θ φ) • tgrad S.ua (nVec θ φ) := by
  have h := S.conserved hj hm θ φ ⟨le_rfl, (S.hTpos θ φ).le⟩
  change S.r 0 θ φ ^ 2 • S.W (0, nVec θ φ) + _ = S.transported _ at h
  rw [S.ri_eq_ua hj, zero_add] at h
  exact h.symm

lemma divA_initial (hj : S.NoNullFlux) (hm : S.Momentum) (θ φ : ℝ) :
    let x := nVec θ φ
    divS S.transported θ φ =
      S.ua x ^ 2 * jdiv S.W 0 θ φ + 2 * S.ua x * (tgrad S.ua x ⬝ᵥ S.W (0, x)) +
      (S.ua x * lapS S.ua θ φ + tgrad S.ua x ⬝ᵥ tgrad S.ua x) := by
  have hu : ContDiff ℝ 1 S.ua := S.hua.of_le (by norm_num)
  have hW := contDiff_slice S.hW 0
  have hG := contDiff_tgrad S.hua
  have hV := (hu.pow 2).smul hW
  have hU := hu.smul hG
  dsimp only
  erw [divS_congr_S2 S.hTransported (hV.add hU) (S.transported_initial hj hm),
    divS_add hV hU, divS_sq hu hW (S.hW_tan 0), divS_scale hu hG (tgrad_tan S.ua),
    lapS_div S.hua, jdiv_slice S.hW]

end SmoothBalanceSheet

end

end NullPenrose.Characteristic
