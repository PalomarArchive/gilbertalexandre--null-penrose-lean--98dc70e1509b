module

public import NullPenrose.ShearedComplete.AngularHomotopy

/-!
# Smooth sources at every fixed point

The scalar shift is constant on the sky. Its factor `1/L` is stationary in every
impact-orthogonal direction. Consequently both shift terms drop out of the four
derivative estimates in the spherical Bochner identity.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional

open NullPenrose.Theorem12Fit (dot_ofLp)
open NullPenrose.Fit.FitData NullPenrose.SphereGreenOperator

namespace Point

variable {M : ℝ} {X : FitData} {R I : Kernel M} (P : Point X R I)

def cap := capY (capLo X P.a) (capHi X P.a)

def invDelay (y : ℝ) := 1 / LY P.a (P.cap y)

lemma cap_ok (v : V3) : P.cap (v ⬝ᵥ v) ∈ YD P.a := by
  obtain ⟨hm, hY, hd⟩ := cap_params X P.positive
  exact capY_mem_YD P.positive hm hY hd v

lemma den_pos (v : V3) : 0 < LY P.a (P.cap (v ⬝ᵥ v)) := by
  obtain ⟨hm, hY, hd⟩ := cap_params X P.positive
  have hn : 0 ≤ P.cap (v ⬝ᵥ v) := (capY_mem hm hY (dot_self_nonneg' _)).1
  have hs : Subcrit P.a (Real.sqrt (P.cap (v ⬝ᵥ v))) :=
    ⟨P.positive, Real.sqrt_nonneg _, RoundRay.sqrt_lt_dc P.positive (P.cap_ok v).2⟩
  rw [LY_eq hn]
  exact hs.Lker_pos

lemma smooth_invDelay : ContDiff ℝ 2 (fun p : Arg => P.invDelay (p.2 ⬝ᵥ p.2)) := by
  have hc : ContDiff ℝ 2 P.cap := contDiff_capY _ _
  have hv : ContDiff ℝ 2 fun p : Arg => p.2 ⬝ᵥ p.2 :=
    (contDiff_dot_self (k := 2)).comp contDiff_snd
  exact contDiff_const.div ((contDiffOn_LY_two P.positive).comp_contDiff (hc.comp hv)
    fun p => P.cap_ok p.2) fun p => (P.den_pos p.2).ne'

lemma orth_invDelay (v w : V3) (ho : v ⬝ᵥ w = 0) :
    HasDerivAt (fun s : ℝ => P.invDelay ((v + s • w) ⬝ᵥ (v + s • w))) 0 0 := by
  have hc : DifferentiableAt ℝ P.cap (v ⬝ᵥ v) :=
    (contDiff_capY _ _ (k := 1)).differentiable one_ne_zero _
  have hd := ((contDiffOn_LY_two P.positive).contDiffAt
    ((isOpen_YD _).mem_nhds (P.cap_ok v))).differentiableAt (by norm_num)
  have hh : DifferentiableAt ℝ P.invDelay (v ⬝ᵥ v) :=
    (differentiableAt_const _).div (hd.comp _ hc) (P.den_pos v).ne'
  exact (hh.hasDerivAt.comp_of_eq (0:ℝ) (orth_deriv ho) (by simp)).congr_deriv (by simp)

variable (Q : Kernel M)

def adjustment (p : Arg) :=
  2 * P.t * (Q.shift X P.z * P.invDelay (p.2 ⬝ᵥ p.2) - Q.boxed X P.a p)

lemma smooth_adjustment : ContDiff ℝ 2 (P.adjustment Q) :=
  contDiff_const.mul ((contDiff_const.mul P.smooth_invDelay).sub (Q.boxed_smooth X P.a))

lemma adjustment_orth (p q : Arg) (ho : p.2 ⬝ᵥ q.2 = 0) :
    fderiv ℝ (P.adjustment Q) p q = -(2 * P.t * fderiv ℝ (Q.boxed X P.a) p q) := by
  have hd := ((P.smooth_adjustment Q).differentiable (by norm_num) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) (line_deriv p q) (by simp)
  have hh := ((Q.boxed_smooth X P.a).differentiable (by norm_num) p).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) (line_deriv p q) (by simp)
  refine hd.unique ?_
  refine ((((P.orth_invDelay _ _ ho).const_mul (Q.shift X P.z)).sub hh).const_mul
    (2 * P.t)).congr_deriv ?_
  ring

lemma adjustment_bound (p q : Arg) (hp : p.1 ∈ S2) (ho : p.2 ⬝ᵥ q.2 = 0)
    (hq : ‖q.1‖ ≤ 1) (hq' : ‖q.2‖ ≤ Real.sqrt (p.2 ⬝ᵥ p.2)) :
    |fderiv ℝ (P.adjustment Q) p q| ≤ 2 * M := by
  have h0 : 0 ≤ 2 * P.t := mul_nonneg (by norm_num) P.time.1
  rw [P.adjustment_orth _ _ _ ho, abs_neg, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul (by linarith [P.time.2]) (Q.boxed_angular _ _ _ hp _ ho hq hq')
    (abs_nonneg _) (by norm_num)

lemma cap_eq (x : Sph) :
    P.cap (WithLp.ofLp (P.b x) ⬝ᵥ WithLp.ofLp (P.b x)) = ‖P.b x‖ ^ 2 := by
  rw [dot_ofLp]
  exact capY_of_le (cap_params X P.positive).2.1
    (pow_le_pow_left₀ (norm_nonneg _) ((P.b.norm_coe_le_norm x).trans
      (closure_Ostar_subset P.inside).2.2) 2)

lemma invDelay_eq (x : Sph) :
    P.invDelay (WithLp.ofLp (P.b x) ⬝ᵥ WithLp.ofLp (P.b x)) = X.ILc P.z x := by
  rw [invDelay, P.cap_eq, LY_eq (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), P.inverse_eq]

lemma adjustment_eq (x : Sph) :
    P.adjustment Q (pt x, WithLp.ofLp (P.b x)) = 2 * Q.correction X P.z x := by
  simp only [adjustment, P.invDelay_eq, Kernel.correction, ContinuousMap.smul_apply,
    ContinuousMap.sub_apply, smul_eq_mul, Kernel.values_apply, Kernel.value, z]
  ring

/-- Ambient representatives of the unhalved divergence and curl. -/
def divergence (u : V3 → ℝ) (p : Arg) : ℝ := SA X u P.t P.a p + P.adjustment R p

def curl (p : Arg) : ℝ := P.adjustment I p

variable {u : V3 → ℝ}

lemma smooth_divergence (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (P.divergence u) := by
  obtain ⟨hm, hY, hd⟩ := cap_params X P.positive
  exact (contDiff_Samb P.positive hm hY hd hu).add (P.smooth_adjustment _)

lemma smooth_curl : ContDiff ℝ 2 P.curl := P.smooth_adjustment _

lemma divergence_eq (hu : ∀ x : Sph, 0 < X.u x) (htr : ∀ x : Sph, X.u x = u (pt x)) (x : Sph) :
    P.divergence u (pt x, WithLp.ofLp (P.b x)) = (pairSource X R I P.z).1 x := by
  have hs := P.sub x
  have he : cCap P.a (capLo X P.a) (capHi X P.a) (WithLp.ofLp (P.b x)) =
      intercept P.a ‖P.b x‖ := by
    change NonzeroImpactWitness.cK P.a (P.cap _) = _
    rw [P.cap_eq, NonzeroImpactWitness.cK_eq P.positive (sq_nonneg _)
      (pow_lt_pow_left₀ hs.hd (norm_nonneg _) two_ne_zero), Real.sqrt_sq (norm_nonneg _)]
  simp only [divergence, SA, Samb, he, P.adjustment_eq, pairSource, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul, P.round_eq hu, FitData.ut, htr]
  ring

lemma curl_eq (x : Sph) :
    P.curl (pt x, WithLp.ofLp (P.b x)) = (pairSource X R I P.z).2 x :=
  P.adjustment_eq I x

/-- Apply the coupled bootstrap to the continuous fixed point. -/
theorem field (hu : ContDiff ℝ 2 u) (hp : ∀ x : Sph, 0 < X.u x)
    (htr : ∀ x : Sph, X.u x = u (pt x)) :
    ∃ B : V3 → V3, ContDiff ℝ 2 B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, B (pt x) = WithLp.ofLp (P.b x)) ∧
      (∀ x ∈ S2, divA B x = P.divergence u (x, B x)) ∧
      ∀ x ∈ S2, curlA B x = P.curl (x, B x) := by
  let F := (pairSource X R I P.z).1
  let G := (pairSource X R I P.z).2
  have hc (ψ : Arg → ℝ) (hs : ContDiff ℝ 2 ψ)
      {f : SF} (he : ∀ x : Sph, ψ (pt x, WithLp.ofLp (P.b x)) = f x) :
      Composed F G f := by
    refine composed_of_hodge (Ψ := fun p => ψ (WithLp.ofLp p.1, WithLp.ofLp p.2))
      (hs.comp ((PiLp.contDiff_ofLp.comp contDiff_fst).prodMk
        (PiLp.contDiff_ofLp.comp contDiff_snd))) ?_
    intro y
    rw [← he, P.field_eq]
  obtain ⟨B, hB, ht, hb, hF, hG⟩ := hodge_bootstrap
    (hc _ (P.smooth_divergence hu) (P.divergence_eq hp htr)) (hc _ P.smooth_curl P.curl_eq)
  have hb' (x : Sph) : B (pt x) = WithLp.ofLp (P.b x) := by rw [P.field_eq, ← hb]
  have hm := pair_mean X R I P.z
  refine ⟨B, hB, ht, hb', ?_, ?_⟩
  · intro x hx
    obtain ⟨θ, φ, rfl⟩ := exists_nVec_eq hx
    rw [← divS_eq_divA, hF, hm.1, sub_zero, ← P.divergence_eq hp htr, ← hb']
    rfl
  · intro x hx
    obtain ⟨θ, φ, rfl⟩ := exists_nVec_eq hx
    rw [← curlS_eq_curlA, hG, hm.2, sub_zero, ← P.curl_eq, ← hb']
    rfl

lemma divergence_bound (hu : ContDiff ℝ 2 u)
    (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ M) (p q : Arg) (hp : p.1 ∈ S2)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hq' : ‖q.2‖ ≤ Real.sqrt (p.2 ⬝ᵥ p.2)) :
    |fderiv ℝ (P.divergence u) p q| ≤ 4 * M := by
  obtain ⟨hm, hY, hd⟩ := cap_params X P.positive
  have hS : DifferentiableAt ℝ (SA X u P.t P.a) p :=
    (contDiff_Samb P.positive hm hY hd hu).differentiable (by norm_num) p
  have hR := (P.smooth_adjustment R).differentiable (by norm_num) p
  have he : |fderiv ℝ u p.1 q.1| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ u p.1).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hq).trans (hdu _ hp))
  have hf : |fderiv ℝ (SA X u P.t P.a) p q| ≤ 2 * M := by
    rw [SA, fderiv_Samb_eq P.positive hm hY hd hu p q ho, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.time.1)]
    exact mul_le_mul (by linarith [P.time.2]) he (abs_nonneg _) (by norm_num)
  have hh := P.adjustment_bound R p q hp ho hq hq'
  change |fderiv ℝ (SA X u P.t P.a + P.adjustment R) p q| ≤ _
  rw [fderiv_add hS hR, add_apply]
  exact (abs_add_le _ _).trans (by linarith)

theorem bochner_bound (hu : ContDiff ℝ 2 u) (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ M)
    (x : V3) (hx : x ∈ S2) (e₁ e₂ : V3) (F : Frame e₁ e₂ x) (d : ℝ) (hd : 0 ≤ d) :
    |fderiv ℝ (P.divergence u) (x, d • e₁) (e₁, -d • x)| +
      |fderiv ℝ P.curl (x, d • e₁) (e₂, 0)| +
      |fderiv ℝ (P.divergence u) (x, d • e₁) (0, d • e₂)| +
      |fderiv ℝ P.curl (x, d • e₁) (0, d • e₂)| ≤ 2 * (6 * M) := by
  have ho1 : (d • e₁) ⬝ᵥ (-d • x) = 0 := by
    rw [smul_dotProduct, dotProduct_smul, F.hux]; simp
  have ho2 : (d • e₁) ⬝ᵥ (d • e₂) = 0 := by
    rw [smul_dotProduct, dotProduct_smul, F.huv]; simp
  have hn : Real.sqrt ((d • e₁) ⬝ᵥ (d • e₁)) = d := by
    rw [smul_dotProduct, dotProduct_smul, F.hu, smul_eq_mul, smul_eq_mul, mul_one,
      Real.sqrt_mul_self hd]
  have h1 : ‖-d • x‖ ≤ Real.sqrt ((d • e₁) ⬝ᵥ (d • e₁)) := by
    rw [hn, norm_smul, norm_neg, Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_right hd (norm_le_one_of_dot hx)
  have h2 : ‖d • e₂‖ ≤ Real.sqrt ((d • e₁) ⬝ᵥ (d • e₁)) := by
    rw [hn, norm_smul, Real.norm_of_nonneg hd]
    exact mul_le_of_le_one_right hd (norm_le_one_of_dot F.hv)
  have h0 : ‖(0 : V3)‖ ≤ 1 := by simp
  have h₁ := P.divergence_bound hu hdu (x, d • e₁) (e₁, -d • x) hx ho1
    (norm_le_one_of_dot F.hu) h1
  have h₂ := P.adjustment_bound I (x, d • e₁) (e₂, 0) hx (by simp) (norm_le_one_of_dot F.hv)
    (by simp)
  have h₃ := P.divergence_bound hu hdu (x, d • e₁) (0, d • e₂) hx ho2 h0 h2
  have h₄ := P.adjustment_bound I (x, d • e₁) (0, d • e₂) hx ho2 h0 h2
  unfold curl
  linarith

end Point

end

end NullPenrose.ShearedFit
