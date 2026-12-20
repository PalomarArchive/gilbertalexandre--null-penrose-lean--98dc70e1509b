module

public import NullPenrose.ShearedComplete.AngularSources

/-!
# Confinement of the coupled fitting homotopy

The mean equation bounds the inverse-delay average from below. After removing the
finite correction, the real trace at a maximal impact is the round trace plus a
uniformly bounded error. The Bochner estimate, the scale bound and the logarithmic
critical estimate then apply to every continuous fixed point on the closed degree box.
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
open NullPenrose.DelayAndDegree NullPenrose.Lemma10Uniformity

namespace Point

variable {M : ℝ} {X : FitData} {R I : Kernel M} (P : Point X R I)

lemma intercept_integrable :
    Integrable (fun ω => intercept P.a ‖P.b (skyPt ω)‖) skyProb := by
  simp_rw [← P.c_eq]
  exact integrable_comp_skyPt _

lemma intercept_mean : (∫ ω, intercept P.a ‖P.b (skyPt ω)‖ ∂skyProb) = X.ub := by
  simp_rw [← P.c_eq]
  exact P.mean

lemma inverse_lower : Real.exp (-9) * P.a / 2 ≤ avg (X.ILc P.z) := by
  have hm : Measurable fun ω => intercept P.a ‖P.b (skyPt ω)‖ := by
    simp_rw [← P.c_eq]
    exact ((X.Cc P.z).continuous.comp continuous_skyPt).measurable
  have hi : Integrable (fun ω => 1 / Lker P.a ‖P.b (skyPt ω)‖) skyProb := by
    simp_rw [← P.inverse_eq]
    exact integrable_comp_skyPt _
  unfold avg
  simp_rw [P.inverse_eq]
  exact BochnerFit.pstar_ge_of_fit (fun ω => P.sub (skyPt ω)) X.hub hm
    P.intercept_integrable hi P.intercept_mean

lemma shift_bound (Q : Kernel M) : |P.t * Q.shift X P.z| ≤ Zcrit 700 6000 X.ub M := by
  have h := Q.M_nonneg
  have hu := X.hub
  have h0 : 0 < Real.exp (-9) * X.ub / 2 := by positivity
  have hl : Real.exp (-9) * X.ub / 2 ≤ avg (X.ILc P.z) :=
    le_trans (by gcongr; exact P.lower) P.inverse_lower
  rw [abs_mul, abs_of_nonneg P.time.1]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) P.time.2) ?_
  rw [Kernel.shift, abs_div, abs_of_pos (X.avg_ILc_pos _)]
  calc
    _ ≤ M / (Real.exp (-9) * X.ub / 2) :=
      div_le_div₀ h ((abs_avg_le _).trans (Q.values_bound X P.z)) h0 hl
    _ = 2 * Real.exp 9 * M / X.ub := by rw [Real.exp_neg]; field_simp
    _ ≤ _ := by
      unfold Zcrit
      have := Real.exp_pos 9
      have hq : 2 * Real.exp 9 * M / X.ub ≤ 2 * Real.exp 9 * 700 * M / X.ub := by
        gcongr ?_ * M / X.ub
        linarith
      linarith

lemma correction_trace (x : Sph) :
    (pairSource X R I P.z).1 x =
      2 * X.Sc P.z x + 2 * (P.t * R.shift X P.z) / Lker P.a ‖P.b x‖ -
        2 * P.t * R.values X P.z x := by
  simp only [pairSource, Kernel.correction, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.add_apply, P.inverse_eq, smul_eq_mul]
  ring

lemma correction_error (x : Sph) :
    |-(2 * P.t * R.values X P.z x)| ≤ 2 * (6 * M) := by
  have h := R.M_nonneg
  rw [abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) P.time.1)]
  have he : |R.values X P.z x| ≤ M :=
    ((R.values X P.z).norm_coe_le_norm x).trans (R.values_bound X P.z)
  exact (mul_le_mul (by linarith [P.time.2] : 2 * P.t ≤ 2) he (abs_nonneg _) (by norm_num)).trans
    (by linarith)

lemma trace_estimate (hu : ∀ x : Sph, 0 < X.u x) (x : Sph) :
    ∃ m e : ℝ, 0 ≤ m ∧ |e| ≤ 2 * (6 * M) ∧
      (pairSource X R I P.z).1 x = 2 * (1 + P.t * R.shift X P.z) / Lker P.a ‖P.b x‖ -
        (momentK P.a ‖P.b x‖ + m) + e := by
  have hp : 0 < X.ut P.t x := by
    have h := hu x
    have h0 := X.hub
    unfold FitData.ut
    rcases le_total X.ub (X.u x) with h' | h'
    · nlinarith [P.time.1]
    · nlinarith [P.time.2]
  obtain ⟨ht, hm⟩ := trace_round (P.sub x) hp
  refine ⟨_, _, hm, P.correction_error x, ?_⟩
  rw [P.correction_trace, P.round_eq hu, ht, Complex.zero_re]
  ring

theorem confinement {u : V3 → ℝ} (hu : ContDiff ℝ 2 u) (hp : ∀ x : Sph, 0 < X.u x)
    (htr : ∀ x : Sph, X.u x = u (pt x)) (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ M) :
    P.a ≤ BochnerFit.amax X.ub (2 * (6 * M)) ∧ ‖P.b‖ ≤ kapS X.ub M (6 * M) * P.a := by
  obtain ⟨B, hB, ht, hb, hD, hC⟩ := P.field hu hp htr
  obtain ⟨n, hn, hmax, _, _, _, _, hBM⟩ :=
    SharpnessAndBochner.exists_bochnerMax_of_fixed_point hB ht
      (fun _ => (P.smooth_divergence hu).differentiable (by norm_num) _)
      (fun _ => P.smooth_curl.differentiable (by norm_num) _) hD hC (P.bochner_bound hu hdu)
  let n' : Sph := ⟨WithLp.toLp 2 n, mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one hn)⟩
  have hn' : pt n' = n := rfl
  have hN (x : Sph) : Real.sqrt (B (pt x) ⬝ᵥ B (pt x)) = ‖P.b x‖ := by
    rw [hb, dot_ofLp, Real.sqrt_sq (norm_nonneg _)]
  have hmax' (x : Sph) : ‖P.b x‖ ≤ ‖P.b n'‖ := by
    rw [← hN, ← hN n', hn']
    exact Real.sqrt_le_sqrt (hmax _ (ofLp_dot_self x))
  have hmaxn : Real.sqrt (B n ⬝ᵥ B n) = ‖P.b n'‖ := by rw [← hn', hN]
  rw [hmaxn] at hBM
  have hA := a_le_amax_of_fit X.hub (fun ω => P.sub (skyPt ω)) P.intercept_integrable
    P.intercept_mean (fun ω => hmax' (skyPt ω)) hBM
  have hz : ‖((P.t * R.shift X P.z : ℝ) : ℂ)‖ ≤ Zcrit 700 6000 X.ub M := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact P.shift_bound R
  have hdiv := hD n hn
  rw [← hn', hb, P.divergence_eq hp htr n'] at hdiv
  obtain ⟨m, e, hm, he, htrace⟩ := P.trace_estimate hp n'
  have hgap : gapU X.ub M (6 * M) ≤ Δc P.a ‖P.b n'‖ :=
    delta_max_ge X.hub P.lower (P.sub n') hBM hz (hdiv.trans htrace) hm he
  have hbound := le_kapS_of_gap P.positive (norm_nonneg _) hgap
  exact ⟨hA, (ContinuousMap.norm_le _ ((norm_nonneg _).trans hbound)).mpr
    (fun x => (hmax' x).trans hbound)⟩

end Point

/-- For every admissible pair of normalized corrections the coupled map has a fixed
point at the target time. The degree and linearization at time zero are the round ones. -/
theorem exists_point {u : V3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < u x) {M : ℝ}
    (hm : ∀ x ∈ S2, |u x| ≤ M) (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ M)
    (R I : Kernel M) : ∃ P : Point (fitDataC2 hu hp M (6 * M)) R I, P.t = 1 := by
  let X := fitDataC2 hu hp M (6 * M)
  have htr : ∀ x : Sph, X.u x = u (pt x) := fun _ => rfl
  have hpos : ∀ x : Sph, 0 < X.u x := fun x => hp _ (ofLp_dot_self x)
  have hM := R.M_nonneg
  have hdu' : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ 6 * M := fun x hx => (hdu x hx).trans (by linarith)
  have hκ : kapS X.ub M (6 * M) < X.κ := kapS_lt_kapO _ _ _
  have hround := fitApriori_C2 X hu hp htr hm hdu' le_rfl hκ
  have h0 := hom_zero X R I
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closure X.O, Hom X R I t p = p →
      X.ub ≤ p.1 ∧ p.1 ≤ X.A ∧ ‖p.2‖ ≤ kapS X.ub M (6 * M) * p.1 := by
    rintro t ht ⟨a,b⟩ hcl heq
    let P : Point X R I := ⟨t, a, b, ht, hcl, heq⟩
    exact ⟨P.lower, P.confinement hu hpos htr hdu⟩
  obtain ⟨⟨a,b⟩, hcl, heq⟩ := exists_fixedPoint_of_apriori X.hub X.hA
    (kapS_pos _ _ _).le hκ (hom_continuous X R I).continuousOn (compact_hom X R I) ha
    (by rw [h0]; exact X.Hom_zero_seed _) (by rw [h0]; exact hround.uniq)
    (by rw [h0]; exact X.hasFDerivAt_seed _)
  exact ⟨⟨1, a, b, ⟨zero_le_one, le_rfl⟩, subset_closure hcl, heq⟩, rfl⟩

/-- The fitted pair for a prescribed normalized moment perturbation. The real and
imaginary components of `ζ` are free constants, fixed by the mean-zero conditions. -/
structure Solution (u : V3 → ℝ) (F G : ℝ → Arg → ℝ) where
  a : ℝ
  b : V3 → V3
  ζ : ℂ
  ha : 0 < a
  hb : ContDiff ℝ 2 b
  tangent : ∀ x : V3, x ⬝ᵥ x = 1 → b x ⬝ᵥ x = 0
  sub : ∀ θ φ : ℝ, Real.sqrt (sqS b θ φ) < dc a
  mean : (∫ ω, intercept a (Real.sqrt (sqS b ω.1 ω.2)) ∂skyProb) =
    ∫ ω, u (nVec ω.1 ω.2) ∂skyProb
  divergence : ∀ θ φ, Lker a (Real.sqrt (sqS b θ φ)) *
    (divS b θ φ / 2 + u (nVec θ φ) - intercept a (Real.sqrt (sqS b θ φ)) +
      F a (nVec θ φ, b (nVec θ φ))) = ζ.re
  curl : ∀ θ φ, Lker a (Real.sqrt (sqS b θ φ)) *
    (curlS b θ φ / 2 + G a (nVec θ φ, b (nVec θ φ))) = ζ.im

theorem exists_solution_of_bounds {u : V3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < u x) {M : ℝ}
    (hm : ∀ x ∈ S2, |u x| ≤ M) (hdu : ∀ x ∈ S2, ‖fderiv ℝ u x‖ ≤ M)
    (R I : Kernel M) : Nonempty (Solution u R.Q I.Q) := by
  let X := fitDataC2 hu hp M (6 * M)
  obtain ⟨P, ht⟩ : ∃ P : Point X R I, P.t = 1 := exists_point hu hp hm hdu R I
  have htr : ∀ x : Sph, X.u x = u (pt x) := fun _ => rfl
  have hpos : ∀ x : Sph, 0 < X.u x := fun x => hp _ (ofLp_dot_self x)
  obtain ⟨B, hB, htan, hb, hD, hC⟩ := P.field hu hpos htr
  have hd (ω : ℝ × ℝ) : Real.sqrt (sqS B ω.1 ω.2) = ‖P.b (skyPt ω)‖ := by
    rw [sqS, ← Unconditional.pt_skyPt ω, hb, dot_ofLp, Real.sqrt_sq (norm_nonneg _)]
  have hQ (Q : Kernel M) (x : Sph) : Q.correction X P.z x =
      Q.shift X P.z / Lker P.a ‖P.b x‖ - Q.Q P.a (pt x, B (pt x)) := by
    rw [Kernel.correction, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, P.inverse_eq, Kernel.values_apply, Kernel.value, hb,
      Q.boxed_eq X P.inside]
    change P.t * _ = _
    rw [ht]
    simp [div_eq_mul_inv]
  refine ⟨⟨P.a, B, ⟨R.shift X P.z, I.shift X P.z⟩, P.positive, hB, htan, ?_, ?_, ?_, ?_⟩⟩
  · intro θ φ
    rw [hd (θ, φ)]
    exact (P.sub _).hd
  · simp_rw [hd]
    exact P.intercept_mean
  · intro θ φ
    have hl := (P.sub (skyPt (θ,φ))).Lker_pos
    rw [divS_eq_divA, ← Unconditional.pt_skyPt (θ,φ), hD _ (ofLp_dot_self _), hb,
      P.divergence_eq hpos htr (skyPt (θ,φ)), hd (θ,φ)]
    simp only [pairSource, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
      P.round_eq hpos, hQ, FitData.ut, ht, htr, hb]
    field_simp
    ring
  · intro θ φ
    have hl := (P.sub (skyPt (θ,φ))).Lker_pos
    rw [curlS_eq_curlA, ← Unconditional.pt_skyPt (θ,φ), hC _ (ofLp_dot_self _), hb,
      P.curl_eq (skyPt (θ,φ)), hd (θ,φ)]
    simp only [pairSource, ContinuousMap.smul_apply, smul_eq_mul, hQ, hb]
    field_simp
    ring

def Kernel.enlarge {M M' : ℝ} (Q : Kernel M) (h : M ≤ M') : Kernel M' where
  Q := Q.Q
  continuous := Q.continuous
  smooth := Q.smooth
  size a ha p hp hx := (Q.size a ha p hp hx).trans h
  angular a ha p hp hx q ho hq hq' := (Q.angular a ha p hp hx q ho hq hq').trans h

/-- Coupled angular fitting for arbitrary amplitudes, with the subcritical gap obtained
at the fixed point. -/
theorem exists_solution {u : V3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < u x) {M N : ℝ}
    (R : Kernel M) (I : Kernel N) : Nonempty (Solution u R.Q I.Q) := by
  obtain ⟨U, D, hU, hD⟩ := exists_C2_bounds hu
  let C := max (max U D) (max M N)
  exact exists_solution_of_bounds (M := C) hu hp
    (fun x hx => (hU x hx).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun x hx => (hD x hx).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (R.enlarge ((le_max_left _ _).trans (le_max_right _ _)))
    (I.enlarge ((le_max_right _ _).trans (le_max_right _ _)))

end

end NullPenrose.ShearedFit
