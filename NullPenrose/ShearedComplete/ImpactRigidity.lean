module

public import NullPenrose.ShearedComplete.FittedMomentumCone
public import NullPenrose.ShearedComplete.Rigidity

/-!
# Vanishing of the impact on a fitted rotating cone at equality

Only a terminal interval has to be shear-free. The weighted Dirichlet square annihilates
the anti-conformal flux on this interval. Its derivative there is
`-λg conj(α)`, forcing `λ = 0`. In particular this argument does not first need
vanishing of the shear or of the matter in the interior.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.ShearedComplete

lemma integrable_QzMu (X : CoframeTransport.RayDirichlet) :
    IntegrableOn (fun s => X.W s * Complex.normSq (X.wz s - X.wm s)) (Ioi 0) := by
  refine ((X.int_Wz.sub (X.int_Wmz.const_mul 2)).add X.int_Wm).congr_fun
    (fun s _ => ?_) measurableSet_Ioi
  rw [Complex.normSq_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.add_apply, Pi.sub_apply]
  ring

lemma minusC_zero_tail (N : NonzeroImpactRay) (hQ : N.dir.QzMu = 0) :
    EqOn (fun t => minus (N.Cmat t)) (fun _ => 0) (Ioi N.X.T) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      fun t => N.dir.W t * Complex.normSq (N.dir.wz t - N.dir.wm t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    show 0 ≤ N.dir.W t * _
    rw [N.dir.hW t ht]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (N.dir.hF t ht).le) (Complex.normSq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_QzMu N.dir)).mp hQ
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioi ?_ continuousOn_const
  · have ha := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi N.X.hT.le) hae
    filter_upwards [ha, ae_restrict_mem measurableSet_Ioi] with t ht (hT : N.X.T < t)
    have ht0 := N.X.hT.trans hT
    change N.Wt t * Complex.normSq (-((N.wt t : ℂ) * N.Pm t) - N.wm t) = 0 at ht
    rw [N.wm_tail hT, sub_zero, N.Wt_normSq_wt ht0, N.Pm_tail hT] at ht
    have hw : 0 < N.wt t := by
      have := N.f_pos ht0
      have := Green.g_pos N.hr ht0.le
      unfold NonzeroImpactRay.wt
      positivity
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hw.ne')
  · exact fun _ ht => (N.hasDerivAt_minusC (N.X.hT.trans ht)).continuousAt.continuousWithinAt

/-- Every ray carrying positive impact has a strictly positive Dirichlet square, even
if it is sheared all the way up to its terminal cut. -/
theorem impact_zero (N : NonzeroImpactRay) (hQ : N.dir.QzMu = 0) : N.d = 0 := by
  let s := N.X.T + 1
  have hT : N.X.T < s := by unfold s; linarith
  have hs := N.X.hT.trans hT
  have hd : HasDerivAt (fun t => minus (N.Cmat t)) 0 s := by
    refine (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hT] with t ht
    exact minusC_zero_tail N hQ ht
  have hz := (N.hasDerivAt_minusC hs).unique hd
  rw [N.X.hβtail s hT.le, zero_sub] at hz
  have hα := N.X.α_ne hs.le
  have hc : -(starRingEnd ℂ) (N.X.α s) ≠ 0 := by simpa
  have hl := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hc)
  have hl' := (mul_eq_zero.mp hl).resolve_right (Green.g_pos N.hr hs.le).ne'
  by_contra hne
  have := N.hr.ha
  have := N.hr.R_pos hs.le
  unfold lam at hl'
  exact (show 0 < 3 * N.a * N.d ^ 2 / (2 * N.R s ^ 5) by positivity).ne' hl'

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

lemma density_ge (ω : ℝ × ℝ) :
    (K.ray ω).dir.QzMu + (K.ray ω).X.r 0 ^ 2 * K.p0 ω ≤ K.density ω := by
  have h1 : 0 ≤ K.Cm ω := K.data.currentRay_nonneg ω
  have h2 := (K.ray ω).PicBulk_nonneg
  have h3 := (K.ray ω).dir.MatSq_nonneg fun t _ => (K.ray ω).X.hj0 t
  have h4 := div_nonneg (Complex.normSq_nonneg (minus (K.ray ω).M)) (K.ray ω).dir.hLpos.le
  unfold density
  linarith

lemma density_nonneg (ω : ℝ × ℝ) : 0 ≤ K.density ω :=
  le_trans (add_nonneg (K.ray ω).dir.QzMu_nonneg (mul_nonneg (sq_nonneg _) (K.hp0 ω)))
    (K.density_ge ω)

lemma impact_and_pressure_ae (heq : K.Estar2 = K.aC) :
    ∀ᵐ ω ∂skyProb, sqS K.b ω.1 ω.2 = 0 ∧ K.p0 ω = 0 := by
  have hsq := K.squares
  obtain ⟨ha, hζ⟩ := K.rigidity heq
  have hz : ∫ ω, K.density ω ∂skyProb = 0 := by
    simpa [heq, ha, hζ] using hsq.symm
  filter_upwards [(integral_eq_zero_iff_of_nonneg K.density_nonneg K.int_density).mp hz]
    with ω hω
  have h0 : K.density ω = 0 := hω
  have hb := K.density_ge ω
  have hp : 0 ≤ (K.ray ω).X.r 0 ^ 2 * K.p0 ω := mul_nonneg (sq_nonneg _) (K.hp0 ω)
  have hQ := (K.ray ω).dir.QzMu_nonneg
  have hd := impact_zero (K.ray ω) (by linarith)
  rw [(K.aligned ω).hd] at hd
  refine ⟨(Real.sqrt_eq_zero (dot_self_nonneg' _)).mp hd, ?_⟩
  exact (mul_eq_zero.mp (show (K.ray ω).X.r 0 ^ 2 * K.p0 ω = 0 by linarith)).resolve_left
    (pow_ne_zero _ ((K.ray ω).X.r_pos le_rfl).ne')

theorem b_zero (heq : K.Estar2 = K.aC) {x : V3} (hx : x ⬝ᵥ x = 1) : K.b x = 0 := by
  obtain ⟨ω, hω, rfl⟩ := exists_skyDomain_nVec hx
  have hs := eqOn_skyDomain_of_ae (continuous_sqS1 K.hb1).continuousOn
    ((K.impact_and_pressure_ae heq).mono fun _ h => h.1)
  exact dotProduct_self_eq_zero.mp (hs ω hω)

theorem p_zero (heq : K.Estar2 = K.aC) {x : V3} (hx : x ⬝ᵥ x = 1) : K.p x = 0 := by
  obtain ⟨ω, hω, rfl⟩ := exists_skyDomain_nVec hx
  exact eqOn_skyDomain_of_ae K.hpc.continuousOn
    ((K.impact_and_pressure_ae heq).mono fun _ h => h.2) ω hω

lemma mean_u (heq : K.Estar2 = K.aC) :
    (∫ ω, (K.ray ω).X.u ∂skyProb) = K.aC := by
  have hz (θ φ : ℝ) : sqS K.b θ φ = 0 := by simp [sqS, K.b_zero heq (nVec_dot_self θ φ)]
  rw [← K.fit_mean]
  simp [hz, intercept_zero, (K.rigidity heq).1]

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
