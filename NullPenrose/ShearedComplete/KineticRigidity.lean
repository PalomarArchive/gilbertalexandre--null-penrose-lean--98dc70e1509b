module

public import NullPenrose.ShearedComplete.ImpactRigidity
public import NullPenrose.ShearedComplete.LawEquivalence

/-!
# Vanishing connection, matter energy and angular delay at equality

With zero impact the scalar fitting equation exactly cancels the intercept part of the
energy. The nonnegative inner and outer connection squares therefore vanish. The tail
momentum law then kills the full sky gradient of the intercept. We use the meridians to
obtain constancy, including the poles.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Schwarzschild NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.ShearedComplete
open NullPenrose.Characteristic.RotRay NullPenrose.AdaptedFrame

lemma kinetic_nonneg (N : NonzeroImpactRay) (w : ℝ → Plane) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ kinetic N w s :=
  div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Dt_pos N hs).le

lemma zero_of_P_sq (N : NonzeroImpactRay) (w : Plane) {s : ℝ} (hs : 0 ≤ s)
    (hz : P (frame N s) w 0 ^ 2 + P (frame N s) w 1 ^ 2 ≤ 0) : w = 0 := by
  have he : (frame N s).det ≠ 0 := by rw [frame_det]; exact (Dt_pos N hs).ne'
  have hp0 : P (frame N s) w 0 = 0 := by nlinarith [sq_nonneg (P (frame N s) w 1)]
  have hp1 : P (frame N s) w 1 = 0 := by nlinarith [sq_nonneg (P (frame N s) w 0)]
  apply P_injective he
  ext i
  fin_cases i
  · rw [Fin.zero_eta, hp0]; simp [P]
  · rw [Fin.mk_one, hp1]; simp [P]

lemma zero_of_kinetic (N : NonzeroImpactRay) (w : ℝ → Plane) {s : ℝ} (hs : 0 ≤ s)
    (hz : kinetic N w s = 0) : w s = 0 := by
  exact zero_of_P_sq N (w s) hs ((div_eq_zero_iff.mp hz).resolve_right (Dt_pos N hs).ne').le

lemma vanishes_Icc {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hf : ContinuousOn f (Icc 0 b))
    (hae : ∀ᵐ s ∂(volume.restrict (Ioi 0)), f s = 0) : EqOn f (fun _ => 0) (Icc 0 b) := by
  have ha := ae_restrict_of_ae_restrict_of_subset (show Ioo 0 b ⊆ Ioi 0 from fun _ h => h.1) hae
  have hh : EqOn f (fun _ => 0) (Ioo 0 b) :=
    Measure.eqOn_open_of_ae_eq ha isOpen_Ioo (hf.mono Ioo_subset_Icc_self) continuousOn_const
  exact hh.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hb.ne])

lemma vanishes_Ioi {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ContinuousOn f (Ioi b))
    (hae : ∀ᵐ s ∂(volume.restrict (Ioi 0)), f s = 0) : EqOn f (fun _ => 0) (Ioi b) :=
  Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hb) hae)
    isOpen_Ioi hf continuousOn_const

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

lemma Cflat_nonneg (ω : ℝ × ℝ) : 0 ≤ K.Cflat ω :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs =>
    add_nonneg (kinetic_nonneg (K.ray ω) (K.fields.w K.toGraphCoframe ω) (le_of_lt hs))
      (K.data.energy_nonneg ω (le_of_lt hs))

lemma Cflat_zero_ae (heq : K.Estar2 = K.aC) : ∀ᵐ ω ∂skyProb, K.Cflat ω = 0 := by
  have hp (ω : ℝ × ℝ) : K.p0 ω = 0 := K.p_zero heq (nVec_dot_self _ _)
  have hint : Integrable (fun ω => (K.ray ω).X.u) skyProb :=
    integrable_skyProb K.u_continuous.continuousOn
  have hh := heq
  simp only [Estar2, hp, mul_zero, add_zero] at hh
  rw [integral_add hint K.int_Cflat, K.mean_u heq] at hh
  exact (integral_eq_zero_iff_of_nonneg K.Cflat_nonneg K.int_Cflat).mp (by linarith)

lemma split_Cflat (ω : ℝ × ℝ) (hω : K.Cflat ω = 0) :
    (∫ s in Ioi (0:ℝ), kinetic (K.ray ω) (K.fields.w K.toGraphCoframe ω) s) = 0 ∧
    (∫ s in Ioi (0:ℝ), K.fields.energyDensity K.toGraphCoframe ω s) = 0 := by
  have hk := K.data.kinetic_integrable ω
  have he := K.data.energy_integrable ω
  have hh := integral_add hk he
  have h0 : 0 ≤ ∫ s in Ioi (0:ℝ), kinetic (K.ray ω) (K.fields.w K.toGraphCoframe ω) s :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hs => kinetic_nonneg _ _ (le_of_lt hs))
  have h1 : 0 ≤ ∫ s in Ioi (0:ℝ), K.fields.energyDensity K.toGraphCoframe ω s :=
    setIntegral_nonneg measurableSet_Ioi (fun _ hs => K.data.energy_nonneg _ (le_of_lt hs))
  have hs := hh.symm.trans hω
  constructor <;> linarith

theorem energy_zero_ae (heq : K.Estar2 = K.aC) :
    ∀ᵐ ω ∂skyProb, ∀ᵐ s ∂(volume.restrict (Ioi 0)), K.fields.energy ω s = 0 := by
  filter_upwards [K.Cflat_zero_ae heq] with ω hω
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] K.fields.energyDensity K.toGraphCoframe ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact K.data.energy_nonneg ω (le_of_lt hs)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (K.data.energy_integrable ω)).mp
    (K.split_Cflat ω hω).2
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with s hs ht
  exact (mul_eq_zero.mp hs).resolve_left (Dt_pos (K.ray ω) (le_of_lt ht)).ne'

lemma kinetic_zero (heq : K.Estar2 = K.aC) {ω : ℝ × ℝ} (hω : ω ∈ skyDomain) :
    (∫ s in Ioi (0:ℝ), kinetic (K.ray ω) (K.fields.w K.toGraphCoframe ω) s) = 0 :=
  eqOn_skyDomain_of_ae K.data.kinetic_continuous.continuousOn
    ((K.Cflat_zero_ae heq).mono fun ω h => (K.split_Cflat ω h).1) ω hω

theorem w_zero (heq : K.Estar2 = K.aC) {ω : ℝ × ℝ} (hω : ω ∈ skyDomain)
    {s : ℝ} (hs : 0 ≤ s) : K.fields.w K.toGraphCoframe ω s = 0 := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      kinetic (K.ray ω) (K.fields.w K.toGraphCoframe ω) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact kinetic_nonneg _ _ (le_of_lt ht)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (K.data.kinetic_integrable ω)).mp
    (K.kinetic_zero heq hω)
  ext i
  have ha : ∀ᵐ t ∂(volume.restrict (Ioi 0)), K.fields.w K.toGraphCoframe ω t i = 0 := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with t ht ht'
    rw [zero_of_kinetic _ _ (le_of_lt ht') ht, Pi.zero_apply]
  have hT := (K.ray ω).X.hT
  rcases le_or_gt s (K.ray ω).X.T with ht | ht
  · exact vanishes_Icc hT ((K.data.connection ω).1 i) ha ⟨hs, ht⟩
  · have hc : ContinuousOn (fun t => K.fields.w K.toGraphCoframe ω t i)
        (Ioi (K.ray ω).X.T) := by
      refine ((K.data.outer_cont ω i).mono Ioi_subset_Ici_self).congr fun t ht' => ?_
      exact congrFun (K.fields.w_out _ _ _ ht').symm i
    exact vanishes_Ioi hT.le hc ha ht

lemma slope_zero (heq : K.Estar2 = K.aC) {ω : ℝ × ℝ} (hω : ω ∈ skyDomain) :
    K.slopeU ω = 0 := by
  let s := (K.ray ω).X.T + 1
  have hT : (K.ray ω).X.T < s := by unfold s; linarith
  ext i
  have hd := tail_deriv _ (K.data.law ω) (K.data.cone ω) (K.L_tail ω) hT i
  have hd' : HasDerivAt (fun t => t * K.slopeU ω i) 0 s := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hT] with t ht
    simp [K.w_zero heq hω ((K.ray ω).X.hT.trans ht).le]
  simpa using ((hasDerivAt_id' s).mul_const (K.slopeU ω i)).unique hd'

lemma meridian_deriv (heq : K.Estar2 = K.aC) {θ φ : ℝ} (hω : (θ, φ) ∈ skyDomain) :
    HasDerivAt (fun t => K.u (nVec t φ)) 0 θ := by
  have h := K.slope_zero heq hω
  have hu := K.hu.differentiable one_ne_zero (nVec θ φ)
  refine (hu.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_nVec_θ θ φ)).congr_deriv ?_
  have hd := (hat_frame K.b θ φ).decomp (eθ θ φ)
  have h0 : fderiv ℝ K.u (nVec θ φ) (ehat K.b θ φ 0) = 0 := congrFun h 0
  have h1 : fderiv ℝ K.u (nVec θ φ) (ehat K.b θ φ 1) = 0 := congrFun h 1
  rw [hd, dotProduct_comm (eθ θ φ) (nVec θ φ), nVec_dot_eθ]
  simp [h0, h1]

lemma u_const (heq : K.Estar2 = K.aC) {x : V3} (hx : x ⬝ᵥ x = 1) :
    K.u x = K.u (nVec 0 0) := by
  obtain ⟨⟨θ, φ⟩, hω, rfl⟩ := exists_skyDomain_nVec hx
  have hd : ∀ t ∈ Icc 0 θ, HasDerivAt (fun t => K.u (nVec t φ)) 0 t :=
    fun t ht => K.meridian_deriv heq ⟨⟨ht.1, ht.2.trans hω.1.2⟩, hω.2⟩
  have hc : ContinuousOn (fun t => K.u (nVec t φ)) (Icc 0 θ) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hω.1.1 hc
    (fun t ht => hd t (Ioo_subset_Icc_self ht)) intervalIntegrable_const
  have hn : nVec 0 φ = nVec 0 0 := by simp [nVec]
  rw [intervalIntegral.integral_zero, hn] at hh
  exact sub_eq_zero.mp hh.symm

theorem delay_eq (heq : K.Estar2 = K.aC) (ω : ℝ × ℝ) :
    (K.ray ω).X.u = K.aC := by
  have hu (ω : ℝ × ℝ) : (K.ray ω).X.u = K.u (nVec 0 0) :=
    (K.radius ω).trans (K.u_const heq (nVec_dot_self _ _))
  rw [hu]
  simpa [hu] using K.mean_u heq

theorem ri_eq (heq : K.Estar2 = K.aC) {ω : ℝ × ℝ} (hω : ω ∈ skyDomain) :
    (K.ray ω).X.r 0 = K.aC := by
  have ha : 0 < K.aC := (K.rigidity heq).1 ▸ K.ha
  have h0 (ω : ℝ × ℝ) : 0 ≤ K.aC ^ 2 - (K.ray ω).X.r 0 ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ ((K.ray ω).X.r_pos le_rfl).le
      ((radius_le_intercept _).trans_eq (K.delay_eq heq ω)) _)
  have hi : Integrable (fun ω => K.aC ^ 2 - (K.ray ω).X.r 0 ^ 2) skyProb :=
    (integrable_const _).sub K.int_ri
  have hr : K.aC ^ 2 = ∫ ω, (K.ray ω).X.r 0 ^ 2 ∂skyProb :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have hz : ∫ ω, (K.aC ^ 2 - (K.ray ω).X.r 0 ^ 2) ∂skyProb = 0 := by
    rw [integral_sub (integrable_const _) K.int_ri]
    simp [hr]
  have hh := eqOn_skyDomain_of_ae (continuous_const.sub (K.ri_continuous.pow 2)).continuousOn
    ((integral_eq_zero_iff_of_nonneg h0 hi).mp hz) ω hω
  change K.aC ^ 2 - (K.ray ω).X.r 0 ^ 2 = 0 at hh
  nlinarith [(K.ray ω).X.r_pos le_rfl]

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
