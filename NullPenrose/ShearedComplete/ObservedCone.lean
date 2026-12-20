module

public import NullPenrose.ShearedComplete.RotatingRigidity
public import NullPenrose.Characteristic.SmoothBalance

/-!
# Measured energy on a sheared cone

An observation identifies the local readings of the balance law with the fields of the
fitted coframe. The physical connection on the original segment determines the energy
density there. Its outer trace, together with the angular derivative of the intercept,
determines the measured graph one-form. The moving-cut balance theorem and the full
price of the appended end therefore refer to the same cone.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.NonzeroImpactAndBalance NullPenrose.FiniteInequality
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.ShearedComplete
open NullPenrose.Characteristic.RotRay NullPenrose.AdaptedFrame

/-- Components in the polar orthonormal frame. -/
def polar (v : V3) (θ φ : ℝ) : E2 := mkE2 (v ⬝ᵥ eθ θ φ) (v ⬝ᵥ eφ θ φ)

/-- Components of the differential of an ambient scalar in the same frame. -/
def polarDiff (u : V3 → ℝ) (θ φ : ℝ) : E2 :=
  let A := fderiv ℝ u (nVec θ φ)
  mkE2 (A (eθ θ φ)) (A (eφ θ φ))

/-- Matching to the coordinate observation. All identifications are pointwise.
No relation between integrated energies is part of these data. -/
structure Observation (K : FittedMomentumCone) (B : BalanceDatum) : Prop where
  time : ∀ θ φ, B.T θ φ = K.T (nVec θ φ)
  delay : ∀ θ φ, B.u θ φ = K.u (nVec θ φ)
  radius : ∀ θ φ, ∀ s ∈ Icc 0 (B.T θ φ), B.r s θ φ = (K.ray (θ, φ)).X.r s
  pressure : ∀ θ φ, B.p 0 θ φ = K.p (nVec θ φ)
  energy : ∀ θ φ, ∀ s ∈ Icc 0 (B.T θ φ), B.e s θ φ = K.fields.e s (nVec θ φ)
  end_vacuum : ∀ θ φ s, B.T θ φ < s → K.fields.e s (nVec θ φ) = 0
  connection : ∀ θ φ, ∀ s ∈ Icc 0 (B.T θ φ),
    B.r s θ φ ^ 2 * B.wq2 s θ φ =
      kinetic (K.ray (θ, φ)) (K.fields.w K.toGraphCoframe (θ, φ)) s
  differential : ∀ θ φ, B.du θ φ = polarDiff K.u θ φ
  graph : ∀ θ φ, B.Z θ φ = polar (K.fields.Wout (B.T θ φ) (nVec θ φ)) θ φ +
    (1 / B.R1 θ φ) • B.du θ φ

namespace Observation

variable {K : FittedMomentumCone} {B : BalanceDatum} (h : Observation K B)
include h

lemma T_eq (ω : ℝ × ℝ) : B.T ω.1 ω.2 = (K.ray ω).X.T := by rw [h.time, K.graph]

lemma u_eq (ω : ℝ × ℝ) : B.u ω.1 ω.2 = (K.ray ω).X.u := by rw [h.delay, K.radius]

lemma R_eq (ω : ℝ × ℝ) :
    B.R1 ω.1 ω.2 = (K.ray ω).X.T + (K.ray ω).X.u := by rw [BalanceDatum.R1, h.T_eq, h.u_eq]

lemma initial_eq (ω : ℝ × ℝ) : B.r 0 ω.1 ω.2 = (K.ray ω).X.r 0 :=
  h.radius _ _ _ ⟨le_rfl, (B.hTpos _ _).le⟩

lemma inner_pointwise (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (B.T ω.1 ω.2)) :
    B.r s ω.1 ω.2 ^ 2 * (B.wq2 s ω.1 ω.2 + B.e s ω.1 ω.2) =
      flat (K.ray ω) (K.fields.w K.toGraphCoframe ω) (K.fields.energy ω) s := by
  rw [mul_add, h.connection _ _ _ hs, h.energy _ _ _ hs, h.radius _ _ _ hs,
    (K.ray ω).X.r_sq hs.1, ← Dt_eq]
  rfl

lemma inner_energy (ω : ℝ × ℝ) :
    (∫ s in Ioc 0 (K.ray ω).X.T,
      flat (K.ray ω) (K.fields.w K.toGraphCoframe ω) (K.fields.energy ω) s) =
      B.Wf ω.1 ω.2 := by
  rw [BalanceDatum.Wf, intervalIntegral.integral_of_le (B.hTpos _ _).le, ← h.T_eq ω]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hs =>
    (h.inner_pointwise ω (Ioc_subset_Icc_self hs)).symm

omit h in
lemma graph_algebra (W g : E2) {r : ℝ} (hr : 0 < r) :
    (r * ‖W‖ ^ 2 - inner ℝ W g + ‖g‖ ^ 2 / r) / 3 =
      ‖g‖ ^ 2 / r - inner ℝ (W + (1 / r) • g) g + r * ‖W + (1 / r) • g‖ ^ 2 / 3 := by
  rw [norm_add_sq_real, inner_add_left, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / r)]
  simp only [conj_trivial]
  field_simp
  ring

lemma graph_energy (ω : ℝ × ℝ) :
    tailEnergy ((K.ray ω).X.T + (K.ray ω).X.u)
      (K.fields.outer K.toGraphCoframe ω (K.ray ω).X.T) (K.slopeU ω) =
    ‖B.du ω.1 ω.2‖ ^ 2 / B.R1 ω.1 ω.2 - inner ℝ (B.Z ω.1 ω.2) (B.du ω.1 ω.2) +
      B.R1 ω.1 ω.2 * ‖B.Z ω.1 ω.2‖ ^ 2 / 3 := by
  let v := K.fields.Wout (B.T ω.1 ω.2) (nVec ω.1 ω.2)
  let A := fderiv ℝ K.u (nVec ω.1 ω.2)
  have hdot : ∀ (p z : V3), dotCLM p z = p ⬝ᵥ z := fun p z => dotProduct_comm z p
  have hv := square_rot K.b ω.1 ω.2 (dotCLM v)
  have hu := square_rot K.b ω.1 ω.2 A
  have hwu := projection_rot K.b ω.1 ω.2 (dotCLM v) A
  simp only [hdot] at hv hwu
  rw [h.graph, ← graph_algebra _ _ (show 0 < B.R1 ω.1 ω.2 from B.hR1 _ _), h.differential, ← h.R_eq ω, ← h.T_eq ω]
  change tailEnergy (B.R1 ω.1 ω.2) (project (ehat K.b ω.1 ω.2) v)
    (fun i => A (ehat K.b ω.1 ω.2 i)) = _
  simp only [tailEnergy, polar, polarDiff, norm_sq_mkE2, inner_mkE2, project, hv, hu, hwu]
  rfl

lemma outer_pointwise (ω : ℝ × ℝ) {s : ℝ} (hs : (K.ray ω).X.T < s) :
    flat (K.ray ω) (K.fields.w K.toGraphCoframe ω) (K.fields.energy ω) s =
      kinetic (K.ray ω) (K.fields.w K.toGraphCoframe ω) s := by
  have he := h.end_vacuum ω.1 ω.2 s (by rw [h.T_eq]; exact hs)
  simp [flat, kinetic, Fields.energy, he]

lemma price (ω : ℝ × ℝ) :
    B.RHS ω.1 ω.2 = (K.ray ω).X.u + (K.ray ω).X.r 0 ^ 2 * K.p0 ω + K.Cflat ω := by
  have hi := K.data.flat_integrable ω
  have hi' := hi.mono_set (show Ioc 0 (K.ray ω).X.T ⊆ Ioi 0 from fun _ hs => hs.1)
  have ho := hi.mono_set (Ioi_subset_Ioi (K.ray ω).X.hT.le)
  have hv := setIntegral_congr_fun (μ := volume)
    (f := flat (K.ray ω) (K.fields.w K.toGraphCoframe ω) (K.fields.energy ω))
    (g := kinetic (K.ray ω) (K.fields.w K.toGraphCoframe ω))
    (measurableSet_Ioi (a := (K.ray ω).X.T)) (fun _ hs => h.outer_pointwise ω hs)
  rw [FittedMomentumCone.Cflat, Fields.flatRay, ← Ioc_union_Ioi_eq_Ioi (K.ray ω).X.hT.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi' ho, h.inner_energy ω,
    hv, (K.data.kinetic_tail_eval ω).2, h.graph_energy ω, BalanceDatum.RHS, h.u_eq,
    h.initial_eq, h.pressure]
  unfold FittedMomentumCone.p0
  ring

theorem balance : B.En2 = K.Estar2 + B.ν * B.cosmo := by
  rw [B.balance, B.Estar2_eq, ← BalanceDatum.skyProb_I2 B.C2_RHS]
  congr 1
  exact integral_congr_ae (Eventually.of_forall h.price)

theorem radius_le (θ φ : ℝ) (s : ℝ) (hs : s ∈ Icc 0 (B.T θ φ)) :
    B.r s θ φ ^ 2 ≤ (s + B.u θ φ) ^ 2 := by
  let X := (K.ray (θ,φ)).X
  have ht : s ∈ Icc 0 X.T := by rw [h.T_eq (θ,φ)] at hs; exact hs
  have hh := monotone_excess X ht ⟨X.hT.le, le_rfl⟩ ht.2
  change X.r s - s ≤ X.r X.T - X.T at hh
  rw [X.r_tail le_rfl] at hh
  rw [h.radius θ φ s hs, h.u_eq (θ,φ)]
  exact pow_le_pow_left₀ (X.r_pos hs.1).le (show X.r s ≤ s + X.u by linarith) 2

lemma aC_sq : K.aC ^ 2 ≤ ∫ ω, B.u ω.1 ω.2 ^ 2 ∂skyProb := by
  have hi : Integrable (fun ω => B.u ω.1 ω.2 ^ 2) skyProb :=
    integrable_skyProb ((B.huc.pow 2).continuousOn)
  rw [FittedMomentumCone.aC, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  refine integral_mono K.int_ri hi (fun ω => ?_)
  change (K.ray ω).X.r 0 ^ 2 ≤ B.u ω.1 ω.2 ^ 2
  rw [h.u_eq]
  exact pow_le_pow_left₀ ((K.ray ω).X.r_pos le_rfl).le (radius_le_intercept _) _

lemma preliminary (hν : 0 ≤ B.ν) : K.Estar2 + B.ν * K.aC ^ 3 ≤ B.En2 := by
  have hn (θ φ : ℝ) : 0 ≤ B.u θ φ := by rw [h.delay]; exact (K.upos _ _).le
  have hh := B.balance_ge hν hn h.radius_le (Real.sqrt_nonneg _) h.aC_sq
  have he := h.balance
  rw [B.balance] at he
  rw [add_right_cancel he] at hh
  exact hh

theorem energy_ge (hν : 0 ≤ B.ν) : mν B.ν K.aC ≤ B.En2 / 2 :=
  div_le_div_of_nonneg_right ((add_le_add_left K.energy_ge _).trans (h.preliminary hν))
    (by norm_num)

lemma optical_minimum (hν : 0 ≤ B.ν) (heq : B.En2 / 2 = mν B.ν K.aC) :
    K.Estar2 = K.aC := by
  rw [mν] at heq
  exact le_antisymm (by linarith [h.preliminary hν]) K.energy_ge

lemma cosmo_eq (hr : K.Radial) : B.cosmo = K.aC ^ 3 := by
  have hu (θ φ : ℝ) : B.u θ φ = K.aC := (h.u_eq (θ,φ)).trans (hr.delay _)
  have h0 (θ φ : ℝ) : B.Cc θ φ = 0 := by
    unfold BalanceDatum.Cc
    have hi : ∀ s ∈ Ioo 0 (B.T θ φ), (s + B.u θ φ) ^ 2 - B.r s θ φ ^ 2 = 0 := by
      intro s hs
      rw [h.radius θ φ s (Ioo_subset_Icc_self hs), h.u_eq (θ,φ),
        Optical.radius (K.initial_eq (K.eq_of_radial hr) (θ,φ)) hs.1.le, sub_self]
    simpa using intervalIntegral.integral_congr_Ioo_of_le
      (f := fun s => (s + B.u θ φ) ^ 2 - B.r s θ φ ^ 2)
      (g := fun _ => 0) (μ := volume) (B.hTpos θ φ).le hi
  change (∫ ω, (B.u ω.1 ω.2 ^ 3 + 3 * B.Cc ω.1 ω.2) ∂skyProb) = _
  simp [hu, h0]

theorem eq_of_radial (hr : K.Radial) : B.En2 / 2 = mν B.ν K.aC := by
  rw [h.balance, K.eq_of_radial hr, h.cosmo_eq hr, mν]

/-- The measured field is continuous on the closed incident branch. Its vanishing
almost everywhere therefore determines every value up to and including the join. -/
lemma e_zero (heq : K.Estar2 = K.aC)
    {x : V3} (hx : x ⬝ᵥ x = 1) {s : ℝ} (hs : 0 ≤ s) : K.fields.e s x = 0 := by
  obtain ⟨ω, hω, rfl⟩ := exists_skyDomain_nVec hx
  rcases le_or_gt s (B.T ω.1 ω.2) with ht | ht
  · let t (p : ℝ × ℝ) := min s (B.T p.1 p.2)
    have hm (p : ℝ × ℝ) : t p ∈ Icc 0 (B.T p.1 p.2) :=
      ⟨le_min hs (B.hTpos _ _).le, min_le_right _ _⟩
    have hc : Continuous t := continuous_const.min B.hTc
    have hb : Continuous (fun p : ℝ × ℝ => B.e (t p) p.1 p.2) :=
      B.hec.comp (hc.prodMk continuous_id)
    have hz : ∀ᵐ p ∂skyProb, B.e (t p) p.1 p.2 = 0 := by
      filter_upwards [K.energy_zero_ae heq] with p hp
      have hf : ContinuousOn (K.fields.energy p) (Icc 0 (B.T p.1 p.2)) :=
        (B.hec.slice _ _).continuousOn.congr (fun u hu => (h.energy _ _ u hu).symm)
      rw [h.energy _ _ _ (hm p)]
      exact vanishes_Icc (B.hTpos _ _) hf hp (hm p)
    have hh := eqOn_skyDomain_of_ae hb.continuousOn hz ω hω
    rwa [h.energy _ _ _ (hm ω), show t ω = s from min_eq_left ht] at hh
  · exact h.end_vacuum _ _ _ ht

theorem radial_of_eq (hν : 0 ≤ B.ν) (heq : B.En2 / 2 = mν B.ν K.aC) : K.Radial := by
  have he := h.optical_minimum hν heq
  exact K.radial_of_eq_of_energy he fun _ hx _ => h.e_zero he hx

/-- The fixed-sky finite bound is sharp precisely on radial constrained data. -/
theorem eq_iff_radial (hν : 0 ≤ B.ν) : B.En2 / 2 = mν B.ν K.aC ↔ K.Radial :=
  ⟨h.radial_of_eq hν, h.eq_of_radial⟩

end Observation

end

end NullPenrose.Characteristic.Momentum
