module

public import NullPenrose.ShearedComplete.KineticRigidity
public import NullPenrose.ShearedComplete.OpticalRigidity

/-!
# The finite equality case for a rotating fitted cone

The area, the two components of the connection and the matter contractions are evaluated
in the adapted frame. The proofs pass through the coordinate rectangle, then descend to
the full sphere by identifying the tangent projections at any two representatives of
one direction. At the minimal energy the metric is round in the normalized foliation
and the entire constrained data set is radial.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.ShearedComplete
open NullPenrose.Characteristic.RotRay NullPenrose.AdaptedFrame

/-- A vanishing tangent projection is independent of the choice of adapted basis. -/
lemma projection_zero {U : Fin 2 → V3} {n v : V3} (F : Frame (U 0) (U 1) n)
    (hz : project U v = 0) {w : V3} (hw : w ⬝ᵥ n = 0) : v ⬝ᵥ w = 0 := by
  have h := F.decomp v
  have h0 : v ⬝ᵥ U 0 = 0 := congrFun hz 0
  have h1 : v ⬝ᵥ U 1 = 0 := congrFun hz 1
  rw [h0, h1] at h
  rw [h]
  simp [smul_dotProduct, dotProduct_comm n w, hw]

lemma Represents.scaled {U : Fin 2 → V3} {n : V3} {C : Endo} {r : ℝ}
    (h : Represents U n C !![r, 0; 0, r]) (F : Frame (U 0) (U 1) n)
    (v : V3) {w : V3} (hw : w ⬝ᵥ n = 0) : C v ⬝ᵥ w = r * (v ⬝ᵥ w) := by
  have h0 := h.components F v 0
  have h1 := h.components F v 1
  simp [adj] at h0 h1
  rw [F.decomp w, hw]
  simp only [zero_smul, add_zero, dotProduct_add, dotProduct_smul, smul_eq_mul, h0, h1]
  ring

/-- One-sided continuity of the energy flux. The value on the graph belongs to
the incident branch. This condition is only used to strengthen almost-everywhere
vanishing of the measurable energy to a pointwise conclusion. -/
structure Fields.ContinuousEnergy (F : Fields) (G : GraphCoframe) : Prop where
  inner : ContinuousOn (Function.uncurry F.e)
    {p | p.2 ⬝ᵥ p.2 = 1 ∧ p.1 ∈ Icc 0 (G.T p.2)}
  outer : ContinuousOn (Function.uncurry F.e)
    {p | p.2 ⬝ᵥ p.2 = 1 ∧ G.T p.2 < p.1}

namespace FittedMomentumCone

variable (K : FittedMomentumCone)

lemma ri_all (heq : K.Estar2 = K.aC) (ω : ℝ × ℝ) : (K.ray ω).X.r 0 = K.aC := by
  obtain ⟨ω', hω', hn⟩ := exists_skyDomain_nVec (nVec_dot_self ω.1 ω.2)
  have h1 := K.realize ω' 0 ⟨le_rfl, (K.ray ω').X.hT.le⟩
  have h2 := K.realize ω 0 ⟨le_rfl, (K.ray ω).X.hT.le⟩
  have hR : (K.ray ω').X.r 0 = (K.ray ω').X.u :=
    (K.ri_eq heq hω').trans (K.delay_eq heq _).symm
  rw [frame_round _ hR le_rfl, zero_add, K.delay_eq heq] at h1
  have hh : adj (frame (K.ray ω) 0) = !![K.aC, 0; 0, K.aC] := by
    ext i j
    have hi : K.Uhat ω i ⬝ᵥ nVec ω'.1 ω'.2 = 0 := by rw [hn]; exact ehat_tan _ _ _ _
    have h := h1.scaled (hat_frame K.b _ _) (K.Uhat ω j) hi
    rw [hn] at h
    rw [← h2.entries]
    refine h.trans ?_
    fin_cases i <;> fin_cases j <;> simp [GraphCoframe.Uhat, ehat_dot]
  have hd := congrArg Matrix.det hh
  have h0 : (K.ray ω).X.r 0 ^ 2 = K.aC ^ 2 := by
    rw [(K.ray ω).X.r_sq le_rfl, ← Dt_eq, ← frame_det]
    simp [adj, Matrix.det_fin_two] at hd ⊢
    linarith
  have ha : 0 < K.aC := (K.rigidity heq).1 ▸ K.ha
  nlinarith [(K.ray ω).X.r_pos le_rfl]

lemma initial_eq (heq : K.Estar2 = K.aC) (ω : ℝ × ℝ) :
    (K.ray ω).X.r 0 = (K.ray ω).X.u := (K.ri_all heq ω).trans (K.delay_eq heq _).symm

lemma w_all (heq : K.Estar2 = K.aC) (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    K.fields.w K.toGraphCoframe ω s = 0 := by
  obtain ⟨ω', hω', hn⟩ := exists_skyDomain_nVec (nVec_dot_self ω.1 ω.2)
  have hz := K.w_zero heq hω' hs
  have hT : (K.ray ω').X.T = (K.ray ω).X.T := by rw [K.graph, K.graph, hn]
  simp only [Fields.w, Fields.angular, Fields.outer, hT, hn] at hz ⊢
  ext i
  have hi : K.Uhat ω i ⬝ᵥ nVec ω'.1 ω'.2 = 0 := by rw [hn]; exact ehat_tan _ _ _ _
  by_cases h : s ≤ (K.ray ω).X.T
  · rw [ite_eq_left h] at hz ⊢
    exact projection_zero (hat_frame K.b _ _) hz hi
  · rw [ite_eq_right h] at hz ⊢
    exact projection_zero (hat_frame K.b _ _) hz hi

lemma current_zero (heq : K.Estar2 = K.aC) (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    K.fields.j K.toGraphCoframe ω s = 0 := by
  have h := (K.data.cone ω s hs).2
  rw [Optical.density (K.initial_eq heq ω) hs, mul_zero, zero_mul] at h
  refine zero_of_P_sq (K.ray ω) _ hs ?_
  rw [P_norm hs]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h

lemma energy_zero_rays (heq : K.Estar2 = K.aC)
    (hc : K.fields.ContinuousEnergy K.toGraphCoframe) :
    ∀ᵐ ω ∂skyProb, ∀ s, 0 ≤ s → K.fields.energy ω s = 0 := by
  filter_upwards [K.energy_zero_ae heq] with ω hω
  let f (t : ℝ) := (t, nVec ω.1 ω.2)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hT := (K.ray ω).X.hT
  intro s hs
  rcases le_or_gt s (K.ray ω).X.T with ht | ht
  · have hi : ContinuousOn (K.fields.energy ω) (Icc 0 (K.ray ω).X.T) := by
      refine hc.inner.comp hf.continuousOn ?_
      intro t ht
      exact ⟨nVec_dot_self _ _, K.graph ω ▸ ht⟩
    exact vanishes_Icc hT hi hω ⟨hs, ht⟩
  · have hi : ContinuousOn (K.fields.energy ω) (Ioi (K.ray ω).X.T) := by
      refine hc.outer.comp hf.continuousOn ?_
      intro t ht
      exact ⟨nVec_dot_self _ _, K.graph ω ▸ ht⟩
    exact vanishes_Ioi hT.le hi hω ht

theorem energy_zero (heq : K.Estar2 = K.aC)
    (hc : K.fields.ContinuousEnergy K.toGraphCoframe)
    {x : V3} (hx : x ⬝ᵥ x = 1) {s : ℝ} (hs : 0 ≤ s) : K.fields.e s x = 0 := by
  obtain ⟨ω, hω, rfl⟩ := exists_skyDomain_nVec hx
  have ha := K.energy_zero_rays heq hc
  have hf (t : (ℝ × ℝ) → ℝ) (ht : Continuous t) :
      Continuous fun p : ℝ × ℝ => (t p, nVec p.1 p.2) :=
    ht.prodMk continuous_nVec
  rcases le_or_gt s (K.ray ω).X.T with h | h
  · have ht : Continuous (K.clamp s) :=
      K.clamp_continuous.comp (continuous_const.prodMk continuous_id)
    have hi : Continuous fun p => K.fields.energy p (K.clamp s p) := by
      refine hc.inner.comp_continuous (hf _ ht) ?_
      intro p
      exact ⟨nVec_dot_self _ _, K.graph p ▸ K.clamp_mem s p⟩
    have hz := eqOn_skyDomain_of_ae hi.continuousOn
      (ha.mono fun p hp => hp _ (K.clamp_mem s p).1) ω hω
    rw [K.clamp_eq s ω ⟨hs, h⟩] at hz
    exact hz
  · let t (p : ℝ × ℝ) := (K.ray p).X.T + (s - (K.ray ω).X.T)
    have ht : Continuous t := K.T_continuous.add continuous_const
    have hm (p : ℝ × ℝ) : (K.ray p).X.T < t p := lt_add_of_pos_right _ (sub_pos.mpr h)
    have hi : Continuous fun p => K.fields.energy p (t p) := by
      refine hc.outer.comp_continuous (hf _ ht) ?_
      intro p
      exact ⟨nVec_dot_self _ _, K.graph p ▸ hm p⟩
    have hz := eqOn_skyDomain_of_ae hi.continuousOn
      (ha.mono fun p hp => hp _ ((K.ray p).X.hT.trans (hm p)).le) ω hω
    rw [show t ω = s by unfold t; ring] at hz
    exact hz

/-- The round affine foliation, zero impact, zero initial pressure, and vanishing
connection and stress contractions. These are the data entering the comparison
before reconstruction of the transverse expansion. -/
structure Radial : Prop where
  scale : K.a = K.aC
  shift : K.ζ = 0
  impact : ∀ x : V3, x ⬝ᵥ x = 1 → K.b x = 0
  pressure : ∀ x : V3, x ⬝ᵥ x = 1 → K.p x = 0
  delay : ∀ ω, (K.ray ω).X.u = K.aC
  coframe : ∀ ω s, 0 ≤ s → frame (K.ray ω) s = !![s + K.aC, 0; 0, s + K.aC]
  density : ∀ ω s, 0 ≤ s → (K.ray ω).X.j s = 0
  connection : ∀ ω s, 0 ≤ s → K.fields.w K.toGraphCoframe ω s = 0
  current : ∀ ω s, 0 ≤ s → K.fields.j K.toGraphCoframe ω s = 0
  energy : ∀ x : V3, x ⬝ᵥ x = 1 → ∀ s, 0 ≤ s → K.fields.e s x = 0

/-- The entire one-break optical datum is radial at equality. -/
theorem radial_of_eq_of_energy (heq : K.Estar2 = K.aC)
    (hz : ∀ x : V3, x ⬝ᵥ x = 1 → ∀ s, 0 ≤ s → K.fields.e s x = 0) : K.Radial where
  scale := (K.rigidity heq).1
  shift := (K.rigidity heq).2
  impact _ := K.b_zero heq
  pressure _ := K.p_zero heq
  delay := K.delay_eq heq
  coframe ω s hs := by rw [frame_round _ (K.initial_eq heq ω) hs, K.delay_eq heq]
  density ω _ := Optical.density (K.initial_eq heq ω)
  connection ω _ := K.w_all heq ω
  current ω _ := K.current_zero heq ω
  energy := hz

theorem radial_of_eq (hc : K.fields.ContinuousEnergy K.toGraphCoframe)
    (heq : K.Estar2 = K.aC) : K.Radial :=
  K.radial_of_eq_of_energy heq fun _ hx _ => K.energy_zero heq hc hx

theorem eq_of_radial (hr : K.Radial) : K.Estar2 = K.aC := by
  have hp (ω : ℝ × ℝ) : K.p0 ω = 0 := hr.pressure _ (nVec_dot_self _ _)
  have hf (ω : ℝ × ℝ) : K.Cflat ω = 0 := by
    have he (s : ℝ) (hs : 0 ≤ s) : K.fields.energy ω s = 0 :=
      hr.energy _ (nVec_dot_self _ _) _ hs
    unfold Cflat Fields.flatRay
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    have hs' := le_of_lt hs
    simp [flat, hr.connection _ _ hs', he s hs', P]
  simp [Estar2, hp, hf, hr.delay]

theorem equality_iff_radial (hc : K.fields.ContinuousEnergy K.toGraphCoframe) :
    K.Estar2 = K.aC ↔ K.Radial :=
  ⟨K.radial_of_eq hc, K.eq_of_radial⟩

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
