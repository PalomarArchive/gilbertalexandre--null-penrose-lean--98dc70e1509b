module

public import NullPenrose.ShearedComplete.D3Homotopy

/-!
# Compactness on every bounded strictly subcritical parameter range

The pointwise bounds are taken before applying the spherical Hodge operator.
No derivative bound is needed on the input fields.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set
open scoped ContDiff

open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional
open NullPenrose.SphereGreenOperator NullPenrose.Matrix2x2
open Function

noncomputable section

set_option maxHeartbeats 600000

variable {K : Set (ℝ × Arg)} {z : State} {t : ℝ}

def inside (K : Set (ℝ × Arg)) (z : State) := ∀ x, (z.1,Window.arg z x) ∈ K

theorem inside.admissible {θ : Voltage} (h : inside K z) (hK : K ⊆ localDomain θ) :
    z ∈ admissible θ :=
  fun x => hK (h x)

theorem field_bound {θ : Voltage} {Q : ℝ → Arg → ℝ} (P : Field θ Q)
    (hK : IsCompact K) (hs : K ⊆ localDomain θ)
    (hc : ∀ a p, Sub θ a (impact p) → ContinuousAt Q.uncurry (a,p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, inside K z → ‖P.op z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := Q.uncurry)
    (fun w hw => (hc _ _ (hs hw)).continuousWithinAt)
  refine ⟨max C 0,le_max_right _ _,fun z hz =>
    (ContinuousMap.norm_le _ (le_max_right _ _)).mpr fun x => ?_⟩
  rw [P.eq z (hz.admissible hs)]
  exact (hC _ (hz x)).trans (le_max_left _ _)

variable (S : SkyInput)

private theorem data_bound (hK : IsCompact K) (hs : K ⊆ localDomain uncharged) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, inside K z → |z.1| ≤ C ∧ ‖intercept z‖ ≤ C ∧
      ‖scaleLength z‖ ≤ C ∧ ‖invLength z‖ ≤ C ∧
      ‖term S.atlas Probe.trace z‖ ≤ C ∧ ‖term S.atlas Probe.twist z‖ ≤ C := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hc {a p} (h : Sub uncharged a (impact p)) :
      ContinuousAt (fun w : ℝ × Arg => c uncharged w.1 (impact w.2)) (a,p) :=
    (h.smooth_c.comp (g := fun x : ℝ × ℝ => c uncharged x.1 x.2)
      (f := fun x : ℝ × Arg => (x.1,impact x.2)) (a,p) (contDiffAt_fst.prodMk
      (smooth_impact.contDiffAt.comp (a,p) contDiffAt_snd))).continuousAt
  have hl {a p} (h : Sub uncharged a (impact p)) :
      ContinuousAt (fun w : ℝ × Arg => Lker uncharged w.1 (impact w.2)) (a,p) :=
    (h.smooth_L.comp (g := fun x : ℝ × ℝ => Lker uncharged x.1 x.2)
      (f := fun x : ℝ × Arg => (x.1,impact x.2)) (a,p) (contDiffAt_fst.prodMk
      (smooth_impact.contDiffAt.comp (a,p) contDiffAt_snd))).continuousAt
  obtain ⟨b,_,hb⟩ := field_bound (delay uncharged).field hK hs (fun _ _ h => hc h)
  obtain ⟨d,_,hd⟩ := field_bound (length uncharged).field hK hs (fun _ _ h => hl h)
  obtain ⟨e,_,he⟩ := field_bound (inverse uncharged).field hK hs
    (fun _ _ h => continuousAt_const.div (hl h) h.L_pos.ne')
  obtain ⟨j,_,hj⟩ := field_bound (normalized Probe.trace S.atlas).field hK hs
    (fun _ _ h => (Probe.trace.joint_total S.atlas h).continuousAt)
  obtain ⟨k,_,hk⟩ := field_bound (normalized Probe.twist S.atlas).field hK hs
    (fun _ _ h => (Probe.twist.joint_total S.atlas h).continuousAt)
  let C := max 1 (max a (max b (max d (max e (max j k)))))
  refine ⟨C,one_pos.trans_le (le_max_left _ _),fun z hz => ?_⟩
  have hu : |z.1| ≤ a := (Real.norm_eq_abs _).symm.trans_le (ha _ (hz (skyPt (0,0))))
  exact ⟨hu.trans (by simp [C]),(hb _ hz).trans (by simp [C]),(hd _ hz).trans (by simp [C]),
    (he _ hz).trans (by simp [C]),(hj _ hz).trans (by simp [C]),(hk _ hz).trans (by simp [C])⟩

private theorem balance_bound {C D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (hz : z ∈ admissible uncharged) (hl : ‖scaleLength z‖ ≤ C) (hi : ‖invLength z‖ ≤ C)
    {q : SF} (hq : ‖q‖ ≤ D) : ‖balance z q‖ ≤ D / (1/C) * C + D := by
  have hv : 1/C ≤ avg (invLength z) := by
    apply le_avg_of_le
    intro x
    rw [invLength,(inverse uncharged).field.eq _ hz]
    apply one_div_le_one_div_of_le (hz x).L_pos
    have hx := ((scaleLength z).norm_coe_le_norm x).trans hl
    rw [scaleLength,(length uncharged).field.eq _ hz] at hx
    exact (Real.le_norm_self _).trans hx
  have he : |offset z q| ≤ D/(1/C) := by
    rw [offset,abs_div,abs_of_pos (avg_pos hz)]
    exact div_le_div₀ hD ((abs_avg_le q).trans hq) (by positivity) hv
  unfold balance
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul he hi (norm_nonneg _) (by positivity)) hq

private theorem interpolate_bound (ht : t ∈ Icc (0:ℝ) 1) :
    ‖interpolant S t‖ ≤ 3 * ‖initial S‖ := by
  let b := ContinuousMap.const Sph (mean S.u)
  have hb : ‖b‖ ≤ ‖initial S‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ =>
    (Real.norm_eq_abs _).trans_le (abs_avg_le (initial S))
  have h := norm_sub_le (initial S) b
  unfold interpolant
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  have hv := mul_le_of_le_one_left (norm_nonneg (initial S - b)) ht.2
  change ‖b‖ + t * ‖initial S - b‖ ≤ _
  linarith

/-- Relative compactness uniformly in homotopy time. -/
theorem compact_range (hK : IsCompact K) (hs : K ⊆ localDomain uncharged) :
    ∃ J : Set State, IsCompact J ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z, inside K z → hom S t z ∈ J := by
  obtain ⟨C,hC,h⟩ := data_bound S hK hs
  let D := 3 * ‖initial S‖ + C + C
  have hD : 0 ≤ D := by unfold D; positivity
  let B := 2 * (D/(1/C)*C + D)
  let A := 2 * C + |mean S.u|
  refine ⟨_,(isCompact_closedBall (0:ℝ) A).prod
    (hodgeOp_isCompact.isCompact_closure_image_closedBall B),fun t ht z hz => ?_⟩
  obtain ⟨ha,hc,hl,hi,hr,hg⟩ := h z hz
  constructor
  · change z.1 - avg (intercept z) + mean S.u ∈ Metric.closedBall 0 A
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans ?_) _)
    linarith [(abs_avg_le (intercept z)).trans hc]
  refine subset_closure ⟨source S t z,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,source,Prod.norm_def,
    norm_smul,norm_smul,Real.norm_two]
  have hbound {q : SF} (hq : ‖q‖ ≤ D) : 2 * ‖balance z q‖ ≤ B :=
    mul_le_mul_of_nonneg_left (balance_bound hC hD (hz.admissible hs) hl hi hq) (by norm_num)
  have time {q : SF} (hq : ‖q‖ ≤ C) : ‖t • q‖ ≤ C := by
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg q) ht.2).trans hq
  apply max_le
  · apply hbound
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (interpolate_bound S ht) hc)) (time hr))
  apply hbound
  exact (time hg).trans (le_add_of_nonneg_left (by positivity))

/-- Any closed scale interval in the positive half-line, together with a
strict uniform bound on squared impact divided by scale squared, gives the
compact subdomain estimate used in the degree argument. -/
theorem compact_subcritical {l A b : ℝ} (hl : 0 < l)
    (hb : 0 ≤ b) (hsub : b < 1 / peak uncharged) :
    ∃ J : Set State, IsCompact J ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z : State, z.1 ∈ Icc l A →
        (∀ x : Sph, ‖z.2 x‖^2 ≤ b * z.1^2) →
        z ∈ admissible uncharged ∧ hom S t z ∈ J := by
  let R := Real.sqrt (b*A^2)
  let V := WithLp.ofLp '' Metric.closedBall (0 : Fit.E3) R
  let K := (Icc l A ×ˢ S2 ×ˢ V) ∩
    {w : ℝ × Arg | impact w.2 ≤ b * w.1^2}
  have hK : IsCompact K := by
    have hV : IsCompact V := (isCompact_closedBall _ _).image (PiLp.continuous_ofLp 2 _)
    exact (isCompact_Icc.prod (isCompact_S2.prod hV)).inter_right
      (isClosed_le (smooth_impact.continuous.comp continuous_snd)
        (continuous_const.mul (continuous_fst.pow 2)))
  have hs : K ⊆ localDomain uncharged := by
    intro w hw
    have ha := hl.trans_le hw.1.1.1
    refine ⟨ha,dot_self_nonneg' _,hw.2.trans_lt ?_⟩
    simpa only [limit2,div_mul_eq_mul_div,one_mul] using
      mul_lt_mul_of_pos_right hsub (sq_pos_of_pos ha)
  obtain ⟨J,hJ,hy⟩ := compact_range S hK hs
  refine ⟨J,hJ,fun t ht z hz h => ?_⟩
  have hw : inside K z := by
    intro x
    have hx := (h x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hl.le.trans hz.1) hz.2 2) hb)
    have hV : WithLp.ofLp (z.2 x) ∈ V :=
      ⟨z.2 x,by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact Real.le_sqrt_of_sq_le hx,rfl⟩
    refine ⟨⟨hz,pt_dot_self x,hV⟩,?_⟩
    change WithLp.ofLp (z.2 x) ⬝ᵥ WithLp.ofLp (z.2 x) ≤ _
    rw [NullPenrose.Theorem12Fit.dot_ofLp]
    exact h x
  exact ⟨hw.admissible hs,hy _ ht _ hw⟩

end

end NullPenrose.ShearedFit.RN.BanachFit
