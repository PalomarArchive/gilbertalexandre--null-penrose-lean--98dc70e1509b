module

public import NullPenrose.Uniformization.SobolevScale
public import NullPenrose.Uniformization.SobolevNorm
public import NullPenrose.Uniformization.AlignedSky

/-!
# Near-round conformal uniformization in the Sobolev scale

A single graph bound controls the logarithmic radius, the displacement
and its first derivative. The latter two bounds are the second-order
Sobolev estimate in ambient components. The same estimates hold for the
actual change of angles and the weighted translations. Local uniqueness
uses the six integral orthogonality conditions on the displacement.
-/

@[expose] public section

set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Sobolev

noncomputable section

open MeasureTheory Filter Topology
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback

/-- A scalar bound in the first-order Sobolev graph. -/
def WBound (p : Index) (r : ℝ) (u : Sph → ℝ) : Prop :=
  ∃ f : SF, ∃ d : Derivatives p,
    (∀ x, f x = u x) ∧ LpGraph p (includeC p f) d ∧ ‖includeC p f‖ + ‖d‖ ≤ r

/-- A scalar and each first partial of its radial extension have the
stated first-order Sobolev bound. -/
def WBound2 (p : Index) (r : ℝ) (u : Sph → ℝ) : Prop :=
  WBound p r u ∧ ContDiffOn ℝ 1 (Angular.extend u) {x | x ≠ 0} ∧
    ∀ i, WBound p r (Angular.partialD u i)

lemma WBound.ball {p : Index} {r : ℝ} {u : Sph → ℝ} (h : WBound p r u) :
    @InBall (alpha p) (scale p) ((1 + 2 * morreyCost p) * r) u := by
  rw [@InBall.raw_iff (alpha p) _ _ (scale p)]
  obtain ⟨f, d, hf, hd, hb⟩ := h
  have hg := graph_iff_lp.mpr hd
  refine ⟨W1.ofGraph hg, hf, ?_⟩
  change ‖W1.ofGraph hg‖ ≤ _
  rw [W1.norm_def, W1.ofGraph_D, W1.ofGraph_sf]
  exact hg.norm_bound.trans (mul_le_mul_of_nonneg_left hb (graphCost_pos p).le)

lemma WBound.of_ball {p : Index} {r : ℝ} {u : Sph → ℝ}
    (h : @InBall (alpha p) (scale p) r u) : WBound p r u := by
  rw [@InBall.raw_iff (alpha p) _ _ (scale p)] at h
  obtain ⟨f, hf, hb⟩ := h
  change W1 p at f
  change ‖f‖ ≤ r at hb
  exact ⟨f.sf, f.D, hf, f.graph.lp, (add_le_add_left (norm_includeC_le p f.sf) _).trans hb⟩

lemma WBound.of_norm {p : Index} {r : ℝ} {u : @Scalar (alpha p) (scale p)}
    (h : ‖u‖ ≤ r) : WBound p r u := by
  let s := scale p
  exact WBound.of_ball (InBall.of_norm h)

lemma WBound.mono {p : Index} {r t : ℝ} {u : Sph → ℝ}
    (hu : WBound p r u) (h : r ≤ t) : WBound p t u := by
  obtain ⟨f, d, hf, hd, h'⟩ := hu
  exact ⟨f, d, hf, hd, h'.trans h⟩

lemma WBound.holder {p : Index} {r : ℝ} {u : Sph → ℝ}
    (hu : WBound p r u) : HolderPower (alpha p) u (morreyCost p * r) := by
  obtain ⟨f, d, hf, hd, h⟩ := hu
  rw [← funext hf]
  have hb := (le_add_of_nonneg_left (norm_nonneg (includeC p f))).trans h
  exact fun x y => ((graph_iff_lp.mpr hd).holder x y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (morreyCost_pos p).le)
      (by positivity))

lemma field_bound {p : Index} {r : ℝ} {e : @Sky.E (alpha p) (scale p)}
    (he : ‖e‖ ≤ r) (i : Fin 3) :
    WBound2 p r (fun x => @field (alpha p) (scale p) e (pt x) i) := by
  let s := scale p
  have hn : ‖e.2.val‖ ≤ r := (norm_snd_le e).trans he
  refine ⟨?_, field_c1_radial e i, fun j => ?_⟩
  · simp_rw [field, extension_pt]
    exact WBound.of_norm ((norm_le_pi_norm e.2.val.1 i).trans ((norm_fst_le _).trans hn))
  · rw [funext (partial_field e i j)]
    simp_rw [field_der, mat_basis]
    exact WBound.of_norm ((norm_le_pi_norm e.2.val.2 (j,i)).trans ((norm_snd_le _).trans hn))

lemma angle_bound {p : Index} {r : ℝ} {e : @Sky.E (alpha p) (scale p)}
    (he : @Aligned (alpha p) (scale p) e r) (i : Fin 3) :
    WBound2 p r (fun x => @changeSky (alpha p) (scale p) e (pt x) i - pt x i) := by
  let s := scale p
  have h : (fun x => changeSky e (pt x) i - pt x i) =
      ((directionMap e - direction) i : Sph → ℝ) := funext fun x => (direction_delta e x i).symm
  rw [h]
  obtain ⟨hc, hd⟩ := angle_jet e i
  refine ⟨WBound.of_norm ((norm_le_pi_norm _ i).trans he.2.1), hc, fun j => ?_⟩
  rw [hd]
  exact WBound.of_norm ((norm_le_pi_norm _ (j,i)).trans he.2.2.1)

/-- The first-order Sobolev branch of Lemma 13 for arbitrary
non-zonal perturbations and every real `p>2`. -/
theorem lemma13_sobolev (p : Index) :
    ∃ ε > 0, ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < ε →
      ∀ h : Sph → End3, (∀ x, h x (pt x) = 0) →
      (∀ x u v, h x u ⬝ᵥ v = h x v ⬝ᵥ u) → close (WBound p) r h →
      ∃ a : Sph → ℝ, ∃ Y : V3 → V3,
        Fits (WBound p) (C * r) h a Y ∧ Fits (WBound p) δ h a Y ∧
        PositiveDiffeo (move Y) ∧
        (∀ i, WBound2 p (C * r) (fun x => Y (pt x) i)) ∧
        WBound p (C * r) (fun x => Real.exp (a x) - 1) ∧
        (∀ i, WBound2 p (C * r) (fun x => move Y (pt x) i - pt x i)) ∧
        (∀ i, WBound p (C * r) (fun x => Real.exp (a x) * move Y (pt x) i - pt x i)) ∧
        ∀ b Z, Fits (WBound p) δ h b Z → b = a ∧ ∀ x, Z (pt x) = Y (pt x) := by
  let s := scale p
  have up : ∀ {r : ℝ} {u : Scalar}, ‖u‖ ≤ r → WBound p r u := fun h => WBound.of_norm h
  let A := 1 + 2 * morreyCost p
  have hA : 0 < A := graphCost_pos p
  have down : ∀ {r : ℝ} {u : Sph → ℝ}, 0 ≤ r → WBound p r u → InBall (A * r) u :=
    fun _ h => h.ball
  obtain ⟨ε, hε, C, hC, U, hU, h⟩ := inverse_near_round
  obtain ⟨L, hL, hl⟩ := alignment_estimate
  have hn : ∀ᶠ e in 𝓝 (0 : E), e ∈ U ∧ PositiveDiffeo (changeSky e) ∧ Aligned e (L * ‖e‖) :=
    (eventually_mem_set.mpr hU).and (eventually_diffeo.and hl)
  obtain ⟨D, hD, hd⟩ := Metric.eventually_nhds_iff.mp hn
  let δ := D / (A + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have heD : (A + 1) * δ = D := by unfold δ; field_simp
  have hAD : A * δ < D := by linarith
  have hD' : δ < D := by nlinarith
  let K := C * A + L * (C * A) + 1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min (ε / A) (δ / K), by positivity, K, hK, δ, hδ,
    fun r hr hr' H h₀ hs hb => ?_⟩
  obtain ⟨ht, hb'⟩ := close_encode down hA hr hb
  have hc : Covariant (entries H ht) :=
    ⟨fun x => by rw [mat_entries, h₀], fun x u v => by rw [mat_entries, hs]⟩
  obtain ⟨e, _, hp, he, hu⟩ := h _ hc (hb'.trans_lt ((lt_div_iff₀' hA).mp (lt_min_iff.mp hr').1))
  have he₁ := he.trans (mul_le_mul_of_nonneg_left hb' hC)
  rw [← mul_assoc] at he₁
  have he' : ‖e‖ ≤ K*r :=
    he₁.trans (mul_le_mul_of_nonneg_right (by unfold K; have := mul_nonneg hL (mul_nonneg hC hA.le); linarith) hr)
  have hsmall := he'.trans_lt ((lt_div_iff₀' hK).mp (lt_min_iff.mp hr').2)
  have hd' := (hd (y := e) (by rw [dist_zero_right]; linarith)).2
  have ha : Aligned e (K*r) := hd'.2.mono
    ((mul_le_mul_of_nonneg_left he₁ hL).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold K; have := mul_nonneg hC hA.le; linarith) hr))
  refine ⟨e.1, field e, encoded_fits up hp he', encoded_fits up hp ?_, hd'.1,
    field_bound he', ?_, angle_bound ha, fun i => ?_, fun b Z hZ => ?_⟩
  · linarith
  · have hv := up ha.1
    change WBound p (K*r) (fun x => (radius e - 1) x) at hv
    simp only [Scalar.sub_apply, radius_apply, Scalar.one_apply] at hv
    exact hv
  · have hv := up ((norm_le_pi_norm _ i).trans ha.2.2.2)
    change WBound p (K*r) (fun x => (spatial e - direction) i x) at hv
    simp only [Pi.sub_apply, Scalar.sub_apply, spatial_apply, direction_apply] at hv
    exact hv
  · obtain ⟨d, h₁, h₂, h₃, h₄⟩ := Fits.encode down ht hA hZ (by positivity)
    have heq := hu d (hd (by rw [dist_zero_right]; linarith)).1 h₁
    subst d
    exact ⟨h₃, h₄⟩

end

end NullPenrose.Uniformization.Sobolev
