module

public import NullPenrose.Uniformization.ClassicalDiffeomorphism

/-!
# Component form of the non-zonal uniformization theorem

Both the input and the output estimates can be stated without bundled
Banach spaces. The same component bounds determine a fixed neighborhood
for uniqueness. We use radial extensions for comparing the displacement
fields so the ambient derivative at a unit vector kills that vector.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

open MeasureTheory Filter Topology Function Matrix
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK GeometricPullback

/-- Both the uniform and the Hölder bound in chord distance. -/
def Bound (r : ℝ) (f : Sph → ℝ) : Prop :=
  (∀ x, ‖f x‖ ≤ r) ∧ HolderHalf f r

/-- Scalar measures of the deviation from the round metric. -/
def close (B : ℝ → (Sph → ℝ) → Prop) (r : ℝ) (h : Sph → End3) : Prop :=
  ∀ i j, B r (fun x => h x (basis j) i - project (pt x) (basis j) i)

/-- The comparison class for the componentwise uniqueness statement. -/
def Fits (B : ℝ → (Sph → ℝ) → Prop) (r : ℝ) (h : Sph → End3) (a : Sph → ℝ) (Y : V3 → V3) : Prop :=
  B r a ∧
  (∀ x, ContDiffAt ℝ 1 Y (pt x) ∧ pt x ⬝ᵥ Y (pt x) = 0 ∧ fderiv ℝ Y (pt x) (pt x) = 0) ∧
  (∀ i, B r (fun x => Y (pt x) i)) ∧
  (∀ i j, B r (fun x => fderiv ℝ Y (pt x) (basis j) i)) ∧
  Gauge (Y ∘ pt) ∧
  ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
    h x u ⬝ᵥ v = Real.exp (2 * a x) *
      (fderiv ℝ (move Y) (pt x) u ⬝ᵥ fderiv ℝ (move Y) (pt x) v)

section Conversion

variable {α : Exponent} [S : FunctionScale α] {B : ℝ → (Sph → ℝ) → Prop} {K : ℝ}
  (up : ∀ {r : ℝ} {v : Scalar}, ‖v‖ ≤ r → B r v)
  (down : ∀ {r : ℝ} {f : Sph → ℝ}, 0 ≤ r → B r f → InBall (K * r) f)

include down in
theorem close_encode {r : ℝ} {h : Sph → End3} (hK : 0 < K) (hr : 0 ≤ r) (hb : close B r h) :
    ∃ ht : IsTensor h, ‖entries h ht - round‖ ≤ K * r := by
  have ht : IsTensor h := by
    intro i j
    have he : Regular (fun x => h x (basis j) i - project (pt x) (basis j) i) :=
      (down hr (hb i j)).regular
    simpa using he.add (project_holder i j)
  refine ⟨ht, (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K*r)).mpr ?_⟩
  rintro ⟨j,i⟩
  apply InBall.norm_le
  apply down hr
  have hq (x : Sph) : (entries h ht - round) (j,i) x =
      h x (basis j) i - project (pt x) (basis j) i := by
    rw [Pi.sub_apply, Scalar.sub_apply, ← mat_basis, ← mat_basis, mat_entries, mat_round]
  change B r (fun x => (entries h ht - round) (j,i) x)
  simp_rw [hq]
  exact hb i j

include up in
lemma encoded_fits {r : ℝ} {h : Sph → End3} {ht : IsTensor h}
    {e : E} (he : Uniformizes (entries h ht) e) (hb : ‖e‖ ≤ r) :
    Fits B r h e.1 (field e) := by
  have hj : IsJet e.2.val := e.2.property
  have hn : ‖e.2.val‖ ≤ r := (norm_snd_le e).trans hb
  refine ⟨up ((norm_fst_le e).trans hb),
    fun x => ⟨(field_regular e).c1 x, (field_regular e).tan x, ?_⟩,
    fun i => ?_, fun i j => ?_, field_gauge e, fun x u v hu hv => ?_⟩
  · rw [field_der, hj.normal]
  · have hi := (norm_le_pi_norm e.2.val.1 i).trans ((norm_fst_le _).trans hn)
    simp_rw [field, extension_pt]
    exact up hi
  · have hi := (norm_le_pi_norm e.2.val.2 (j,i)).trans ((norm_snd_le _).trans hn)
    simp_rw [field_der, mat_basis]
    exact up hi
  · have heq := he x u v hu hv
    rw [mat_entries] at heq
    exact heq

include down in
lemma Fits.encode {r : ℝ} {h : Sph → End3} (ht : IsTensor h) (hK : 0 < K)
    {a : Sph → ℝ} {Y : V3 → V3} (hY : Fits B r h a Y) (hr : 0 ≤ r) :
    ∃ e : E, Uniformizes (entries h ht) e ∧ ‖e‖ ≤ K * r ∧
      a = e.1 ∧ ∀ x, Y (pt x) = field e (pt x) := by
  obtain ⟨ha, hc, hv, hd, hg, he⟩ := hY
  let b := Scalar.ofRegular a (down hr ha).regular
  have hy : Field Y := by
    refine ⟨fun x => (hc x).1, fun i => (down hr (hv i)).regular, fun u i => ?_, fun x => (hc x).2.1⟩
    have hi : (fun x => fderiv ℝ Y (pt x) u i) =
        fun x => ∑ j, fderiv ℝ Y (pt x) (basis j) i * u j :=
      funext fun x => (component_sum _ _ _).symm
    rw [hi]
    exact holder_sum _ fun j => holder_mul (down hr (hd i j)).regular (holder_const _)
  let c := bundle hy hg
  let e : E := (b, c)
  refine ⟨e, bundle_equation ht hy hg he, ?_, rfl, fun x => ?_⟩
  · have hb : ‖b‖ ≤ K * r := (down hr ha).norm_le
    have hv' : ‖c.val.1‖ ≤ K * r := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K*r)).mpr
      (fun i => (down hr (hv i)).norm_le)
    have hd' : ‖c.val.2‖ ≤ K * r := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K*r)).mpr
      rintro ⟨j, i⟩
      apply InBall.norm_le
      apply down hr
      have hq (x : Sph) : c.val.2 (j,i) x = fderiv ℝ Y (pt x) (basis j) i := by
        rw [← mat_basis]
        change mat (pack hy).2 x (basis j) i = _
        rw [pack_mat, angular, ContinuousLinearMap.comp_apply, project_apply,
          map_sub, map_smul, (hc x).2.2, smul_zero, sub_zero]
      change B r (fun x => c.val.2 (j,i) x)
      simp_rw [hq]
      exact hd i j
    change ‖(b,c)‖ ≤ _
    rw [Prod.norm_def]
    have hcv : ‖c‖ = ‖c.val‖ := rfl
    rw [hcv, Prod.norm_def]
    exact max_le hb (max_le hv' hd')
  · rw [field, extension_pt]
    rfl

end Conversion

/-- Non-zonal local uniformization stated using only componentwise
bounds and the tangent-plane pullback law, with local uniqueness. -/
theorem lemma13_classical (α : Exponent) (k : ℕ) :
    ∃ ε > 0, ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < ε →
      ∀ h : Sph → End3, (∀ x, h x (pt x) = 0) →
      (∀ x u v, h x u ⬝ᵥ v = h x v ⬝ᵥ u) → close (Classic α k) r h →
      ∃ a : Sph → ℝ, ∃ Y : V3 → V3,
        Fits (Classic α k) (C * r) h a Y ∧ Fits (Classic α k) δ h a Y ∧
        (∀ x, ContDiffAt ℝ (k+1 : ℕ) (move Y) (pt x)) ∧
        (∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ (k+1 : ℕ) G ∧
          (∀ x, pt (φ x) = move Y (pt x)) ∧ ∀ x, pt (φ.symm x) = G (pt x)) ∧
        (∀ x u v, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⨯₃ v = pt x →
          0 < triple (fderiv ℝ (move Y) (pt x) u) (fderiv ℝ (move Y) (pt x) v) (move Y (pt x))) ∧
        ∀ b Z, Fits (Classic α k) δ h b Z → b = a ∧ ∀ x, Z (pt x) = Y (pt x) := by
  let s := classicalScale α k
  let K := (2:ℝ) ^ (k+1)
  have hK : 0 < K := by unfold K; positivity
  have up : ∀ {r : ℝ} {v : Scalar}, ‖v‖ ≤ r → Classic α k r v :=
    fun h => Classic.of_norm h
  have down : ∀ {r : ℝ} {f : Sph → ℝ}, 0 ≤ r → Classic α k r f → InBall (K * r) f :=
    fun hr h => h.ball hr
  obtain ⟨ε, hε, C, hC, U, hU, h⟩ := inverse_near_round
  have hn : ∀ᶠ e in 𝓝 (0 : E), e ∈ U ∧ PositiveDiffeo (changeSky e) (k+1 : ℕ) :=
    (eventually_mem_set.mpr hU).and (eventually_classic up)
  obtain ⟨D, hD, hnear⟩ := Metric.eventually_nhds_iff.mp hn
  have hδ : 0 < D / (K+1) := by positivity
  have hC' : 0 < K * C + 1 := by positivity
  refine ⟨min (ε / K) (D / (K+1) / (K*C+1)), lt_min (by positivity) (div_pos hδ hC'), K*C+1, hC',
    D / (K+1), hδ, fun r hr hr' A hn hs hb => ?_⟩
  obtain ⟨ht, hb'⟩ := close_encode down hK hr hb
  have hc : Covariant (entries A ht) :=
    ⟨fun x => by rw [mat_entries, hn], fun x u v => by rw [mat_entries, hs]⟩
  have ha := hb'.trans_lt ((lt_div_iff₀' hK).mp (lt_min_iff.mp hr').1)
  obtain ⟨e, _, hp, he, hu⟩ := h _ hc ha
  have he' : ‖e‖ ≤ (K*C+1)*r := by
    exact he.trans ((mul_le_mul_of_nonneg_left hb' hC).trans (by linarith))
  have hsmall := he'.trans_lt ((lt_div_iff₀' hC').mp (lt_min_iff.mp hr').2)
  have heD : (K + 1) * (D / (K + 1)) = D := by field_simp
  have htD : K * (D / (K + 1)) < D := by linarith
  have hKD : D / (K + 1) < D := by nlinarith [mul_pos hK hδ]
  have hd := (hnear (y := e) (by rw [dist_zero_right]; linarith)).2
  refine ⟨e.1, field e, encoded_fits up hp he', encoded_fits up hp hsmall.le, hd.smooth,
    hd.inverse, fun x u v h₁ h₂ h₃ h₄ => hd.positive x u v ⟨h₁,h₂,h₃,h₄⟩, fun b Z hZ => ?_⟩
  obtain ⟨d, hd, hd', h₁, h₂⟩ := Fits.encode down ht hK hZ hδ.le
  have heq := hu d (hnear (by rw [dist_zero_right]; linarith)).1 hd
  subst d
  exact ⟨h₁, h₂⟩

lemma Bound.classic_eq : Classic halfExponent 0 = Bound := by
  funext r f
  rw [Classic, HolderPower.half_iff]
  rfl

/-- Non-zonal local uniformization stated using only componentwise
bounds and the tangent-plane pullback law, with local uniqueness. -/
theorem public_inverse :
    ∃ ε > 0, ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → r < ε →
      ∀ h : Sph → End3, (∀ x, h x (pt x) = 0) →
      (∀ x u v, h x u ⬝ᵥ v = h x v ⬝ᵥ u) → close Bound r h →
      ∃ a : Sph → ℝ, ∃ Y : V3 → V3,
        Fits Bound (C * r) h a Y ∧ Fits Bound δ h a Y ∧
        (∀ x, ContDiffAt ℝ 1 (move Y) (pt x)) ∧
        (∃ φ : Sph ≃ₜ Sph, ∃ G : V3 → V3, ContDiff ℝ 1 G ∧
          (∀ x, pt (φ x) = move Y (pt x)) ∧ ∀ x, pt (φ.symm x) = G (pt x)) ∧
        (∀ x u v, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 → u ⨯₃ v = pt x →
          0 < triple (fderiv ℝ (move Y) (pt x) u) (fderiv ℝ (move Y) (pt x) v) (move Y (pt x))) ∧
        ∀ b Z, Fits Bound δ h b Z → b = a ∧ ∀ x, Z (pt x) = Y (pt x) := by
  have h := lemma13_classical halfExponent 0
  rw [Bound.classic_eq] at h
  simpa only [zero_add, Nat.cast_one] using h

lemma classic_rec (a : Exponent) (k : ℕ) :
    Classic a k = Nat.rec (motive := fun _ => ℝ → (Sph → ℝ) → Prop)
      (fun r f => (∀ x, ‖f x‖ ≤ r) ∧ ∀ x y, ‖f x - f y‖ ≤ r * ‖(x : Fit.E3) - y‖ ^ a.val)
      (fun _ B r f => B r f ∧ ContDiffOn ℝ 1 (Angular.extend f) {x | x ≠ 0} ∧
        ∀ i, B r (Angular.partialD f i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext r f
    simp only [Classic, ih]

end

end NullPenrose.Uniformization.Sky
