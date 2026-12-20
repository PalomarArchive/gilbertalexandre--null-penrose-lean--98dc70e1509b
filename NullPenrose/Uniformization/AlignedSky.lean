module

public import NullPenrose.Uniformization.ComponentUniformization

/-!
# Aligned uniformizing coordinates and translation weights

The metric increment controls the conformal radius `ρ`, the sky direction
`F`, its first tangential derivative and the four weights `ρ (1,F)` in
the same scalar norm. All quantities are evaluated on the original
sphere, so these estimates can be paired directly with distributions
in the dual space.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

open Filter Topology Function NormedSpace
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK
open SphericalExp GeometricPullback

section Model

variable {α : Exponent} [S : FunctionScale α]

/-- The limiting spatial translation weights. -/
def direction : V := fun i => Scalar.ofRegular _ (holder_coord i)

/-- The conformal factor `ρ = exp λ`. -/
def radius (e : E) : Scalar := exp e.1

/-- The new direction, with the original generator labels. -/
def directionMap (e : E) : V := skyExp (direction, valL e)

/-- The angular differential in projected ambient components. -/
def directionD (e : E) : M :=
  fun ij => moved jets.x jets.u jets.X jets.U e ij.2 ij

/-- The three weighted spatial translations. -/
def spatial (e : E) : V := fun i => radius e * directionMap e i

@[simp] lemma direction_apply (x : Sph) (i : Fin 3) : direction i x = pt x i := rfl

lemma radius_apply (e : E) (x : Sph) : radius e x = Real.exp (e.1 x) :=
  eval_exp (Scalar.atSky x) e.1

lemma direction_apply_map (e : E) (x : Sph) :
    value x (directionMap e) = changeSky e (pt x) := by
  rw [directionMap, value, eval_skyExp, skyExp_real, changeSky, move, field, extension_pt]
  rfl

lemma directionD_apply (e : E) (x : Sph) (j i : Fin 3) :
    directionD e (j,i) x = angular (changeSky e) x (basis j) i := by
  have h := sample_jet e x (j,i)
  have he := eval_d_skyExp (sample x (j,i)) jets.x (jets.X e) jets.u (jets.U e)
  rw [h.field, h.left, ← fderiv_move h.diff, sample_x, sample_u] at he
  exact congrFun he i

lemma spatial_apply (e : E) (x : Sph) (i : Fin 3) :
    spatial e i x = Real.exp (e.1 x) * changeSky e (pt x) i := by
  rw [spatial, Scalar.mul_apply, radius_apply, ← direction_apply_map]
  rfl

@[simp] lemma radius_zero : radius 0 = 1 := by simp [radius]
@[simp] lemma directionMap_zero : directionMap 0 = direction := by simp [directionMap]
@[simp] lemma directionD_zero : directionD 0 = round := by
  funext ij
  rw [directionD, moved_zero]
  rfl
@[simp] lemma spatial_zero : spatial 0 = direction := by
  funext i
  simp [spatial]

abbrev Translations := Scalar × V × M × V

def aligned (e : E) : Translations := (radius e, directionMap e, directionD e, spatial e)

@[simp] lemma aligned_zero : aligned 0 = (1, direction, round, direction) := by simp [aligned]

lemma smooth_radius {n : WithTop ℕ∞} : ContDiff ℝ n radius :=
  contDiff_expOp.comp contDiff_fst

lemma smooth_direction {n : WithTop ℕ∞} : ContDiff ℝ n directionMap :=
  contDiff_skyExp.comp (contDiff_const.prodMk valL.contDiff)

lemma smooth_directionD {n : WithTop ℕ∞} : ContDiff ℝ n directionD := by
  have hm := smooth_moved (n := n) jets.x jets.u jets.X jets.U
  refine contDiff_pi.mpr fun ij => ?_
  exact contDiff_apply ℝ _ ij |>.comp ((contDiff_apply ℝ _ ij.2).comp hm)

lemma smooth_spatial {n : WithTop ℕ∞} : ContDiff ℝ n spatial := by
  refine contDiff_pi.mpr fun i => ?_
  exact smooth_radius.mul ((contDiff_apply ℝ _ i).comp smooth_direction)

/-- Smoothness in the full norm, including one derivative of the
angular coordinate change. -/
theorem smooth_aligned {n : WithTop ℕ∞} : ContDiff ℝ n aligned :=
  smooth_radius.prodMk (smooth_direction.prodMk (smooth_directionD.prodMk smooth_spatial))

/-- All four estimates are simultaneous for a fixed scale. -/
def Aligned (e : E) (r : ℝ) : Prop :=
  ‖radius e - 1‖ ≤ r ∧ ‖directionMap e - direction‖ ≤ r ∧
  ‖directionD e - round‖ ≤ r ∧ ‖spatial e - direction‖ ≤ r

lemma aligned_iff (e : E) (r : ℝ) : Aligned e r ↔ ‖aligned e - aligned 0‖ ≤ r := by
  rw [aligned_zero, aligned]
  simp only [Aligned, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff]

theorem alignment_estimate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ e in 𝓝 (0 : E), Aligned e (C * ‖e‖) := by
  obtain ⟨C, U, hU, h⟩ := (smooth_aligned (n := 1)).contDiffAt
    (x := (0 : E)) |>.exists_lipschitzOnWith
  refine ⟨C, C.coe_nonneg, ?_⟩
  filter_upwards [hU] with e he
  rw [aligned_iff]
  simpa only [dist_eq_norm, sub_zero] using h.dist_le_mul e he 0 (mem_of_mem_nhds hU)

theorem aligned_inverse :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ A in 𝓝 round, Covariant A →
      ∃ e : E, Uniformizes A e ∧ PositiveDiffeo (changeSky e) ∧
        ‖e‖ ≤ K * ‖A - round‖ ∧ Aligned e (K * ‖A - round‖) := by
  obtain ⟨ε, hε, C, hC, U, hU, hinv⟩ := inverse_near_round
  obtain ⟨L, hL, hl⟩ := alignment_estimate
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (eventually_diffeo.and hl)
  let K := C + L * C + 1
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  filter_upwards [Metric.ball_mem_nhds round (lt_min hε (div_pos hδ hK))] with A hA ha
  rw [Metric.mem_ball, dist_eq_norm] at hA
  obtain ⟨e, _, he, hb, _⟩ := hinv A ha (lt_min_iff.mp hA).1
  have h₁ : ‖e‖ ≤ K * ‖A - round‖ := hb.trans
    (mul_le_mul_of_nonneg_right (by unfold K; nlinarith) (norm_nonneg _))
  have hn : dist e 0 < δ := by
    rw [dist_zero_right]
    exact h₁.trans_lt ((lt_div_iff₀' hK).mp (lt_min_iff.mp hA).2)
  refine ⟨e, he, (hd hn).1, h₁, ?_⟩
  rw [aligned_iff]
  refine ((aligned_iff _ _).mp (hd hn).2).trans ?_
  refine (mul_le_mul_of_nonneg_left hb hL).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold K; linarith) (norm_nonneg _)

lemma direction_delta (e : E) (x : Sph) (i : Fin 3) :
    (directionMap e - direction) i x = changeSky e (pt x) i - pt x i := by
  rw [← direction_apply_map]
  rfl

lemma directionD_delta (e : E) (x : Sph) (i j : Fin 3) :
    (directionD e - round) (j,i) x =
      angular (changeSky e) x (basis j) i - project (pt x) (basis j) i := by
  rw [Pi.sub_apply, Scalar.sub_apply, directionD_apply, ← mat_basis round, mat_round]

/-- Radial extension of a component of the angular displacement
`F − id`, as opposed to its exponential parameter. -/
lemma angle_extension (e : E) (i : Fin 3) :
    Angular.extend ((directionMap e - direction) i) =
      (coord i) ∘ (changeSky e - id) ∘ radial ∘ ofLpL := by
  funext p
  rw [Angular.extend, direction_delta]
  rfl

lemma angle_jet (e : E) (i : Fin 3) :
    ContDiffOn ℝ 1 (Angular.extend ((directionMap e - direction) i)) {p | p ≠ 0} ∧
      ∀ j, Angular.partialD ((directionMap e - direction) i) j = (((directionD e - round) (j,i)) : Sph → ℝ) := by
  constructor
  · rw [angle_extension]
    intro p hp
    have hc := (changeSky_C1 e (radE p)).sub contDiffAt_id
    have hr := (radial_smooth (v := ofLpL p) hp).comp p ofLpL.contDiff.contDiffAt
    exact ((coord i).contDiff.contDiffAt.comp p (hc.comp p hr)).contDiffWithinAt
  · intro j
    funext x
    have hc := ((changeSky_C1 e x).differentiableAt one_ne_zero).hasFDerivAt.sub (hasFDerivAt_id (pt x))
    have hr := ((radial_smooth (v := pt x) (sph_ne_zero x)).differentiableAt one_ne_zero).hasFDerivAt
    have h₁ : HasFDerivAt (changeSky e - id)
        (fderiv ℝ (changeSky e) (pt x) - ContinuousLinearMap.id ℝ V3) (radial (pt x)) := by
      rw [radial_pt]
      exact hc
    have h₂ := (coord i).hasFDerivAt.comp (x:Fit.E3)
      (h₁.comp (x:Fit.E3) (hr.comp (x:Fit.E3) ofLpL.hasFDerivAt))
    rw [Angular.partialD, angle_extension]
    erw [h₂.fderiv]
    rw [fderiv_radial_pt, directionD_delta]
    rfl

/-- Linear control of the actual nonlinear coordinate change through
one order beyond the input regularity. -/
theorem Aligned.direction_classic {k : ℕ} {e : E} {r : ℝ} (h : Aligned e r)
    (up : ∀ {v : Scalar}, ‖v‖ ≤ r → Classic α k r v) (i : Fin 3) :
    Classic α (k+1) r (fun x => changeSky e (pt x) i - pt x i) := by
  have he : (fun x => changeSky e (pt x) i - pt x i) =
      ((directionMap e - direction) i : Sph → ℝ) := funext fun x => (direction_delta e x i).symm
  rw [he, Classic]
  obtain ⟨hc, hd⟩ := angle_jet e i
  refine ⟨up ((norm_le_pi_norm _ i).trans h.2.1), hc, fun j => ?_⟩
  rw [hd]
  exact up ((norm_le_pi_norm _ (j,i)).trans h.2.2.1)

theorem Aligned.mono {e : E} {r t : ℝ} (h : Aligned e r) (hrt : r ≤ t) :
    Aligned e t :=
  (aligned_iff e t).mpr (((aligned_iff e r).mp h).trans hrt)

end Model

/-- The aligned choice in every classical norm. This controls both the
change of angles and the weighted translations at their actual
orders, uniformly for all nearby tensors. -/
theorem aligned_classical (α : Exponent) (k : ℕ) :
    ∃ ε > 0, ∃ C > 0, ∀ r : ℝ, 0 ≤ r → r < ε →
      ∀ h : Sph → End3, (∀ x, h x (pt x) = 0) →
      (∀ x u v, h x u ⬝ᵥ v = h x v ⬝ᵥ u) → close (Classic α k) r h →
      ∃ a : Sph → ℝ, ∃ Y : V3 → V3,
        Fits (Classic α k) (C * r) h a Y ∧ PositiveDiffeo (move Y) (k+1 : ℕ) ∧
        Classic α k (C * r) (fun x => Real.exp (a x) - 1) ∧
        (∀ i, Classic α (k+1) (C * r) (fun x => move Y (pt x) i - pt x i)) ∧
        ∀ i, Classic α k (C * r) (fun x => Real.exp (a x) * move Y (pt x) i - pt x i) := by
  let s := classicalScale α k
  let K := (2:ℝ) ^ (k+1)
  have hK : 0 < K := by unfold K; positivity
  have up : ∀ {r : ℝ} {v : Scalar}, ‖v‖ ≤ r → Classic α k r v :=
    fun h => Classic.of_norm h
  have down : ∀ {r : ℝ} {f : Sph → ℝ}, 0 ≤ r → Classic α k r f → InBall (K * r) f :=
    fun hr h => h.ball hr
  obtain ⟨C, hC, h⟩ := aligned_inverse
  obtain ⟨ε, hε, hinv⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (eventually_classic up)
  refine ⟨min (ε / K) (δ / (C*K)), by positivity, C*K, by positivity,
    fun r hr hr' A hn hs hb => ?_⟩
  obtain ⟨ht, hb'⟩ := close_encode down hK hr hb
  have hc : Covariant (entries A ht) :=
    ⟨fun x => by rw [mat_entries, hn], fun x u v => by rw [mat_entries, hs]⟩
  have ha := hb'.trans_lt ((lt_div_iff₀' hK).mp (lt_min_iff.mp hr').1)
  obtain ⟨e, he, _, h₁, h₂⟩ := hinv (by rw [dist_eq_norm]; exact ha) hc
  have hle : C * ‖entries A ht - round‖ ≤ C * K * r := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb' hC.le
  have hw := h₂.mono hle
  have hsmall := (h₁.trans hle).trans_lt ((lt_div_iff₀' (mul_pos hC hK)).mp (lt_min_iff.mp hr').2)
  refine ⟨e.1, field e, encoded_fits up he (h₁.trans hle),
    hd (by rw [dist_zero_right]; exact hsmall), ?_, hw.direction_classic up, fun i => ?_⟩
  · have hu := up hw.1
    change Classic α k (C*K*r) (fun x => (radius e - 1) x) at hu
    simp only [Scalar.sub_apply, radius_apply, Scalar.one_apply] at hu
    exact hu
  · have hu := up ((norm_le_pi_norm _ i).trans hw.2.2.2)
    change Classic α k (C*K*r) (fun x => (spatial e - direction) i x) at hu
    simp only [Pi.sub_apply, Scalar.sub_apply, spatial_apply, direction_apply] at hu
    exact hu

end

end NullPenrose.Uniformization.Sky
