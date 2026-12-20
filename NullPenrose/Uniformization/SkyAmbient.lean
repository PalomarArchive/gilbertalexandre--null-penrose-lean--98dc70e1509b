module

public import NullPenrose.Uniformization.SkyLocalInverse

/-!
# A radius-preserving ambient extension of the angular map

To prove global invertibility, continue the spherical exponential along
rays and turn its displacement off smoothly away from the unit sphere.
This compactly supported change of coordinates is the identity for zero
parameter and has a derivative jointly continuous in position and the
Banach parameter. The restriction to the unit sphere and its tangential
derivative coincide with those of the geometric uniformizing map.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Sky

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder CK
open SphericalExp GeometricPullback

/-- A smooth cutoff, identically one on the unit sphere and supported in
the fixed annulus. -/
def taper (p : V3) : ℝ :=
  Real.smoothTransition (2 * ‖lift p‖ ^ 2 - 1) * Real.smoothTransition (3 - ‖lift p‖ ^ 2)

lemma taper_pt (x : Sph) : taper (pt x) = 1 := by
  rw [taper, lift_pt, norm_sph, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

lemma taper_smooth (n : ℕ∞ := 1) : ContDiff ℝ n taper := by
  have h : ContDiff ℝ n (fun p => ‖lift p‖ ^ 2) := lift.contDiff.norm_sq ℝ
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul h).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub h))

lemma taper_off {p : V3} (hp : p ∉ shell) : ∀ᶠ q in 𝓝 p, taper q = 0 := by
  have hc : Continuous (fun q => ‖lift q‖ ^ 2) := lift.continuous.norm.pow 2
  by_cases h : ‖lift p‖ ≤ 1/2
  · have hd : ‖lift p‖ ^ 2 < 1/2 := by nlinarith [norm_nonneg (lift p)]
    filter_upwards [(hc.tendsto p).eventually (gt_mem_nhds hd)] with q hq
    rw [taper, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have hd : 3 < ‖lift p‖ ^ 2 := by
      have hs : 2 ≤ ‖lift p‖ := le_of_not_gt fun h' => hp ⟨lt_of_not_ge h, h'⟩
      nlinarith
    filter_upwards [(hc.tendsto p).eventually (lt_mem_nhds hd)] with q hq
    rw [taper, Real.smoothTransition.zero_of_nonpos (by linarith : 3 - ‖lift q‖ ^ 2 ≤ 0),
      mul_zero]

lemma length_radial (p : V3) : ‖lift p‖ • radial p = p := by
  by_cases h : lift p = 0
  · have hp : p = 0 := by simpa using congrArg ofLpL h
    rw [h, norm_zero, zero_smul, hp]
  have he : radial p = ofLpL (nrmE (lift p)) := (radial_near h).self_of_nhds
  rw [he, nrmE, map_smul, ofLpL_lift, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

/-- The finite-dimensional expression applied to the radial extension
of the displacement. -/
def recipe (z : V3 × V3) := ‖lift z.1‖ • skyExp (radial z.1, taper z.1 • z.2)

lemma recipe_at {z : V3 × V3} (hz : z.1 ∈ shell) (n : ℕ∞ := 1) : ContDiffAt ℝ n recipe z := by
  have h₀ : ContDiffAt ℝ n radial z.1 :=
    (ofLpL.contDiff.contDiffAt.comp _ ((contDiffAt_nrmE (shell_ne hz)).comp _
      lift.contDiff.contDiffAt)).congr_of_eventuallyEq (radial_near (shell_ne hz))
  have hr := h₀.comp z contDiffAt_fst
  have ht := ((taper_smooth n).contDiffAt.comp z contDiffAt_fst).smul contDiffAt_snd
  have hl : ContDiffAt ℝ n (fun p : V3 × V3 => ‖lift p.1‖) z :=
    (lift.contDiff.contDiffAt.comp z contDiffAt_fst).norm ℝ (shell_ne hz)
  exact hl.smul (contDiff_skyExp.contDiffAt.comp z (hr.prodMk ht))

def ambient (e : E) (p : V3) := recipe (p, field e p)

lemma ambient_off {p : V3} (hp : taper p = 0) (e : E) : ambient e p = p := by
  simp only [ambient, recipe, hp, zero_smul, skyExp_zero, length_radial]

lemma ambient_near {p : V3} (hp : p ∉ shell) (e : E) : ambient e =ᶠ[𝓝 p] id := by
  filter_upwards [taper_off hp] with q hq
  exact ambient_off hq e

@[simp] theorem ambient_zero : ambient 0 = id := by
  funext p
  simp [ambient, recipe, field, extension, length_radial]

theorem ambient_pt (e : E) (x : Sph) : ambient e (pt x) = changeSky e (pt x) := by
  simp only [ambient, recipe, lift_pt, norm_sph, radial_pt, taper_pt, one_smul,
    skyExp_real, changeSky, move]

theorem ambient_norm (e : E) (p : V3) : ‖lift (ambient e p)‖ = ‖lift p‖ := by
  have h : radial p ⬝ᵥ field e p = 0 := IsJet.tan e.2.property (pole p)
  have hs := expS_unit (radial_unit p) (v := taper p • field e p)
    (by rw [dotProduct_smul, h, smul_zero])
  have hn : ‖lift (expS (radial p) (taper p • field e p))‖ = 1 := by
    let w := expS (radial p) (taper p • field e p)
    have he : w ⬝ᵥ w = ‖lift w‖ ^ 2 := dotE_self (lift w)
    change w ⬝ᵥ w = 1 at hs
    change ‖lift w‖ = 1
    nlinarith [norm_nonneg (lift w)]
  simp only [ambient, recipe, skyExp_real, map_smul, norm_smul, hn, mul_one,
    Real.norm_of_nonneg (norm_nonneg _)]

theorem ambient_smooth (e : E) : ContDiff ℝ 1 (ambient e) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ shell
  · have he : IsJet e.2.val := e.2.property
    have hf : ContDiffAt ℝ 1 (field e) p := he.regular.contDiffAt (shell_open.mem_nhds hp)
    exact (recipe_at (z := (p, field e p)) hp).comp p (contDiffAt_id.prodMk hf)
  · exact contDiffAt_id.congr_of_eventuallyEq (ambient_near hp e)

lemma changeSky_C1 (e : E) (x : Sph) : ContDiffAt ℝ 1 (changeSky e) (pt x) := by
  have he : changeSky e = fun p => skyExp (p, field e p) :=
    funext fun _ => (skyExp_real _ _).symm
  rw [he]
  exact contDiff_skyExp.contDiffAt.comp _ (contDiffAt_id.prodMk ((field_regular e).c1 x))

lemma ambient_tangent (e : E) {x : Sph} {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    fderiv ℝ (ambient e) (pt x) u = fderiv ℝ (changeSky e) (pt x) u := by
  have he : ambient e ∘ radial = changeSky e ∘ radial :=
    funext fun p => ambient_pt e (pole p)
  have hr := ((radial_smooth (shell_ne (shell_pt x))).differentiableAt one_ne_zero).hasFDerivAt
  have hc : DifferentiableAt ℝ (changeSky e) (radial (pt x)) := by
    rw [radial_pt]
    exact (changeSky_C1 e x).differentiableAt one_ne_zero
  have h₁ := ((ambient_smooth e).differentiable one_ne_zero (radial (pt x))).hasFDerivAt.comp
    (pt x) hr
  have h₂ := hc.hasFDerivAt.comp (pt x) hr
  rw [he] at h₁
  have h := DFunLike.congr_fun (h₁.unique h₂) u
  rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, radial_pt,
    fderiv_radial_pt, project_eq hu] at h

lemma graph_der_cont :
    Continuous (fun D : End3 => (ContinuousLinearMap.id ℝ V3).prod D) := by
  apply continuous_clm_apply.mpr
  intro u
  exact continuous_const.prodMk (continuous_id.clm_apply continuous_const)

lemma field_value (e : E) (p : V3) : value (pole p) (valL e) = field e p := rfl

lemma field_joint {z : E × V3} (hz : z.2 ∈ shell) :
    ContinuousAt (fun p : E × V3 => field p.1 p.2) z := by
  have h₁ : ContinuousAt (fun p : E × V3 => pole p.2) z :=
    (pole_cont (shell_ne hz)).comp continuous_snd.continuousAt
  have h₂ : ContinuousAt (fun p : E × V3 => valL p.1) z :=
    (valL.continuous.comp continuous_fst).continuousAt
  have ht : ContinuousAt (fun p : E × V3 => (pole p.2, valL p.1)) z := h₁.prodMk_nhds h₂
  have he : (fun p : E × V3 => field p.1 p.2) =
      (fun p : Sph × V => value p.1 p.2) ∘ (fun p : E × V3 => (pole p.2, valL p.1)) := by
    funext p
    simp only [Function.comp_apply, field_value]
  rw [he]
  exact value_joint.continuousAt.comp ht

lemma field_pair_joint {z : E × V3} (hz : z.2 ∈ shell) :
    ContinuousAt (fun p : E × V3 => (p.2, field p.1 p.2)) z :=
  continuous_snd.continuousAt.prodMk_nhds (field_joint hz)

lemma ambient_joint : Continuous (fun z : E × V3 => ambient z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.2 ∈ shell
  · exact (recipe_at (z := (z.2, field z.1 z.2)) hz).continuousAt.comp (f := fun p : E × V3 => (p.2, field p.1 p.2))
      (field_pair_joint hz)
  · refine continuous_snd.continuousAt.congr ?_
    filter_upwards [(continuous_snd.tendsto z).eventually (taper_off hz)] with p hp
    exact (ambient_off hp _).symm

lemma ambient_der_shell (e : E) {p : V3} (hp : p ∈ shell) :
    fderiv ℝ (ambient e) p =
      (fderiv ℝ recipe (p, field e p)).comp
        ((ContinuousLinearMap.id ℝ V3).prod (extensionD (derL e) p)) := by
  have h : IsJet e.2.val := e.2.property
  have hF := ((recipe_at (z := (p, field e p)) hp).differentiableAt one_ne_zero).hasFDerivAt
  exact (hF.comp p ((hasFDerivAt_id p).prodMk (h.diff p hp))).fderiv

/-- Norm continuity of the first derivative in the parameter and position.
This is the uniform control needed for global inversion. -/
theorem ambient_der_joint :
    Continuous (fun z : E × V3 => fderiv ℝ (ambient z.1) z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.2 ∈ shell
  · have hr := (recipe_at (z := (z.2, field z.1 z.2)) hz).continuousAt_fderiv one_ne_zero
    have hR := hr.comp (f := fun p : E × V3 => (p.2, field p.1 p.2)) (field_pair_joint hz)
    have h₁ := (pole_cont (shell_ne hz)).comp continuous_snd.continuousAt
    have h₂ := mat_joint.continuousAt.comp (h₁.prodMk_nhds
      (derL.continuous.comp continuous_fst).continuousAt)
    have h₃ := (shell_cont_der.continuousAt (shell_open.mem_nhds hz)).comp
      continuous_snd.continuousAt
    have hD := graph_der_cont.continuousAt.comp (h₂.clm_comp h₃)
    refine (hR.clm_comp hD).congr ?_
    filter_upwards [(continuous_snd.tendsto z).eventually (shell_open.eventually_mem hz)] with p hp
    exact (ambient_der_shell p.1 hp).symm
  · refine (continuousAt_const (y := ContinuousLinearMap.id ℝ V3)).congr ?_
    filter_upwards [(continuous_snd.tendsto z).eventually (taper_off hz).eventually_nhds] with p hp
    have h : ambient p.1 =ᶠ[𝓝 p.2] id := hp.mono fun _ hq => ambient_off hq _
    rw [h.fderiv_eq, fderiv_id]

/-- Uniform strict smallness on compact sets, with a parameter common to
all points of the set. -/
lemma tube {B : Type*} [TopologicalSpace B] {K : Set B} (hK : IsCompact K)
    {U : Set (E × B)} (ho : IsOpen U) (h : ∀ b ∈ K, ((0:E),b) ∈ U) :
    ∀ᶠ e in 𝓝 (0 : E), ∀ b ∈ K, (e,b) ∈ U := by
  have hs : ({0} : Set E) ×ˢ K ⊆ U := by
    rintro ⟨a,b⟩ ⟨(rfl : a = 0), hb⟩
    exact h b hb
  obtain ⟨V, W, hV, _, hv, hw, hs⟩ := generalized_tube_lemma isCompact_singleton hK ho hs
  exact eventually_of_mem (hV.mem_nhds (Set.singleton_subset_iff.mp hv))
    (fun _ he _ hb => hs ⟨he, hw hb⟩)

theorem eventually_small_derivative :
    ∀ᶠ e in 𝓝 (0 : E), ∀ p, ‖fderiv ℝ (ambient e) p - ContinuousLinearMap.id ℝ V3‖ < 1/2 := by
  let K := Metric.closedBall (0:V3) 2
  let U := {z : E × V3 | ‖fderiv ℝ (ambient z.1) z.2 - ContinuousLinearMap.id ℝ V3‖ < 1/2}
  have hK : IsCompact K := isCompact_closedBall _ _
  have ho : IsOpen U := isOpen_lt (ambient_der_joint.sub continuous_const).norm continuous_const
  have hs (p : V3) (_ : p ∈ K) : ((0:E),p) ∈ U := by
    simp [U, fderiv_id]
  filter_upwards [tube hK ho hs] with e he p
  by_cases hp : p ∈ K
  · exact he p hp
  · have hn : p ∉ shell := fun h => hp
      (mem_closedBall_zero_iff.mpr ((norm_ofLp_le (lift p)).trans h.2.le))
    rw [(ambient_near hn e).fderiv_eq, fderiv_id]
    norm_num

end

end NullPenrose.Uniformization.Sky
