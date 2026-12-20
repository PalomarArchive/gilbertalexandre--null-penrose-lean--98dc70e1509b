module

public import NullPenrose.Uniformization.BondiAffineJets

/-!
# Two changes of sections on a single sheet

Pull the fields to the sky of a fixed observer, then take sections
tending to an angular translation of constant radius. All fields
remain in the original angular labels. This allows both changes to
be differentiated before the change of integration measure.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

variable (O : Observer) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {A : ℝ × V3 → Y} {H : V3 → Y} {x : V3}
variable {R : ℝ → V3 → ℝ} {U : V3 → ℝ}

def change (z : ℝ × V3) := (level O z.1 z.2, z.2)

lemma change_smooth : ContDiff ℝ 2 (change O) :=
  (contDiff_fst.div ((Boost.fac_C2 _ _).comp contDiff_snd)
    (fun z => (O.fpos z.2).ne')).prodMk contDiff_snd

lemma change_radial (z : ℝ × V3) : fderiv ℝ (change O) z (1,0) =
    (O.f z.2)⁻¹ • ((1:ℝ),(0:V3)) := by
  have hd := ((change_smooth O).differentiable (by norm_num) z).hasFDerivAt
  have hi : HasDerivAt (fun t => (t,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hh : HasDerivAt (change O ∘ fun t => (t,z.2)) (1/O.f z.2, 0) z.1 :=
    ((hasDerivAt_id' z.1).div_const (O.f z.2)).prodMk (hasDerivAt_const z.1 z.2)
  simpa using (hd.comp_hasDerivAt z.1 hi).unique hh

lemma firstOrder_change (h : FirstOrder A H x) (hx : x ⬝ᵥ x = 1) :
    FirstOrder (A ∘ change O) H x := by
  have hc := (change_smooth O).differentiable (by norm_num)
  have he := (level_tendsto O x).eventually h.regular
  refine ⟨he.mono fun t ht => ht.comp (f := change O) (t,x) (hc _), h.limit_regular,
    h.graph_limit O, fun u hu => ?_, ?_⟩
  · refine (h.graph_angular O hx hu).congr' ?_
    filter_upwards [he] with t ht
    have hd : HasFDerivAt (A ∘ change O) (fderiv ℝ (A ∘ change O) (t,x)) (t,x) :=
      (ht.comp (f := change O) (t,x) (hc _)).hasFDerivAt
    have hs : HasFDerivAt (fun y => (t,y))
        ((0 : V3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V3)) x :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact DFunLike.congr_fun (hd.comp x hs).fderiv u
  · refine (h.radial.comp (level_tendsto O x)).congr' ?_
    filter_upwards [he] with t ht
    rw [fderiv_comp _ (show DifferentiableAt ℝ A (change O (t,x)) from ht) (hc _),
      ContinuousLinearMap.comp_apply, change_radial, map_smul, smul_smul]
    simp only [Function.comp_apply, change, level, div_eq_mul_inv]

lemma Jet.congr {F G : ℝ → V3 → Y} (h : Jet F H x)
    (he : ∀ᶠ t in atTop, F t =ᶠ[𝓝 x] G t) : Jet G H x := by
  refine ⟨?_, h.limit_regular, h.value.congr' ?_, fun u hu => (h.angular u hu).congr' ?_⟩
  · filter_upwards [h.regular, he] with t ht hh
    exact ht.congr_of_eventuallyEq hh.symm
  · exact he.mono fun _ ht => ht.eq_of_nhds
  · exact he.mono fun _ ht => DFunLike.congr_fun ht.fderiv_eq u

lemma Jet.add {F G : ℝ → V3 → Y} {K : V3 → Y} (h : Jet F H x) (k : Jet G K x) :
    Jet (fun t => F t + G t) (H + K) x :=
  (h.prod k).chain (L := fun p => p.1 + p.2) (contDiff_fst.add contDiff_snd)

def follows (O : Observer) (R : ℝ → V3 → ℝ) (A : ℝ × V3 → Y) (s : ℝ) (y : V3) :=
  A (level O (R s y) y,y)

namespace Levels
variable (L : Levels R U x)
include L

lemma raised (h : FirstOrder A H x) (hx : x ⬝ᵥ x = 1) :
    Jet (follows O R A) H x := L.moving (firstOrder_change O h hx)

lemma raised_zero (h : FirstOrder (amplitude A) H x) (hx : x ⬝ᵥ x = 1) :
    Jet (follows O R A) (fun _ => 0) x := by
  have hd : DifferentiableAt ℝ O.f x :=
    (Boost.fac_C2 _ _).differentiable (by norm_num) _
  have h₁ := L.inverse.smul ((Jet.fixed hd).smul (L.raised O h hx))
  simp only [zero_smul] at h₁
  refine h₁.congr ?_
  filter_upwards [L.regular, L.positive] with t hr hp
  filter_upwards [hr.continuousAt.eventually (eventually_gt_nhds hp)] with y hy
  have he : (R t y)⁻¹ * O.f y * level O (R t y) y = 1 := by
    rw [level]
    field_simp [(O.fpos y).ne', hy.ne']
  rw [follows, amplitude, smul_smul, smul_smul]
  simp only [he, one_smul, follows]

lemma radial_graph : Tendsto (fun t => level O (R t x) x) atTop atTop :=
  (level_tendsto O x).comp L.unbounded

end Levels

variable (S : Expansion)

def source (R : ℝ → V3 → ℝ) (s : ℝ) (x : V3) :=
  force O (follows O R (correction ∘ amplitude S.A) s) x +
    reciprocal (follows O R S.A s x) (tgrad (R s) x)

lemma source_jet {x : Sph} (L : Levels R U (pt x)) :
    Jet (source O S R) (force O (correction ∘ S.H) + tgrad U) (pt x) := by
  have hx := pt_dot_self x
  have h₁ := (L.raised O ((S.tensor x).map correction) hx).apply
    (Jet.fixed (driving_diff O _))
  have hr : ContDiff ℝ 1 reciprocal := by
    unfold reciprocal
    fun_prop
  have h₂ := ((L.raised_zero O (S.tensor x) hx).chain hr).apply
    (Jet.gradient L.derivative)
  have he : (fun y => reciprocal 0 (tgrad U y)) = tgrad U := by
    funext y
    rw [reciprocal_apply, map_zero, zero_apply, sub_zero]
  simp only [Function.comp_apply, he] at h₂
  exact h₁.add h₂

def logSlope (R : ℝ → V3 → ℝ) (s : ℝ) (x : V3) :=
  -O.b x + (R s x)⁻¹ • tgrad (R s) x

lemma logSlope_eq {s : ℝ} (hr : DifferentiableAt ℝ (R s) x) (hp : 0 < R s x)
    (hx : x ⬝ᵥ x = 1) :
    logSlope O R s x = tgrad (fun y => log (level O (R s y) y)) x := by
  let g := fun y => log (level O (R s y) y)
  have he : g =ᶠ[𝓝 x] ((fun y => log (R s y)) - (fun y => log (O.f y))) := by
    filter_upwards [hr.continuousAt.eventually (eventually_gt_nhds hp)] with y hy
    exact Real.log_div hy.ne' (O.fpos y).ne'
  obtain ⟨u,v,F⟩ := CK.frame_at hx
  have hf : DifferentiableAt ℝ O.f x := (Boost.fac_C2 _ _).differentiable (by norm_num) _
  have hd := (hr.hasFDerivAt.log hp.ne').sub (hf.hasFDerivAt.log (O.fpos x).ne')
  have hdg := he.fderiv_eq.trans hd.fderiv
  have h₁ {w : V3} (hw : w ⬝ᵥ x = 0) :
      logSlope O R s x ⬝ᵥ w = tgrad g x ⬝ᵥ w := by
    have hf' : fderiv ℝ O.f x w = O.f x * (O.b x ⬝ᵥ w) :=
      (Boost.d_fac O.unit O.t hx w).trans (drift_pair O hw).symm
    rw [logSlope, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul,
      tgrad, tproj_dot_tan hw, grad_dot, tgrad, tproj_dot_tan hw, grad_dot, hdg,
      sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hf']
    field_simp [(O.fpos _).ne']
    ring
  change _ = tgrad g x
  conv_lhs => rw [F.decomp (logSlope O R s x)]
  conv_rhs => rw [F.decomp (tgrad g x)]
  rw [h₁ F.hux, h₁ F.hvx, tgrad_tan _ _ hx]
  have h₀ : logSlope O R s x ⬝ᵥ x = 0 := by
    rw [logSlope, add_dotProduct, neg_dotProduct, smul_dotProduct, O.btan hx,
      tgrad_tan _ _ hx, smul_zero, neg_zero, zero_add]
  rw [h₀]

def flux (R : ℝ → V3 → ℝ) (s : ℝ) (x : V3) :=
  reciprocal (follows O R S.A s x) (logSlope O R s x)

lemma flux_exact {s : ℝ} (hp : 0 < R s x) :
    flux O S R s x = -O.b x + (R s x)⁻¹ • source O S R s x := by
  rw [flux, logSlope, map_add, map_smul, source, smul_add, ← add_assoc]
  congr 1
  exact congrFun (show radialFlux O S.A (R s x) =
    -O.b + (R s x)⁻¹ • force O (graph O (correction ∘ amplitude S.A) (R s x))
    from radialFlux_eq O S.A hp) x

lemma logSlope_limit (L : Levels R U x) :
    Tendsto (fun t => logSlope O R t x) atTop (𝓝 (-O.b x)) := by
  have h := (L.inverse.value.smul (Jet.gradient L.derivative).value).const_add (-O.b x)
  rw [zero_smul, add_zero] at h
  exact h

lemma flux_limit {x : Sph} (L : Levels R U (pt x)) :
    Tendsto (fun t => flux O S R t (pt x)) atTop (𝓝 (-O.b (pt x))) := by
  have h := (L.inverse.value.smul (source_jet O S L).value).const_add (-O.b (pt x))
  rw [zero_smul, add_zero] at h
  exact h.congr' (L.positive.mono fun _ hp => (flux_exact O S hp).symm)

lemma divergence_add {x : Sph} {A B : V3 → V3}
    (ha : DifferentiableAt ℝ A (pt x)) (hb : DifferentiableAt ℝ B (pt x)) :
    divergence (A+B) (pt x) = divergence A (pt x) + divergence B (pt x) := by
  unfold divergence tangentialTrace
  rw [fderiv_add ha hb, ContinuousLinearMap.add_comp, map_add]

lemma divergence_neg (x : Sph) (A : V3 → V3) :
    divergence (-A) (pt x) = - divergence A (pt x) := by
  unfold divergence tangentialTrace
  rw [fderiv_neg, ContinuousLinearMap.neg_comp, map_neg]

lemma divergence_force (x : Sph) :
    divergence (force O (correction ∘ S.H)) (pt x) =
      O.f (pt x) * (2 * (S.W (pt x) ⬝ᵥ O.b (pt x))) := by
  rw [S.mixed x _ (O.btan (pt_dot_self x))]
  obtain ⟨θ,φ,he⟩ := exists_nVec_eq (pt_dot_self x)
  have hd := (S.tensor x).limit_regular
  have ht := S.tf x
  have hn := S.tangent x
  rw [← he] at hd ht hn ⊢
  rw [divergence_frame, tensorDiv_frame, div_force_correction O hd S.tf, div_force O hd ht hn]

theorem laplace_limit {x : Sph} (L : Levels R U (pt x)) :
    Tendsto (fun t => R t (pt x) *
      (divergence (flux O S R t) (pt x) + divergence O.b (pt x))) atTop
      (𝓝 (O.f (pt x) * (2 * (S.W (pt x) ⬝ᵥ O.b (pt x))) +
        divergence (tgrad U) (pt x))) := by
  have h := source_jet O S L
  have hl := scaled_div L h
  have hf : DifferentiableAt ℝ (force O (correction ∘ S.H)) (pt x) :=
    (correction.differentiableAt.comp _ (S.tensor x).limit_regular).clm_apply
      (driving_diff O _)
  rw [divergence_add hf (Jet.gradient L.derivative).limit_regular, divergence_force] at hl
  refine hl.congr' ?_
  filter_upwards [L.positive, L.regular, L.inverse.regular, h.regular]
    with t hp hr hi ht
  let F := fun y => (R t y)⁻¹ • source O S R t y
  have he : flux O S R t =ᶠ[𝓝 (pt x)] -O.b + F := by
    filter_upwards [hr.continuousAt.eventually (eventually_gt_nhds hp)] with y hy
    exact flux_exact O S hy
  have hd : divergence (flux O S R t) (pt x) = divergence (-O.b + F) (pt x) := by
    rw [divergence, divergence, he.fderiv_eq]
  have hb : DifferentiableAt ℝ O.b (pt x) :=
    (Boost.drift_C2 _ _).differentiable (by norm_num) _
  rw [hd, divergence_add hb.neg (show DifferentiableAt ℝ F (pt x) from hi.smul ht),
    divergence_neg, neg_add_cancel_comm]

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
