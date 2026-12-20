module

public import NullPenrose.Uniformization.BondiAffineCoordinate

/-!
# Angular limits on moving affine sections

Convergence of values and first angular derivatives passes through
smooth functions, including evaluation of the inverse metric on a
changing tangent covector. The formulas below use ambient jets but
test derivative convergence only along tangent directions.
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

variable {Y Z : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]


structure Jet (A : ℝ → V3 → Y) (H : V3 → Y) (x : V3) : Prop where
  regular : ∀ᶠ s in atTop, DifferentiableAt ℝ (A s) x
  limit_regular : DifferentiableAt ℝ H x
  value : Tendsto (fun s => A s x) atTop (𝓝 (H x))
  angular : ∀ u : V3, u ⬝ᵥ x = 0 →
    Tendsto (fun s => fderiv ℝ (A s) x u) atTop (𝓝 (fderiv ℝ H x u))

namespace Jet
variable {A : ℝ → V3 → Y} {H : V3 → Y} {B : ℝ → V3 → Z} {K : V3 → Z} {x : V3}

lemma fixed (h : DifferentiableAt ℝ H x) : Jet (fun _ => H) H x :=
  ⟨Eventually.of_forall (fun _ => h), h, tendsto_const_nhds, fun _ _ => tendsto_const_nhds⟩

lemma prod (h : Jet A H x) (k : Jet B K x) :
    Jet (fun t y => (A t y, B t y)) (fun y => (H y,K y)) x := by
  refine ⟨?_, h.limit_regular.prodMk k.limit_regular, h.value.prodMk_nhds k.value,
    fun u hu => ?_⟩
  · filter_upwards [h.regular, k.regular] with t ha hb
    exact ha.prodMk hb
  rw [(h.limit_regular.hasFDerivAt.prodMk k.limit_regular.hasFDerivAt).fderiv,
    ContinuousLinearMap.prod_apply]
  refine ((h.angular u hu).prodMk_nhds (k.angular u hu)).congr' ?_
  filter_upwards [h.regular, k.regular] with t ha hb
  rw [(ha.hasFDerivAt.prodMk hb.hasFDerivAt).fderiv]
  rfl

lemma chain (h : Jet A H x) {L : Y → Z} (hL : ContDiff ℝ 1 L) :
    Jet (fun t => L ∘ A t) (L ∘ H) x := by
  have hd := hL.differentiable one_ne_zero
  refine ⟨h.regular.mono fun t ht => (hd _).comp _ ht, (hd _).comp _ h.limit_regular,
    hL.continuous.continuousAt.tendsto.comp h.value, fun u hu => ?_⟩
  have hc : Continuous (fun p : Y × Y => fderiv ℝ L p.1 p.2) :=
    ((hL.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  rw [fderiv_comp _ (hd _) h.limit_regular, ContinuousLinearMap.comp_apply]
  refine (hc.continuousAt.tendsto.comp (h.value.prodMk_nhds (h.angular u hu))).congr' ?_
  filter_upwards [h.regular] with t ht
  rw [fderiv_comp _ (hd _) ht]
  rfl

lemma apply {F : ℝ → V3 → (Y →L[ℝ] Z)} {G : V3 → (Y →L[ℝ] Z)}
    (h : Jet F G x) (k : Jet A H x) :
    Jet (fun t y => F t y (A t y)) (fun y => G y (H y)) x :=
  (h.prod k).chain (L := fun p => p.1 p.2) (contDiff_fst.clm_apply contDiff_snd)

lemma smul {a : ℝ → V3 → ℝ} {c : V3 → ℝ} (h : Jet a c x) (k : Jet A H x) :
    Jet (fun t y => a t y • A t y) (fun y => c y • H y) x :=
  (h.prod k).chain (L := fun p => p.1 • p.2) (contDiff_fst.smul contDiff_snd)

lemma div_limit {F : ℝ → V3 → V3} {G : V3 → V3} {x : Sph} (h : Jet F G (pt x)) :
    Tendsto (fun t => divergence (F t) (pt x)) atTop (𝓝 (divergence G (pt x))) := by
  obtain ⟨θ, φ, he⟩ := exists_nVec_eq (pt_dot_self x)
  rw [← he] at h ⊢
  simp only [divergence_frame]
  exact (tendsto_dot (h.angular _ (frameS θ φ).hux) tendsto_const_nhds).add
    (tendsto_dot (h.angular _ (frameS θ φ).hvx) tendsto_const_nhds)

abbrev Form3 := V3 →L[ℝ] ℝ

def raise (v : Form3) : V3 := fun i => v (Pi.single i 1)

lemma raise_smooth : ContDiff ℝ 1 raise :=
  contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const

lemma gradient {f : ℝ → V3 → ℝ} {g : V3 → ℝ}
    (h : Jet (fun t => fderiv ℝ (f t)) (fderiv ℝ g) x) :
    Jet (fun t => tgrad (f t)) (tgrad g) x :=
  ((fixed (differentiableAt_id (x := x))).prod (h.chain raise_smooth)).chain
    (L := fun p => tproj p.1 p.2) (contDiff_tproj contDiff_fst contDiff_snd)

end Jet

variable {R : ℝ → V3 → ℝ} {U : V3 → ℝ} {x : V3}

/-- A family of graph radii tending to infinity with asymptotic
translation U and its first two angular derivatives. -/
structure Levels (R : ℝ → V3 → ℝ) (U : V3 → ℝ) (x : V3) : Prop where
  regular : ∀ᶠ s in atTop, DifferentiableAt ℝ (R s) x
  offset : Tendsto (fun s => R s x - s) atTop (𝓝 (U x))
  derivative : Jet (fun s => fderiv ℝ (R s)) (fderiv ℝ U) x

lemma inverse_derivative {f : V3 → ℝ} (h : DifferentiableAt ℝ f x)
    (hp : f x ≠ 0) (u : V3) : fderiv ℝ (fun y => (f y)⁻¹) x u =
    fderiv ℝ f x u * -(f x ^ 2)⁻¹ := by
  have hd := (hasFDerivAt_inv hp).comp x h.hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv u

namespace Levels
variable (L : Levels R U x)
include L

lemma unbounded : Tendsto (fun t => R t x) atTop atTop := by
  refine (tendsto_id.atTop_add L.offset).congr fun t => ?_
  exact add_sub_cancel _ _

lemma positive : ∀ᶠ t in atTop, 0 < R t x := L.unbounded.eventually (eventually_gt_atTop 0)

lemma derivative_limit (u : V3) : Tendsto
    (fun t => fderiv ℝ (R t) x u) atTop (𝓝 (fderiv ℝ U x u)) :=
  ((ContinuousLinearMap.apply ℝ ℝ u : Jet.Form3 →L[ℝ] ℝ).continuous.continuousAt.tendsto).comp
    L.derivative.value

lemma inverse : Jet (fun t y => (R t y)⁻¹) (fun _ => 0 : V3 → ℝ) x := by
  refine ⟨?_, differentiableAt_const _, tendsto_inv_atTop_zero.comp L.unbounded,
    fun u _ => ?_⟩
  · filter_upwards [L.regular, L.positive] with t ht hp
    exact ht.inv hp.ne'
  rw [(hasFDerivAt_const (0:ℝ) x).fderiv, zero_apply]
  have h := (((tendsto_inv_atTop_zero.comp L.unbounded).pow 2).neg).mul
    (L.derivative_limit u)
  rw [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [L.regular, L.positive] with t ht hp
  rw [inverse_derivative ht hp.ne']
  simp only [Function.comp_apply]
  field_simp

lemma inverse_scaled (u : V3) :
    Tendsto (fun t => R t x * fderiv ℝ (fun y => (R t y)⁻¹) x u) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp L.unbounded).neg.mul (L.derivative_limit u)
  rw [neg_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [L.regular, L.positive] with t ht hp
  rw [inverse_derivative ht hp.ne']
  simp only [Function.comp_apply]
  field_simp

/-- Angular derivatives of the normalized metric on these graphs
converge to the same tensor jet as on the unperturbed levels. -/
lemma moving {A : ℝ × V3 → Y} {H : V3 → Y} (h : FirstOrder A H x) :
    Jet (fun t y => A (R t y, y)) H x := by
  refine ⟨?_, h.limit_regular, h.value.comp L.unbounded, fun u hu => ?_⟩
  · filter_upwards [L.regular, L.unbounded.eventually h.regular] with t hr ha
    exact ha.comp (f := fun y => (R t y,y)) x (hr.prodMk differentiableAt_id)
  have h₁ := (unscale (f := fun t => fderiv ℝ A (t,x) (1,0)) h.radial).comp L.unbounded
  have h₂ := ((L.derivative_limit u).smul h₁).add ((h.angular u hu).comp L.unbounded)
  rw [smul_zero, zero_add] at h₂
  refine h₂.congr' ?_
  filter_upwards [L.regular, L.unbounded.eventually h.regular] with t hr ha
  have hd := ha.hasFDerivAt.comp (f := fun y => (R t y,y)) x
    (hr.hasFDerivAt.prodMk (hasFDerivAt_id x))
  change _ = fderiv ℝ (A ∘ fun y => (R t y,y)) x u
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply]
  simp only [Function.comp_apply, ← map_smul, ← map_add]
  simp

lemma moving_zero {A : ℝ × V3 → Y} {H : V3 → Y} (h : FirstOrder (amplitude A) H x) :
    Jet (fun t y => A (R t y,y)) (fun _ => 0) x := by
  have h₁ := L.inverse.smul (L.moving h)
  simp only [zero_smul] at h₁
  have he : ∀ᶠ t in atTop, (fun y => (R t y)⁻¹ • amplitude A (R t y,y)) =ᶠ[𝓝 x]
      (fun y => A (R t y,y)) := by
    filter_upwards [L.positive,L.regular] with t hp hr
    filter_upwards [hr.continuousAt.eventually (eventually_gt_nhds hp)] with y hy
    exact inv_smul_smul₀ hy.ne' _
  refine ⟨?_, h₁.limit_regular, h₁.value.congr' ?_, fun u hu => (h₁.angular u hu).congr' ?_⟩
  · filter_upwards [h₁.regular, he] with t ht hh
    exact ht.congr_of_eventuallyEq hh.symm
  · exact he.mono fun _ ht => ht.eq_of_nhds
  · exact he.mono fun _ ht => DFunLike.congr_fun ht.fderiv_eq u

lemma scaled_derivative {F : ℝ → V3 → V3} {G : V3 → V3} (h : Jet F G x)
    {u : V3} (hu : u ⬝ᵥ x = 0) :
    Tendsto (fun t => R t x • fderiv ℝ (fun y => (R t y)⁻¹ • F t y) x u)
      atTop (𝓝 (fderiv ℝ G x u)) := by
  have h₀ := (h.angular u hu).add ((L.inverse_scaled u).smul h.value)
  rw [zero_smul, add_zero] at h₀
  refine h₀.congr' ?_
  filter_upwards [h.regular, L.inverse.regular, L.positive] with t ht hr hp
  have hd := hr.hasFDerivAt.smul ht.hasFDerivAt
  change fderiv ℝ _ _ _ + _ = R t x •
    fderiv ℝ ((fun y => (R t y)⁻¹) • F t) x u
  rw [hd.fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_add, smul_inv_smul₀ hp.ne', smul_smul]

end Levels

lemma scaled_div {x : Sph} (L : Levels R U (pt x)) {F : ℝ → V3 → V3} {G : V3 → V3}
    (h : Jet F G (pt x)) :
    Tendsto (fun t => R t (pt x) * divergence (fun y => (R t y)⁻¹ • F t y) (pt x))
      atTop (𝓝 (divergence G (pt x))) := by
  obtain ⟨θ,φ,he⟩ := exists_nVec_eq (pt_dot_self x)
  rw [← he] at L h ⊢
  have hh := (tendsto_dot (L.scaled_derivative h (frameS θ φ).hux)
    (tendsto_const_nhds (x := eθ θ φ))).add
    (tendsto_dot (L.scaled_derivative h (frameS θ φ).hvx)
      (tendsto_const_nhds (x := eφ θ φ)))
  simpa only [divergence_frame, divS, smul_dotProduct, smul_eq_mul, mul_add] using hh

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
