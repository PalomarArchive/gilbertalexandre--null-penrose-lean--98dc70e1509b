module

public import NullPenrose.ShearedComplete.MetricPressure
public import NullPenrose.Uniformization.FGNullGauge
public import NullPenrose.Uniformization.FGReadings

/-!
# Matching physical endpoint geometry

A common terminal metric fixes the uniformized radius. Match the two null
expansions and the affine normal connection in one freely boosted null
pair. The boost disappears from the normalized connection and the product
of the expansions. Cross-focusing supplies the transverse pressure from
its initial value. These data give the invariant boundary theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone


namespace LastCut

open Screen (Base)



open NullPenrose.AdaptedFrame
open NullPenrose.ShearedFit.Tensor
open Data

variable {A : Data} {B : A.Atlas} {z : ℝ}

/-- Connection in the affine gauge, corrected for the slope of the
terminal graph. The logarithmic radius term enters only after normalizing
by the outgoing expansion. -/
def affineConnection (S : ScreenMetric) (W : Base → V3) (x : V3) : V3 :=
  let Y := (S.T x,x)
  let k := tgrad S.T x
  tproj x (W Y) - (1/(2*S.R x ^ 2)) • tproj x (dual (ShearedFit.radial S.q Y) k)

lemma rawZ_pair (S : ScreenMetric) (W : Base → V3) (x u : V3) (hu : x ⬝ᵥ u = 0) :
    S.rawZ W x ⬝ᵥ u = affineConnection S W x ⬝ᵥ u + fderiv ℝ S.R x u / S.R x := by
  have h : u ⬝ᵥ x = 0 := (dotProduct_comm _ _).trans hu
  change (affineConnection S W x + (1/S.R x) • tgrad S.R x) ⬝ᵥ u = _
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,tgrad_dot_tan h]
  ring

lemma Z_pair (hn : A.IsNull) : ∀ᶠ p in collar, ∀ v : V3, p.2 ⬝ᵥ v = 0 →
    A.Z p ⬝ᵥ v = A.w p ⬝ᵥ v - fderiv ℝ A.theta p (0,v) / A.theta p := by
  have he := eventually_all.mpr fun i =>
    da_log i (theta_order hn).left
      (fun x => by rw [theta_wall hn]; exact div_ne_zero (by norm_num) A.length.ne')
  filter_upwards [he] with p h v hv
  have hx : (fun i => da i (fun q => Real.log (A.theta q)) p) =
      (A.theta p)⁻¹ • (fun i => da i A.theta p) := by
    ext i
    rw [h]
    simp [div_eq_mul_inv,mul_comm]
  rw [Data.Z,hx,sub_dotProduct,smul_dotProduct,smul_eq_mul,da_dot hv]
  ring

/-- Matching of the induced metric and the two normal derivatives
on the common 2-surface, in one normalized null pair. -/
structure Matching (C : B.Coordinates z) (S : ScreenMetric)
    (W : Base → V3) (p : Base → ℝ) (σ : Scalar) : Prop where
  boost : ∀ x, DifferentiableAt ℝ σ (cut z x) ∧ 0 < σ (cut z x)
  angular : ∀ x u v, pt x ⬝ᵥ u = 0 → pt x ⬝ᵥ v = 0 →
    let y := pt (B.angle z x)
    let d := fderiv ℝ C.F (pt x)
    A.physical (A.atGraph (cut z x)) (fderiv ℝ A.atGraph (cut z x) (0,u))
      (fderiv ℝ A.atGraph (cut z x) (0,v)) =
      d u ⬝ᵥ S.q (S.T y,y) (d v)
  outgoing : ∀ x, A.mean (σ • A.ell) (cut z x) = 2 / S.R (pt (B.angle z x))
  incoming : ∀ θ φ, S.rawPg W p θ φ =
    A.mean (σ⁻¹ • A.inward) (B.point z (skyPt (θ,φ)))
  connection : ∀ x v, pt x ⬝ᵥ v = 0 →
    A.normalForm (σ • A.ell) (σ⁻¹ • A.inward) (cut z x) v =
      affineConnection S W (pt (B.angle z x)) ⬝ᵥ fderiv ℝ C.F (pt x) v

lemma terminal_pair (S : ScreenMetric) (y : Sph) (u v : V3)
    (hu : pt y ⬝ᵥ u = 0) (hv : pt y ⬝ᵥ v = 0) :
    u ⬝ᵥ S.q (S.T (pt y),pt y) v = S.R (pt y) ^ 2 * (u ⬝ᵥ v) := by
  obtain ⟨θ,φ,he⟩ := exists_nVec_eq (pt_dot_self y)
  have h := axes_frame (θ,φ)
  rw [← he] at hu hv ⊢
  rw [dotProduct_comm] at hu hv
  have hs := S.graph (θ,φ)
  unfold skyBlock at hs
  rw [Tilt.project_dot h hu,Tilt.project_dot h hu,block_apply h _ hv,hs,
    smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]

lemma chart_diff (C : B.Coordinates z) (x : Sph) : DifferentiableAt ℝ C.F (pt x) :=
  (C.hF.smooth x).differentiableAt (by norm_num)

lemma chart_tangent (C : B.Coordinates z) (x : Sph) (v : V3)
    (hv : pt x ⬝ᵥ v = 0) :
    pt (B.angle z x) ⬝ᵥ fderiv ℝ C.F (pt x) v = 0 :=
  sphere_derivative (B.angle z) (chart_diff C) C.map x v hv

lemma chart_regular (C : B.Coordinates z) (x : Sph) : ∃ v : V3,
    pt x ⬝ᵥ v = 0 ∧ fderiv ℝ C.F (pt x) v ≠ 0 := by
  obtain ⟨θ,φ,h⟩ := exists_nVec_eq (pt_dot_self x)
  have hf : Frame (eθ θ φ) (eφ θ φ) (pt x) := h ▸ frameS θ φ
  refine ⟨eθ θ φ, (dotProduct_comm _ _).trans hf.hux, ?_⟩
  intro hn
  have hc := C.hF.positive x _ _ hf
  simp [hn,triple_apply] at hc

lemma radius_pos (B : A.Atlas) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x, 0 < B.radius z x := by
  obtain ⟨_,_,h⟩ := B.aligned
  filter_upwards [h,self_mem_nhdsWithin] with z hz ht x
  exact div_pos (mul_pos A.length (hz.1 x).1) ht

namespace Matching

variable {C : B.Coordinates z} {S : ScreenMetric} {W : Base → V3}
    {p : Base → ℝ} {σ : Scalar} (h : Matching C S W p σ)

include h in
theorem radius (hr : ∀ x, 0 < B.radius z x) (y : Sph) : S.R (pt y) = B.radius z y := by
  obtain ⟨x,rfl⟩ := (B.angle z).surjective y
  obtain ⟨v,hv,hd⟩ := chart_regular C x
  have hu := chart_tangent C x v hv
  have he := h.angular x v v hv hv
  dsimp only at he
  rw [terminal_pair S _ _ _ hu hu,C.metric x v v hv hv] at he
  have hn := (dotProduct_self_eq_zero.not.mpr hd)
  have hsq := mul_right_cancel₀ hn he
  exact ((sq_eq_sq₀ (hr _).le (S.hR _ (pt_dot_self _)).le).mp hsq).symm

lemma log_derivative {σ θ : Scalar} {R : V3 → ℝ}
    (hR : ContDiff ℝ 2 R) (h : ∀ x, σ (cut z x) * θ (cut z x) =
      2 / R (pt (B.angle z x))) (hpos : ∀ x : Sph, 0 < R (pt x))
    (x : Sph) (hs : DifferentiableAt ℝ σ (cut z x))
    (ht : DifferentiableAt ℝ θ (cut z x)) (hs' : 0 < σ (cut z x))
    (ht' : 0 < θ (cut z x)) (v : V3) (hv : pt x ⬝ᵥ v = 0) :
    fderiv ℝ σ (cut z x) (0,v) / σ (cut z x) +
      fderiv ℝ θ (cut z x) (0,v) / θ (cut z x) +
      fderiv ℝ R (pt (B.angle z x)) (fderiv ℝ C.F (pt x) v) / R (pt (B.angle z x)) = 0 := by
  let f : Scalar := R ∘ C.F ∘ Prod.snd
  have hf := (hR.differentiable (by norm_num) (C.F (pt x))).hasFDerivAt.comp (cut z x)
    (f := C.F ∘ Prod.snd) ((chart_diff C x).hasFDerivAt.comp (cut z x)
      (f := Prod.snd) hasFDerivAt_snd)
  have Hg := (hs.hasFDerivAt.mul ht.hasFDerivAt).mul hf
  have he (y : Sph) : ((σ * θ) * f) (cut z y) = 2 := by
    change σ (cut z y) * θ (cut z y) * R (C.F (pt y)) = 2
    rw [h,C.map,div_mul_cancel₀ _ (hpos _).ne']
  have hu := tangent_derivative (f := (σ * θ) * f) Hg.differentiableAt
    (fun y => (he y).trans (he x).symm) hv
  rw [Hg.fderiv] at hu
  simp only [ContinuousLinearMap.comp_apply,show (ContinuousLinearMap.snd ℝ ℝ V3) (0,v) = v from rfl,
    _root_.add_apply,_root_.smul_apply,smul_eq_mul, Function.comp_apply,
    Pi.mul_apply] at hu
  simp only [show (cut z x).2 = pt x from rfl,C.map] at hu
  have hx := hpos (B.angle z x)
  field_simp
  linarith

theorem transformed (B : A.Atlas) (hn : A.IsNull) :
    ∀ᶠ z in 𝓝[>] 0, ∀ {C : B.Coordinates z} {S W p σ}, Matching C S W p σ →
      (∀ x, S.R (pt x) = B.radius z x) ∧
      (∀ x v, pt x ⬝ᵥ v = 0 →
        A.Z (cut z x) ⬝ᵥ v = S.rawZ W (pt (B.angle z x)) ⬝ᵥ fderiv ℝ C.F (pt x) v) ∧
      ∀ θ φ, let q := B.point z (skyPt (θ,φ))
        S.rawPg W p θ φ = B.radius z (skyPt (θ,φ)) *
          (A.mean A.ell q * A.mean A.inward q / 2) := by
  have H := eventually_collar.mp ((expansion_scale hn).and ((normalForm_scale hn).and
    ((theta_order hn).left.differentiable.and ((theta_positive hn).and
      ((Z_pair hn).and A.mean_null)))))
  filter_upwards [H,radius_pos B] with z h hr C S W p σ M
  have he (x : Sph) := (h x).1 σ (M.boost x).1 (M.boost x).2
  have hn' (x : Sph) : σ (cut z x) * A.theta (cut z x) = 2 / S.R (pt (B.angle z x)) :=
    (he x).1.symm.trans (M.outgoing x)
  refine ⟨M.radius hr,?_,?_⟩
  · intro x v hv
    obtain ⟨_,hf,hd,ht,hz,_⟩ := h x
    have hh := log_derivative (C := C) S.size hn' (fun y => S.hR _ (pt_dot_self y)) x
      (M.boost x).1 hd (M.boost x).2 ht v hv
    rw [hz v hv, rawZ_pair _ _ _ _ (chart_tangent C x v hv),← M.connection x v hv,
      hf σ (M.boost x).1 (M.boost x).2 v hv]
    linarith
  · intro θ φ
    let x := (B.angle z).symm (skyPt (θ,φ))
    have hθ := hn' x
    rw [M.radius hr, show B.angle z x = skyPt (θ,φ) from (B.angle z).apply_symm_apply _] at hθ
    rw [M.incoming]
    change A.mean (σ⁻¹ • A.inward) (cut z x) = B.radius z (skyPt (θ,φ)) *
      (A.mean A.ell (cut z x) * A.mean A.inward (cut z x) / 2)
    rw [(he x).2,(h x).2.2.2.2.2.1]
    have hs := (M.boost x).2
    have ht := hr (skyPt (θ,φ))
    rw [eq_div_iff ht.ne'] at hθ
    field_simp
    linear_combination -A.mean A.inward (cut z x) * hθ

end Matching
/-- Input on the finite side consists of the screen metric, connection,
null energy and initial transverse expansion. Cross-focusing evolves this
last scalar from the initial screen to the terminal graph. -/
structure StripMatch (B : A.Atlas) (z a : ℝ) (S : ScreenMetric)
    (W : Base → V3) (e : Base → ℝ) (p₀ : V3 → ℝ) : Prop where
  regular : ContDiff ℝ 1 W
  matter : Continuous e
  initial : Continuous p₀
  dominant : S.Dominant W e
  trapped : ∀ x ∈ S2, 0 ≤ p₀ x
  horizon : S.aC = a
  match_cut : ∃ (C : B.Coordinates z) (σ : Scalar),
    Matching C S W (S.prescribed W e p₀ A.nu) σ

theorem StripMatch.compatible (B : A.Atlas) (hn : A.IsNull) :
    ∀ᶠ z in 𝓝[>] 0, ∀ {a S W e p₀}, StripMatch B z a S W e p₀ →
      Compatible B z a S W e (S.prescribed W e p₀ A.nu) := by
  filter_upwards [Matching.transformed B hn] with z hf a S W e p₀ h
  let p := S.prescribed W e p₀ A.nu
  have hp := S.prescribed_cont W e p₀ h.regular h.matter h.initial A.nu
  have h₀ : ∀ x ∈ S2, 0 ≤ p (0,x) := by
    intro x hx
    rw [show p (0,x) = p₀ x from S.prescribed_initial W e p₀ A.nu x]
    exact h.trapped x hx
  have hc := S.prescribed_cross W e p₀ h.regular h.matter A.nu
  obtain ⟨C,σ,hm⟩ := h.match_cut
  obtain ⟨hr,hw,ht⟩ := hf hm
  refine ⟨h.regular,h.matter,hp,h.dominant,h₀,hc,h.horizon,C,?_,?_,?_⟩
  · intro x
    obtain ⟨θ,φ,he⟩ := exists_nVec_eq (pt_dot_self x)
    rw [← hr,← he]
    exact S.induced_size W e p h.regular h.matter hp h.dominant h₀ θ φ
  · intro x v hv
    rw [hw x v hv]
    obtain ⟨θ,φ,he⟩ := exists_nVec_eq (pt_dot_self (B.angle z x))
    rw [← he]
    exact congrArg (fun w => w ⬝ᵥ fderiv ℝ C.F (pt x) v)
      (S.graph_connection W e p h.regular h.matter hp h.dominant h₀ (θ,φ)).symm
  · intro θ φ
    exact (S.graph_pressure W e p h.regular h.matter hp h.dominant h₀ _
      A.nu (S.intrinsicGauss_eq _) hc θ φ).trans (ht θ φ)

theorem StripMatch.boundary (hn : A.IsNull) {a : ℝ} (ha : 0 < a)
    {S : ℝ → ScreenMetric} {W : ℝ → Base → V3} {e : ℝ → Base → ℝ} {p₀ : ℝ → V3 → ℝ}
    (hc : ∀ᶠ z in 𝓝[>] (0:ℝ), StripMatch B z a (S z) (W z) (e z) (p₀ z)) :
    Integrable (aspect A) skyProb ∧ Integrable (fun w => aspect A w • dir w) skyProb ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a ^ 2) ≤ A.boundaryEnergy ∧
    ∀ τ, atCoefficient A.L (aspect A) (fun z =>
      observable (S z) (W z) ((S z).prescribed (W z) (e z) (p₀ z) A.nu) A.L τ) := by
  apply geometric_boundary (B := B) (S := S) (W := W) (e := e)
    (p := fun z => (S z).prescribed (W z) (e z) (p₀ z) A.nu) hn ha
  filter_upwards [hc, StripMatch.compatible B hn] with z hz h
  exact h hz

end LastCut

end NullPenrose.Uniformization.FG
end
