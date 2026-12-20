module

public import NullPenrose.Characteristic.ShearedBalance

/-!
# Variation of the inverse angular metric at the graph

The formula for the derivative of a graph Laplacian uses the inner
one-sided deformation. Differentiate the determinant and the metric
Hodge flux as functions of affine time, retaining the trace-free jump.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open Screen

namespace Screen

lemma det_affine {u v x : V3} (h : Frame u v x) (a b : ℝ) (D : Endo) :
    det x (a • ContinuousLinearMap.id ℝ V3 + b • D) =
      a ^ 2 + a * b * tr x D + b ^ 2 * det x D := by
  simp only [det, tr_eq h, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, add_dotProduct, smul_dotProduct,
    smul_eq_mul, h.hu, h.hv]
  ring

lemma proj_eq {x u : V3} (hu : u ⬝ᵥ x = 0) : tproj x u = u := by
  simp [tproj, hu]

lemma proj_trans {x u : V3} (hu : u ⬝ᵥ x = 0) (a b : ℝ) (D : Endo) :
    tproj x (trans (a • ContinuousLinearMap.id ℝ V3 + b • D) u) =
      a • u + b • tproj x (trans D u) := by
  have he : trans (a • ContinuousLinearMap.id ℝ V3 + b • D) u = a • u + b • trans D u := by
    ext i
    simp [trans, add_dotProduct, smul_dotProduct]
  rw [he, tproj, tproj, add_dotProduct, smul_dotProduct, smul_dotProduct, hu, smul_zero,
    zero_add, smul_eq_mul, smul_sub, smul_smul]
  abel

lemma star_sq {x u : V3} (hx : x ⬝ᵥ x = 1) (hu : u ⬝ᵥ x = 0) (A : Endo) (q : ℝ) :
    let p := tproj x (trans A u)
    Screen.star x A q u ⬝ᵥ u = (p ⬝ᵥ p) / q := by
  dsimp only [Screen.star, flux]
  rw [proj_eq hu, smul_dotProduct, tproj_dot_tan hu, ← trans_dot,
    ← tproj_dot_tan (tproj_tangent hx (trans A u)) (trans A u), smul_eq_mul]
  ring

lemma cylinder_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Base → X} (hf : ContDiff ℝ 1 f) (s : ℝ) (x : V3) :
    HasDerivAt (fun t => f (t, x)) (fderiv ℝ f (s, x) (1, 0)) s :=
  ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))

/-- Tracing the derivative of the pullback to a graph adds the single
contraction of the time derivative with its slope. -/
lemma divergence_graph {V : Base → V3} (hV : ContDiff ℝ 1 V)
    {T : V3 → ℝ} (hT : ContDiff ℝ 1 T) (θ φ : ℝ) :
    let x := nVec θ φ
    divS (fun y => V (T y, y)) θ φ = jdiv V (T x) θ φ +
      fderiv ℝ V (T x, x) (1, 0) ⬝ᵥ tgrad T x := by
  let x := nVec θ φ
  have hd (u : V3) : fderiv ℝ (fun y => V (T y, y)) x u =
      fderiv ℝ T x u • fderiv ℝ V (T x, x) (1, 0) + fderiv ℝ V (T x, x) (0, u) := by
    have hc := ((hT.differentiable one_ne_zero) x).hasFDerivAt.prodMk (hasFDerivAt_id x)
    have h : HasFDerivAt (fun y => V (T y, y))
        ((fderiv ℝ V (T x, x)).comp ((fderiv ℝ T x).prod (ContinuousLinearMap.id ℝ V3))) x :=
      ((hV.differentiable one_ne_zero) (T x, x)).hasFDerivAt.comp (f := fun y => (T y, y)) x hc
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    rw [show ((fderiv ℝ T x u, u) : Base) = fderiv ℝ T x u • ((1:ℝ), (0:V3)) + (0, u)
      by ext <;> simp, map_add, map_smul]
  dsimp only
  rw [divS, jdiv, hd, hd, (frameS θ φ).dot_eq _ (tgrad T _), tgrad_tan T _ (nVec_unit θ φ),
    tgrad_dot_eθ, tgrad_dot_eφ, add_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  dsimp only [x]
  ring

end Screen

namespace Smooth

variable {G : GraphCoframe} {F : Fields} (h : Smooth G.T G.u G.D F)
include h

lemma D_C1 (x : V3) : ContDiff ℝ 1 (fun t => G.D t x) :=
  (h.coframe.of_le (by norm_num) : ContDiff ℝ 1 _).comp (contDiff_id.prodMk contDiff_const)

lemma area_deriv (θ φ : ℝ) :
    let x := nVec θ φ
    HasDerivAt (fun t => G.q (t, x)) (2 * G.R x) (G.T x) := by
  let x := nVec θ φ
  let T := G.T x
  let A := fun s => Screen.tr x (G.D s x)
  let B := fun s => Screen.det x (G.D s x)
  have ha : ContDiff ℝ 1 A := tr_smooth contDiff_const (h.D_C1 x)
  have hb : ContDiff ℝ 1 B := det_smooth contDiff_const (h.D_C1 x)
  have ht : A T = 0 := G.trace_seam (θ, φ)
  have h₁ := (hasDerivAt_id' T).add_const (G.u x)
  have h₂ := (hasDerivAt_const T T).sub (hasDerivAt_id' T)
  have hd := (((h₁.pow 2).add
    ((h₁.mul h₂).mul ((ha.differentiable one_ne_zero) T).hasDerivAt))).add
    ((h₂.pow 2).mul ((hb.differentiable one_ne_zero) T).hasDerivAt)
  have he : G.q =ᶠ[𝓝 (T, x)] G.rawArea := by
    apply h.q_local (θ, φ)
    rw [G.graph]
    exact ⟨(G.hpos _ _).le, le_rfl⟩
  have hc : Tendsto (fun s => (s, x)) (𝓝 T) (𝓝 (T, x)) :=
    (continuous_id.prodMk continuous_const).tendsto T
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hc.eventually he] with s hs
    rw [hs, GraphCoframe.rawArea, GraphCoframe.C, innerMap, det_affine (frameS θ φ)]
    rfl
  · rw [G.R_eq, ht]
    dsimp only [T, x, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
    ring

lemma trans_deriv (θ φ : ℝ) {u : V3} (hu : u ⬝ᵥ nVec θ φ = 0) :
    let x := nVec θ φ
    HasDerivAt (fun s => tproj x (trans (G.C (s, x)) u))
      (u - tproj x (trans (G.seam x) u)) (G.T x) := by
  let x := nVec θ φ
  let T := G.T x
  have hd : ContDiff ℝ 1 (fun t => tproj x (trans (G.D t x) u)) :=
    contDiff_tproj contDiff_const (trans_smooth (h.D_C1 x) contDiff_const)
  have h₁ := ((hasDerivAt_id' T).add_const (G.u x)).smul_const u
  have h₂ := ((hasDerivAt_const T T).sub (hasDerivAt_id' T)).smul
    ((hd.differentiable one_ne_zero) T).hasDerivAt
  refine ((h₁.add h₂).congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall (fun s => proj_trans hu _ _ _)
  · simp [x, T, GraphCoframe.seam, sub_eq_add_neg]

lemma star_deriv (θ φ : ℝ) {u : V3} (hu : u ⬝ᵥ nVec θ φ = 0) :
    let x := nVec θ φ
    HasDerivAt (fun s => Screen.star x (G.C (s, x)) (G.q (s, x)) u ⬝ᵥ u)
      (-2 * (u ⬝ᵥ G.seam x u) / G.R x) (G.T x) := by
  have h₁ := h.trans_deriv θ φ hu
  have h₂ := h.area_deriv θ φ
  have hd := (hasDerivAt_dot h₁ h₁).div h₂ (G.q_pos _).ne'
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall fun _ => star_sq (nVec_unit _ _) hu _ _
  · rw [G.q_seam, G.C_seam, show G.R (nVec θ φ) • ContinuousLinearMap.id ℝ V3 =
      G.R (nVec θ φ) • ContinuousLinearMap.id ℝ V3 + (0 : ℝ) • G.seam (nVec θ φ) by simp,
      proj_trans hu, zero_smul, add_zero]
    simp only [smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
      tproj_dot_tan hu, smul_eq_mul, trans_dot, dotProduct_comm u (tproj _ _),
      dotProduct_comm u (G.seam _ _)]
    have hr := G.R_pos (nVec θ φ)
    field_simp
    ring

end Smooth

namespace LocalLaplacian

def field (G : GraphCoframe) : Base → V3 := G.J (fun z => G.k z.2)

lemma on_graph (G : GraphCoframe) (θ φ : ℝ) :
    field G (G.T (nVec θ φ), nVec θ φ) = G.k (nVec θ φ) := by
  let w := fun z : Base => G.k z.2
  let x := nVec θ φ
  change G.J w (G.T x, x) = G.k x
  rw [(frameS θ φ).decomp (G.J _ _), (frameS θ φ).decomp (G.k _),
    G.J_seam w _ _ (frameS θ φ).hux, G.J_seam w _ _ (frameS θ φ).hvx,
    G.J_tangent, G.k_tan (nVec_unit _ _)]

variable {G : GraphCoframe} {F : Fields} (h : Smooth G.T G.u G.D F)
include h

lemma regular : ContDiff ℝ 1 (field G) := G.J_C1 (h.k_C1.comp contDiff_snd) h.C_C1 h.q_C1

lemma radial_trace (θ φ : ℝ) :
    let x := nVec θ φ
    fderiv ℝ (field G) (G.T x, x) (1, 0) ⬝ᵥ G.k x =
      -2 * (G.k x ⬝ᵥ G.seam x (G.k x)) / G.R x := by
  let x := nVec θ φ
  have hd := hasDerivAt_dot (cylinder_deriv (regular h) (G.T x) x)
    (hasDerivAt_const (G.T x) (G.k x))
  rw [dotProduct_zero, add_zero] at hd
  have h₁ : HasDerivAt (fun s => field G (s, x) ⬝ᵥ G.k x)
      (-2 * (G.k x ⬝ᵥ G.seam x (G.k x)) / G.R x) (G.T x) := by
    change HasDerivAt (fun s => Screen.star x (G.C (s,x)) (G.q (s,x)) (G.k x) ⬝ᵥ G.k x)
      _ _
    exact h.star_deriv θ φ (G.k_tan (nVec_unit θ φ))
  exact hd.unique h₁

/-- Converting the fixed-level Laplacian to the graph Laplacian produces
the shear part of the moving correction. -/
theorem change (θ φ : ℝ) :
    let x := nVec θ φ
    G.divergence (fun z => G.k z.2) (G.T x) θ φ =
      lapS G.T θ φ / G.R x ^ 2 - 2 * G.k2 x / G.R x ^ 3 + 2 * G.bkk x := by
  have hc : ContDiff ℝ 1 (fun y => field G (G.T y, y)) :=
    (regular h).comp (G.hT.prodMk contDiff_id)
  have he := divergence_graph (regular h) G.hT θ φ
  dsimp only at he
  rw [divS_congr_S2 hc h.k_C1 (on_graph G),
    show tgrad G.T (nVec θ φ) = G.k (nVec θ φ) from rfl, radial_trace h] at he
  change divS (tgrad G.T) θ φ = _ at he
  rw [← lapS_div h.time] at he
  dsimp only [GraphCoframe.divergence]
  rw [G.q_seam, G.bkk_eq (nVec_unit θ φ), he]
  unfold field
  unfold GraphCoframe.k2
  have hr := G.R_pos (nVec θ φ)
  field_simp
  ring

end LocalLaplacian

namespace FittedMomentumCone

variable {K : FittedMomentumCone} (h : Smooth K.T K.u K.D K.fields)
include h

/-- The measured graph pressure agrees with the unreduced section-change
formula involving the inner shear and inner level Laplacian. -/
theorem graph_unreduced (ν θ φ : ℝ) :
    let x := nVec θ φ
    K.pg ν θ φ = K.levelP ν (K.T x) θ φ +
      K.divergence (fun z => K.k z.2) (K.T x) θ φ + 2 * K.wk x +
      K.k2 x / K.R x ^ 3 - 2 * K.bkk x := by
  dsimp only [pg]
  rw [LocalLaplacian.change h]
  have hr := K.R_pos (nVec θ φ)
  field_simp
  ring

end FittedMomentumCone

end

end NullPenrose.Characteristic.Momentum
