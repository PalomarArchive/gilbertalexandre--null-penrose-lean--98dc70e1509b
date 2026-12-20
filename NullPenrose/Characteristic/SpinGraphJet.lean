module

public import NullPenrose.Characteristic.SpinGraph

/-!
# The angular coframe jet on the moving graph

Differentiate the actual graph restriction along great circles.
Combining that derivative with the first structure equations identifies
the graph correction, including the trace-free optical deformation.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

lemma tangent_curve {x a b : V3} (hb : b ⬝ᵥ x = 0) :
    HasDerivAt (fun t => tproj (gc x a t) b) (-(b ⬝ᵥ a) • x) 0 := by
  have hg := hasDerivAt_gc_zero x a
  have h := hasDerivAt_const (0:ℝ) b
  refine (h.sub ((hasDerivAt_dot h hg).smul hg)).congr_deriv ?_
  simp [gc_zero, hb]

namespace Data

variable (D : Data)

lemma graph_trace {x : V3} (hx : x ∈ S2) : Screen.tr x (D.V (D.graph x)) = 2 := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  let ω := (θ,φ)
  have he : block (axes ω) (D.V (D.graph (nVec θ φ))) =
      skyBlock (radial D.Q) ω (D.T (nVec θ φ)) :=
    (D.polar.block_velocity ω ⟨(D.pencil ω).time.le, le_rfl⟩).trans
      ((D.pencil ω).ray_V le_rfl)
  rw [tr_block (axes_frame (θ,φ)), he]
  exact D.norm ω

lemma graph_direction {x a : V3} (ha : a ⬝ᵥ x = 0) :
    HasDerivAt (fun t => D.graph (gc x a t)) (D.slope x ⬝ᵥ a, a) 0 := by
  have hg := hasDerivAt_gc_zero x a
  have hd := ((D.time.differentiable (by norm_num)) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hg (gc_zero x a).symm
  rw [slope, tgrad_dot_tan ha]
  exact hd.prodMk hg

lemma graph_change {x a b : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0)
    (hu : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ x = 0) :
    tproj x (fderiv ℝ D.frameE (D.graph x) (D.slope x ⬝ᵥ a, a) b) =
      (tgrad D.R x ⬝ᵥ a) • b := by
  have hg := ((D.frameE_C2.differentiable (by norm_num)) (D.graph x)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (D.graph_direction ha) (by rw [gc_zero])
  have hR := ((D.size.differentiable (by norm_num)) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x a) (gc_zero x a).symm
  have hb' := tangent_curve (a := a) hb
  have hh := (hg.clm_apply hb').unique ((hR.smul hb').congr_of_eventuallyEq
    (Eventually.of_forall (fun t => by
      have hxt := gc_unit hx hu ((dotProduct_comm _ _).trans ha) t
      exact D.graph_frame hxt (tproj_tangent hxt b))))
  have hn : D.frameE (D.graph x) x = 0 :=
    (D.frameE_plane (z := D.graph x) hx).normal
  simp only [Function.comp_apply, gc_zero, map_smul, hn, smul_zero,
    Screen.proj_eq hb, add_zero] at hh
  have hxx : tangentMap x x = 0 := by
    simp [tangentMap_apply, tproj, show x ⬝ᵥ x = 1 from hx]
  have hbb : tangentMap x b = b := (tangentMap_apply _ _).trans (Screen.proj_eq hb)
  rw [hh, ← tangentMap_apply, map_add, map_smul, map_smul, map_smul, hxx, hbb,
    smul_zero, smul_zero, zero_add, tgrad_dot_tan ha]

lemma screen_graph {x a b : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0)
    (hu : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ x = 0) :
    D.screenDerivative (D.graph x) a b =
      (tgrad D.R x ⬝ᵥ a) • b - (D.slope x ⬝ᵥ a) • D.V (D.graph x) b +
      (D.R x * D.eta (D.graph x) a) • crossProduct x b := by
  have h := D.graph_change hx ha hu hb
  have hV : tangentMap x (fderiv ℝ D.frameE (D.graph x) (1,0) b) = D.V (D.graph x) b :=
    (tangentMap_apply _ _).trans (D.V_eq_derivative (D.graph x) hb).symm
  have hd : ((D.slope x ⬝ᵥ a, a) : Base) =
      (D.slope x ⬝ᵥ a) • ((1,0) : Base) + (0,a) := by simp
  rw [hd, map_add, map_smul, add_apply, smul_apply, ← tangentMap_apply, map_add, map_smul, hV,
    tangentMap_apply] at h
  rw [screenDerivative, D.graph_frame hx hb, map_smul, smul_smul, mul_comm _ (D.R x), ← h]
  simp only [show (D.graph x).2 = x from rfl, add_sub_cancel_left]

theorem graph_flux {x u v : V3} (F : Frame u v x) :
    D.R x • D.H (D.graph x) =
      tgrad D.R x + dual (D.V (D.graph x)) (D.slope x) - (2:ℝ) • D.slope x := by
  have hx : x ∈ S2 := F.hxx
  have h := D.screen_symm (D.graph_point hx) (a := u) (b := v) F.hux F.hvx
  rw [D.screen_graph hx F.hux F.hu F.hvx, D.screen_graph hx F.hvx F.hv F.hux,
    eta, eta, show (D.graph x).2 = x from rfl, turn_left F, turn_right F, turn_u F, turn_v F] at h
  have tr := D.graph_trace hx
  rw [Screen.tr_eq F] at tr
  have ht : PlaneMap x (D.V (D.graph x)) := D.V_plane (z := D.graph x) hx
  have hH : D.H (D.graph x) ⬝ᵥ x = 0 := D.H_tan (z := D.graph x) hx
  have hk := D.slope_tan hx
  refine Horizon.tangent_ext F ?_ ?_ ?_ ?_
  · rw [smul_dotProduct, hH, smul_zero]
  · rw [sub_dotProduct, add_dotProduct, smul_dotProduct, tgrad_tan D.R _ hx,
      (plane_dual ht).tangent, hk, smul_zero, add_zero, sub_zero]
  · have h₁ := congrArg (fun y => y ⬝ᵥ v) h
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul,
      F.huv, F.hv] at h₁
    rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, dual_dot, F.dot_eq (D.V _ u) (D.slope _), hk]
    linear_combination -(D.slope x ⬝ᵥ u) * tr - h₁
  · have h₂ := congrArg (fun y => y ⬝ᵥ u) h
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul,
      dotProduct_comm v u, F.huv, F.hu] at h₂
    rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, dual_dot, F.dot_eq (D.V _ v) (D.slope _), hk]
    linear_combination -(D.slope x ⬝ᵥ v) * tr + h₂

lemma graph_flux_dot {x u v : V3} (F : Frame u v x) (a : V3) :
    D.R x * (D.H (D.graph x) ⬝ᵥ a) =
      tgrad D.R x ⬝ᵥ a + D.V (D.graph x) a ⬝ᵥ D.slope x - 2 * (D.slope x ⬝ᵥ a) := by
  have h := congrArg (fun y => y ⬝ᵥ a) (D.graph_flux F)
  simpa only [smul_dotProduct, sub_dotProduct, add_dotProduct, smul_eq_mul, dual_dot] using h

lemma delay_gradient (x : V3) :
    tgrad D.R x = D.slope x + tgrad D.polar.u x := by
  have hr : (fun y => D.polar.T y + D.polar.u y) = D.R := by
    funext y
    change D.T y + (D.R y - D.T y) = _
    ring
  have h := congrFun (tgrad_add D.polar.fittedOptics.hT D.polar.fittedOptics.hu) x
  rw [show (fun y => D.polar.fittedOptics.T y + D.polar.fittedOptics.u y) = D.R from hr] at h
  exact h

lemma Z_flux {x u v : V3} (F : Frame u v x) (a : V3) :
    D.Z x ⬝ᵥ a = D.twist (D.graph x) ⬝ᵥ a - D.H (D.graph x) ⬝ᵥ a +
      2 * (tgrad D.polar.u x ⬝ᵥ a) / D.R x := by
  have h := D.graph_flux_dot F a
  rw [D.delay_gradient, add_dotProduct] at h
  rw [Z, graphW, D.radius_eq F.hxx, D.delay_gradient, add_dotProduct, sub_dotProduct,
    smul_dotProduct, smul_dotProduct, dual_dot, smul_eq_mul, smul_eq_mul, add_dotProduct]
  field_simp [(D.hR _ F.hxx).ne']
  linarith only [h]

namespace Admissible

variable {D} {ν : ℝ} (h : D.Admissible ν)

lemma Z_dot (θ φ : ℝ) {a : V3} (ha : a ⬝ᵥ nVec θ φ = 0) :
    h.physical.fitted.Z (nVec θ φ) ⬝ᵥ a = D.Z (nVec θ φ) ⬝ᵥ a := by
  let K := h.physical.fitted
  let x := nVec θ φ
  have hr : D.R x = K.R x := (D.radius_eq (nVec_dot_self θ φ)).symm
  have h₁ := K.data.trace_tangent (θ,φ) ha
  have h₂ := h.physical.fitted_smooth.H_seam θ φ ha
  rw [D.Z_flux (frameS θ φ) a, twist, show (D.graph x).2 = x from rfl, tproj_dot_tan ha]
  change K.Z x ⬝ᵥ a = K.fields.W (K.T x) x ⬝ᵥ a - K.H (K.T x,x) ⬝ᵥ a +
    2 * (K.du x ⬝ᵥ a) / D.R x
  change K.H (K.T x,x) ⬝ᵥ a = (K.du x ⬝ᵥ a + K.k x ⬝ᵥ K.seam x a) / K.R x at h₂
  change K.R x * ((K.fields.Wout (K.T x) x - K.fields.W (K.T x) x) ⬝ᵥ a) =
    -(K.k x ⬝ᵥ K.seam x a) at h₁
  rw [sub_dotProduct] at h₁
  rw [FittedMomentumCone.Z, add_dotProduct, tproj_dot_tan ha, smul_dotProduct, smul_eq_mul,
    hr, h₂]
  field_simp [(K.R_pos x).ne']
  linarith only [h₁]

lemma Z_eq (θ φ : ℝ) : h.physical.fitted.Z (nVec θ φ) = D.Z (nVec θ φ) :=
  Horizon.tangent_ext (frameS θ φ) (h.physical.fitted.Z_tan (nVec_dot_self _ _))
    (D.Z_tan (nVec_dot_self _ _)) (h.Z_dot θ φ (frameS θ φ).hux)
      (h.Z_dot θ φ (frameS θ φ).hvx)

end Admissible

end Data

end Horizon

end

end NullPenrose.ShearedFit
