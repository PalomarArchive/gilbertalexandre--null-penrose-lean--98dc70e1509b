module

public import NullPenrose.Characteristic.ShearedLevel

/-!
# One-sided metric and connection data at the graph

The fixed-level derivative, the graph derivative, and the derivative in
affine time are kept separate. The coframe factorization identifies
the jump as trace-free and converts the matching of the connection
into an identity on the round tangent plane.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SkyTransport NullPenrose.AdaptedFrame
open NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open NullPenrose.ShearedComplete NullPenrose.Characteristic.RotRay

open Screen

namespace GraphCoframe

variable (G : GraphCoframe)

def seam (x : V3) : Endo := G.D (G.T x) x
def k (x : V3) : V3 := tgrad G.T x
def du (x : V3) : V3 := tgrad G.u x
def dR (x : V3) : V3 := G.k x + G.du x

lemma k_tan {x : V3} (hx : x ⬝ᵥ x = 1) : G.k x ⬝ᵥ x = 0 := tgrad_tan _ _ hx
lemma du_tan {x : V3} (hx : x ⬝ᵥ x = 1) : G.du x ⬝ᵥ x = 0 := tgrad_tan _ _ hx
lemma dR_tan {x : V3} (hx : x ⬝ᵥ x = 1) : G.dR x ⬝ᵥ x = 0 := by
  rw [dR, add_dotProduct, G.k_tan hx, G.du_tan hx, add_zero]

lemma C_seam (θ φ : ℝ) :
    let x := nVec θ φ
    G.C (G.T x, x) = G.R x • ContinuousLinearMap.id ℝ V3 := by
  dsimp only
  rw [G.C_graph, G.R_eq]

lemma q_seam (x : V3) : G.q (G.T x, x) = G.R x ^ 2 := by rw [R, G.r_sq]

lemma flux_seam (θ φ : ℝ) (w : V3) {v : V3} (hv : v ⬝ᵥ nVec θ φ = 0) :
    let x := nVec θ φ
    flux x (G.C (G.T x, x)) (G.q (G.T x, x)) w ⬝ᵥ v = (w ⬝ᵥ v) / G.R x := by
  dsimp only
  rw [flux, G.q_seam, G.C_seam, smul_dotProduct, tproj_dot_tan hv,
    smul_apply, ContinuousLinearMap.id_apply, smul_dotProduct,
    tproj_dot_tan hv, smul_eq_mul, smul_eq_mul]
  field_simp [(G.R_pos _).ne']

lemma J_seam (w : Base → V3) (θ φ : ℝ) {v : V3} (hv : v ⬝ᵥ nVec θ φ = 0) :
    let x := nVec θ φ
    G.J w (G.T x, x) ⬝ᵥ v = w (G.T x, x) ⬝ᵥ v := by
  dsimp only [J, Screen.star]
  rw [G.flux_seam θ φ _ hv, trans_dot, G.C_seam, smul_apply,
    ContinuousLinearMap.id_apply, smul_dotProduct, dotProduct_comm v, tproj_dot_tan hv,
    smul_eq_mul, mul_div_cancel_left₀ _ (G.R_pos _).ne']

lemma jump_seam (ω : ℝ × ℝ) (i j : Fin 2) :
    jump (G.ray ω) i j = -(G.seam (nVec ω.1 ω.2) (G.Uhat ω j) ⬝ᵥ G.Uhat ω i) := by
  have ht := (jump_entries (G.ray ω)).1
  rw [G.jump_eq] at ht ⊢
  rw [seam, ← G.graph ω]
  unfold Uhat
  fin_cases i <;> fin_cases j <;> simp [adj, block] at ht ⊢ <;> linarith

lemma trace_seam (ω : ℝ × ℝ) :
    Screen.tr (nVec ω.1 ω.2) (G.seam (nVec ω.1 ω.2)) = 0 := by
  have hh := (jump_entries (G.ray ω)).1
  rw [G.jump_seam, G.jump_seam] at hh
  rw [tr_eq (G.basis ω)]
  linarith

lemma jump_applied (ω : ℝ × ℝ) (i : Fin 2) :
    let x := nVec ω.1 ω.2
    jump (G.ray ω) 0 i * G.slopeT ω 0 + jump (G.ray ω) 1 i * G.slopeT ω 1 =
      -(G.k x ⬝ᵥ G.seam x (G.Uhat ω i)) := by
  dsimp only
  rw [G.jump_seam, G.jump_seam, (G.basis ω).dot_eq (G.k _), G.k_tan (nVec_unit _ _)]
  rw [k, tgrad_dot_tan (G.basis ω).hux, tgrad_dot_tan (G.basis ω).hvx, slopeT, slopeT]
  ring

end GraphCoframe

namespace Smooth

variable {G : GraphCoframe} {F : Fields} (h : Smooth G.T G.u G.D F)
include h

lemma angular_seam (θ φ : ℝ) (a v : V3) :
    let x := nVec θ φ
    fderiv ℝ G.C (G.T x, x) (0, a) v =
      fderiv ℝ G.u x a • v + fderiv ℝ G.T x a • G.seam x v := by
  dsimp only
  rw [← fderiv_slice ((h.C_C1.differentiable one_ne_zero) _)]
  change fderiv ℝ (innerMap G.u G.T G.D (G.T (nVec θ φ))) (nVec θ φ) a v = _
  rw [(G.din _ (mem_of_mem_nhds (G.hU θ φ))).fderiv]
  simp [GraphCoframe.seam]

lemma columns_seam (θ φ : ℝ) (v : V3) :
    let x := nVec θ φ
    columns G.C (G.T x, x) ⬝ᵥ v = G.du x ⬝ᵥ v + G.k x ⬝ᵥ G.seam x v := by
  dsimp only
  rw [columns_eq G.C _ (frameS θ φ), h.angular_seam, h.angular_seam,
    (frameS θ φ).dot_eq (G.du _) v, (frameS θ φ).dot_eq (G.k _) (G.seam _ v),
    G.du_tan (nVec_unit _ _), G.k_tan (nVec_unit _ _)]
  simp only [GraphCoframe.k, GraphCoframe.du, tgrad_dot_eθ, tgrad_dot_eφ,
    add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

lemma H_seam (θ φ : ℝ) {v : V3} (hv : v ⬝ᵥ nVec θ φ = 0) :
    let x := nVec θ φ
    G.H (G.T x, x) ⬝ᵥ v = (G.du x ⬝ᵥ v + G.k x ⬝ᵥ G.seam x v) / G.R x := by
  dsimp only [GraphCoframe.H]
  rw [G.flux_seam θ φ _ hv, h.columns_seam]

end Smooth

namespace Fields.Admissible

variable {G : GraphCoframe} {F : Fields} (h : F.Admissible G)
include h

lemma trace_seam (ω : ℝ × ℝ) (i : Fin 2) :
    let x := nVec ω.1 ω.2
    G.R x * ((F.Wout (G.T x) x - F.W (G.T x) x) ⬝ᵥ G.Uhat ω i) =
      -(G.k x ⬝ᵥ G.seam x (G.Uhat ω i)) := by
  have ht := h.trace ω i
  rw [G.jump_applied, Fields.outer, Fields.angular, project, project,
    G.graph, G.radius, ← G.R_eq] at ht
  dsimp only
  rw [sub_dotProduct]
  exact ht

lemma trace_tangent (ω : ℝ × ℝ) {v : V3} (hv : v ⬝ᵥ nVec ω.1 ω.2 = 0) :
    let x := nVec ω.1 ω.2
    G.R x * ((F.Wout (G.T x) x - F.W (G.T x) x) ⬝ᵥ v) =
      -(G.k x ⬝ᵥ G.seam x v) := by
  dsimp only
  rw [(G.basis ω).decomp v]
  simp only [hv, zero_smul, add_zero, map_add, map_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  linear_combination (v ⬝ᵥ G.Uhat ω 0) * h.trace_seam ω 0 +
    (v ⬝ᵥ G.Uhat ω 1) * h.trace_seam ω 1

end Fields.Admissible

end

end NullPenrose.Characteristic.Momentum
