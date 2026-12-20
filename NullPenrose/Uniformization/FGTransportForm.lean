module

public import NullPenrose.Uniformization.FGTransportGauss

/-!
# Transport of the connection one-form

A matching one-form is specified by its pullback on tangent vectors.
Its squared norm and divergence then agree with the two fitted-sky
measurements. In dimension two the derivative of the radius cancels
the trace contribution of the conformal connection.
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
open Matrix

/-- Tangential differential with both connection and inverse radius terms. -/
def formMap (y h w : V3) (D : V3 →L[ℝ] V3) : V3 →ₗ[ℝ] V3 where
  toFun v := project y (D v) + skew h v w - (h ⬝ᵥ v) • w
  map_add' a b := by
    simp only [map_add,skew_apply,add_dotProduct,dotProduct_add,add_smul,smul_add]
    abel
  map_smul' s a := by
    simp only [map_smul,skew_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul,RingHom.id_apply]
    module

lemma formMap_apply (y h w : V3) (D : V3 →L[ℝ] V3) (v : V3) :
    formMap y h w D v = project y (D v) + skew h v w - (h ⬝ᵥ v) • w := rfl

lemma formMap_trace {y a b h : V3} (F : Frame a b y) (ht : y ⬝ᵥ h = 0)
    (w : V3) (D : V3 →L[ℝ] V3) :
    formMap y h w D a ⬝ᵥ a + formMap y h w D b ⬝ᵥ b = D a ⬝ᵥ a + D b ⬝ᵥ b := by
  have ha : y ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans F.hux
  have hb : y ⬝ᵥ b = 0 := (dotProduct_comm _ _).trans F.hvx
  have hg := F.dot_eq h w
  rw [dotProduct_comm h y,ht,zero_mul,add_zero] at hg
  simp only [formMap_apply,skew_apply,sub_dotProduct,add_dotProduct,smul_dotProduct,
    project_left ha,project_left hb,smul_eq_mul,F.hu,F.hv,dotProduct_comm a w,dotProduct_comm b w]
  linear_combination 2 * hg

namespace Chart

variable {A : Data} {z : ℝ} {M : RoundMetric}
variable (C : Chart A z M)

/-- Trace of a tangent operator after transport by the isometry. -/
lemma trace_natural {x : Sph} {a b : V3} (F : Frame a b (C.y (cut z x)))
    (T : V3 →ₗ[ℝ] V3) (V : J → V3) (c : ℝ)
    (ht : ∀ i, pt x ⬝ᵥ V i = 0)
    (he : ∀ i, C.push (cut z x) (V i) = c • T (C.b i (cut z x))) :
    ∑ i, V i i = c * (T a ⬝ᵥ a + T b ⬝ᵥ b) := by
  let p := cut z x
  obtain ⟨u,hu,ha⟩ := C.push_surjective x ((dotProduct_comm _ _).trans F.hux)
  obtain ⟨v,hv,hb⟩ := C.push_surjective x ((dotProduct_comm _ _).trans F.hvx)
  have hd (i : J) : V i = (C.push p (V i) ⬝ᵥ a) • u + (C.push p (V i) ⬝ᵥ b) • v := by
    apply C.push_injective x (ht i)
    · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hu,hv,smul_zero,smul_zero,add_zero]
    rw [map_add,map_smul,map_smul,ha,hb]
    exact plane_decompose F (C.push_tan x _)
  have hsum (y w : V3) (h : C.push p w = y) :
      ∑ i, (C.push p (V i) ⬝ᵥ y) * w i = c * (T y ⬝ᵥ y) := by
    calc
      _ = (c • T (C.push p w)) ⬝ᵥ y := by
        rw [push_sum,map_sum,Finset.smul_sum,sum_dotProduct]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul,show C.push p (V i) = _ from he i,smul_dotProduct,smul_dotProduct,
            smul_dotProduct,smul_eq_mul,smul_eq_mul,smul_eq_mul]
          ring
      _ = _ := by rw [h,smul_dotProduct,smul_eq_mul]
  rw [mul_add,← hsum a u ha,← hsum b v hb,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun (hd i) i

/-- A target one-form agreeing with the physical normal connection
under the cotangent pullback. No differentiated comparison is required. -/
structure Form (C : Chart A z M) (W : V3 → V3) : Prop where
  smooth : ContDiff ℝ 1 W
  tangent : ∀ y : Sph, pt y ⬝ᵥ W (pt y) = 0
  pullback : ∀ x v, pt x ⬝ᵥ v = 0 →
    A.Z (cut z x) ⬝ᵥ v = W (pt (C.φ x)) ⬝ᵥ fderiv ℝ C.F (pt x) v

/-- The constant physical scale on the compact source metric. -/
def factor (A : Data) (z : ℝ) : ℝ := A.L ^ 2 / z ^ 2

namespace Form
variable {C : Chart A z M} {W : V3 → V3} (H : C.Form W)
include H

lemma dual (x : Sph) :
    C.carry A.dualZ (cut z x) = (factor A z / C.r (cut z x)) • W (C.y (cut z x)) := by
  let p := cut z x
  have hw : C.y p ⬝ᵥ W (C.y p) = 0 := by rw [C.y_eq]; exact H.tangent _
  apply sub_eq_zero.mp
  refine C.push_ext x ?_ (fun i => ?_)
  · rw [carry,dotProduct_sub,C.push_tan,dotProduct_smul,hw,smul_zero,sub_zero]
  have ht : pt x ⬝ᵥ dir i p = 0 := project_tan x _
  have hp : C.carry A.dualZ p ⬝ᵥ C.b i p = factor A z * (A.Z p ⬝ᵥ dir i p) := by
    rw [carry,← C.push_dir,C.push_pair x (C.regular.raisedTan x) ht,A.Q_move,
      C.regular.raised]
    rfl
  have hr := C.r_pos x
  rw [sub_dotProduct,hp,H.pullback x _ ht,smul_dotProduct,b,e_eq,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,C.y_eq]
  dsimp only [p]
  field_simp
  ring

theorem norm_target (x : Sph) :
    let p := cut z x
    A.Z p ⬝ᵥ A.qInv p *ᵥ A.Z p = (W (C.y p) ⬝ᵥ W (C.y p)) / C.r p ^ 2 := by
  dsimp only
  have hz := C.regular.positive
  have hL := A.length
  have hr := C.r_pos x
  have he := C.push_pair x (C.regular.raisedTan x) (C.regular.raisedTan x)
  have h := H.dual x
  unfold carry at h
  rw [h,C.regular.raised,smul_dotProduct,dotProduct_smul,dotProduct_comm (A.dualZ _),
    smul_eq_mul,smul_eq_mul,factor] at he
  rw [Data.qInv,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  change z ^ 2 / A.L ^ 2 * (A.Z (cut z x) ⬝ᵥ A.dualZ (cut z x)) = _
  field_simp at he ⊢
  linarith

/-- Covariant derivative of the transported dual. -/
lemma transport_dual (x : Sph) (i : J) :
    let p := cut z x
    C.push p (A.cov i A.dualZ p) =
      (factor A z / C.r p ^ 2) • formMap (C.y p) (C.grad p) (W (C.y p))
        (fderiv ℝ W (C.y p)) (C.b i p) := by
  dsimp only
  let p := cut z x
  let a (q : X) := factor A z / C.r q
  let v (q : X) := W (C.y q)
  have hd : DifferentiableAt ℝ a p :=
    by
      have hr : DifferentiableAt ℝ C.r p := C.r_diff x
      have hn : C.r p ≠ 0 := (C.r_pos x).ne'
      unfold a
      fun_prop
  have hdw := H.smooth.differentiable one_ne_zero
  have hv : DifferentiableAt ℝ v p := (hdw _).comp p (C.y_diff x)
  have he : DifferentiableAt ℝ (fun q => a q • v q) p := hd.smul hv
  have hv' : dv i v p = fderiv ℝ W (C.y p) (C.e i p) := dv_comp (hdw _) (C.y_diff x) i
  have ha : da i a p = -(a p * (C.grad p ⬝ᵥ C.e i p)) := by
    have hr := C.r_pos x
    have h : da i (fun q => a q * C.r q) p = 0 :=
      da_const_on_sphere (x := x) (z := z) (hd.mul (C.r_diff x)) (fun y => by
        simp only [a,Pi.mul_apply]
        rw [div_mul_cancel₀ _ (C.r_pos y).ne',div_mul_cancel₀ _ hr.ne']) i
    rw [da_mul hd (C.r_diff x),C.dr] at h
    apply mul_right_cancel₀ hr.ne'
    dsimp [p]
    linear_combination h
  have ht : C.y p ⬝ᵥ v p = 0 := by unfold v; rw [C.y_eq]; exact H.tangent _
  have h₁ := C.regular.raisedDiff x
  rw [← C.carry_connection h₁ (C.regular.raisedTan x),
    C.pull_congr (C.carry_diff h₁) he H.dual,pull,dv_smul hd hv,hv',ha,map_add,
    map_smul,map_smul,project_eq ht,map_smul,b,map_smul,formMap_apply]
  have hr := (C.r_pos x).ne'
  have h₂ : factor A z / C.r p ^ 2 * C.r p = a p := by
    unfold a p
    field_simp
  rw [smul_smul,h₂]
  dsimp only [p,v]
  module

theorem divergence_frame {x : Sph} {a b : V3} (F : Frame a b (C.y (cut z x))) :
    let p := cut z x
    A.divergence (fun q => A.qInv q *ᵥ A.Z q) p =
      (fderiv ℝ W (C.y p) a ⬝ᵥ a + fderiv ℝ W (C.y p) b ⬝ᵥ b) / C.r p ^ 2 := by
  dsimp only
  let p := cut z x
  have h := C.trace_natural F
    (formMap (C.y p) (C.grad p) (W (C.y p)) (fderiv ℝ W (C.y p)))
    (fun i => A.cov i A.dualZ p) (factor A z / C.r p ^ 2)
    (fun i => C.regular.tangent x i _) (H.transport_dual x)
  rw [formMap_trace F (C.grad_tan x)] at h
  have he := C.regular.physicalDiv x
  rw [Data.divZ,Data.divergence,h] at he
  have hz := C.regular.positive
  have hL := A.length
  have hr := C.r_pos x
  dsimp only [p,factor,cut] at he ⊢
  field_simp at he ⊢
  linarith

theorem div_target {x : Sph} {θ φ : ℝ} (h : C.y (cut z x) = nVec θ φ) :
    A.divergence (fun q => A.qInv q *ᵥ A.Z q) (cut z x) =
      divS W θ φ / M.R (nVec θ φ) ^ 2 := by
  have F : Frame (eθ θ φ) (eφ θ φ) (C.y (cut z x)) := h.symm ▸ frameS θ φ
  rw [H.divergence_frame F,r,h,divS]

end Form

end Chart

end NullPenrose.Uniformization.FG
end
