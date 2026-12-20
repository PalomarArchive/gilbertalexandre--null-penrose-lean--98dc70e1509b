module

public import NullPenrose.Uniformization.SobolevMatchedGauss

/-!
# The dual of the matched angular connection
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


open AngularFrame

namespace SkyChart

variable {p : Ex} (C : SkyChart p)

variable {W : Ambient.One}

def lifted (W : Ambient.One) (x : Sph) : V3 := fun i => up C.G W i (pt x)

def carry (W : Ambient.One) (x : Sph) := ∑ i, C.lifted W x i • C.b i x

lemma lifted_smooth (hw : TangentForm W) (i : Idx) :
    Smooth 1 (fun y => C.lifted W y i) := by
  let s := Sobolev.scale p
  exact (smooth_pt 1).comp (up_cont C.extendsMetric hw i)

lemma D_lifted (hw : TangentForm W) (i j : Idx) (x : Sph) :
    D i (fun y => C.lifted W y j) x = Sobolev.tangentD i (up C.G W j) (pt x) := by
  let s := Sobolev.scale p
  exact D_trace i x ((up_cont C.extendsMetric hw j).differentiable one_ne_zero _)

lemma lifted_normal (hw : TangentForm W) (x : Sph) : pt x ⬝ᵥ C.lifted W x = 0 := by
  let s := Sobolev.scale p
  exact up_normal C.extendsMetric C.covariant hw x

lemma carry_smooth (hw : TangentForm W) : Smooth 1 (C.carry W) :=
  Smooth.sum (u := fun i y => C.lifted W y i • C.b i y) fun i =>
    (C.lifted_smooth hw i).smul (C.smooth_b i).first

lemma carry_eq (W : Ambient.One) (x : Sph) :
    C.carry W x = C.scale x • C.push x (C.lifted W x) := C.b_sum _ _

lemma carry_tangent (W : Ambient.One) (x : Sph) : C.y x ⬝ᵥ C.carry W x = 0 := by
  rw [carry_eq,dotProduct_smul,push_tangent,smul_zero]

lemma lifted_pair (hw : TangentForm W) (x : Sph) (i : Idx) :
    ∑ l, C.lifted W x l * C.G i l (pt x) = W i (pt x) := by
  simp only [lifted,Ambient.up,Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (l j : Idx) : Ambient.inverse (C.G-sphere) l j (pt x) *
      W j (pt x) * C.G i l (pt x) = (Ambient.inverse (C.G-sphere) l j (pt x) *
      C.G i l (pt x)) * W j (pt x) := by ring
  simp only [h,← Finset.sum_mul,C.inverse_contraction]
  simp only [sphere,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,
    hw.normal,mul_zero,sub_zero]

lemma carry_pair (hw : TangentForm W) (x : Sph) (i : Idx) :
    C.scale x • C.carry W x ⬝ᵥ C.U i x = W i (pt x) := by
  rw [dotProduct_comm, dotProduct_smul,← smul_dotProduct,
    show C.scale x • C.U i x = C.b i x from rfl,carry,dotProduct_sum]
  simpa only [dotProduct_smul,b_metric,smul_eq_mul] using C.lifted_pair hw x i

/-- A one-form matching the geometric endpoint under the actual sky map. -/
structure Form (C : SkyChart p) (W : Ambient.One) (Z : V3 → V3) : Prop where
  regular : TangentForm W
  smooth : ContDiff ℝ 1 Z
  tangent : ∀ x, C.y x ⬝ᵥ Z (C.y x) = 0
  pullback : ∀ x v, pt x ⬝ᵥ v = 0 →
    (fun i => W i (pt x)) ⬝ᵥ v = Z (C.y x) ⬝ᵥ C.push x v

namespace Form

variable {C : SkyChart p} {Z : V3 → V3} (h : C.Form W Z)
include h

lemma pair (x : Sph) (i : Idx) : Z (C.y x) ⬝ᵥ C.U i x = W i (pt x) := by
  have ht : pt x ⬝ᵥ (fun j => W j (pt x)) = 0 := h.regular.normal x
  have he := h.pullback x _ (project_tan x (basis i))
  rw [C.push_project,dotProduct_comm _ (project _ _),project_symm,project_eq ht,
    Sobolev.ContinuousGradient.coordinate_dot] at he
  exact he.symm

lemma dual (x : Sph) : Z (C.y x) = C.scale x • C.carry W x := by
  apply sub_eq_zero.mp
  apply C.ext x
  · rw [dotProduct_sub,h.tangent,dotProduct_smul,C.carry_tangent,smul_zero,sub_zero]
  intro i
  rw [sub_dotProduct,h.pair,C.carry_pair h.regular,sub_self]

theorem square (x : Sph) :
    Z (C.y x) ⬝ᵥ Z (C.y x) = C.scale x ^ 2 *
      ∑ i, W i (pt x) * up C.G W i (pt x) := by
  have he := h.pullback x _ (C.lifted_normal h.regular x)
  conv_lhs => rhs; rw [h.dual x,C.carry_eq]
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,← he,← mul_assoc,← sq]
  rfl

end Form

lemma lifted_D_normal (hw : TangentForm W) (i : Idx) (x : Sph) :
    ∑ j, pt x j * Sobolev.tangentD i (up C.G W j) (pt x) = -(C.lifted W x i) := by
  have he : (fun t => ∑ j, pt t j * C.lifted W t j) = fun _ => 0 :=
    funext (C.lifted_normal hw)
  have h := D_sum i x (u := fun j y => pt y j * C.lifted W y j)
    (fun j => (smooth_coord j 1).mul (C.lifted_smooth hw j))
  rw [he,D_const] at h
  have hd (j : Idx) : D i (fun t => pt t j * C.lifted W t j) x =
      sphere i j (pt x) * C.lifted W x j +
        pt x j * Sobolev.tangentD i (up C.G W j) (pt x) := by
    rw [D_mul i x (smooth_coord j 1) (C.lifted_smooth hw j),D_coord,C.D_lifted hw]
  have hp : ∑ j, sphere i j (pt x) * C.lifted W x j = C.lifted W x i := by
    have hu : ∑ l, pt x l * C.lifted W x l = 0 := C.lifted_normal hw x
    simp only [sphere,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,hu,mul_zero,sub_zero]
  simp only [hd,Finset.sum_add_distrib,hp] at h
  linarith only [h]

lemma derivativeUp_tangent (hw : TangentForm W) (i : Idx) (x : Sph) :
    pt x ⬝ᵥ (fun l => derivativeUp C.G W i l x) = 0 := by
  have hu : ∑ l, pt x l * pt x l = 1 := pt_dot_self x
  have h (j : Idx) : ∑ l, pt x l * gamma (C.G-sphere) l i j (pt x) = 0 := C.Γ_normal i j x
  have h₁ : ∑ l, pt x l * (∑ j, gamma (C.G-sphere) l i j (pt x) * up C.G W j (pt x)) = 0 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,h,zero_mul,Finset.sum_const_zero]
  simp only [dotProduct,derivativeUp,mul_add,Finset.sum_add_distrib,h₁,
    C.lifted_D_normal hw,← mul_assoc,← Finset.sum_mul,hu,one_mul,add_zero,lifted,neg_add_cancel]

lemma derivativeUp_carry (hw : TangentForm W) (i : Idx) (x : Sph) :
    C.pull i (C.carry W) x =
      C.scale x • C.push x (fun l => derivativeUp C.G W i l x) := by
  have h (l : Idx) :
      C.pull i (fun y => C.lifted W y l • C.b l y) x =
        Sobolev.tangentD i (up C.G W l) (pt x) • C.b l x +
          (∑ j, (gamma (C.G-sphere) j i l (pt x) * up C.G W l (pt x)) • C.b j x) -
            (pt x l * C.lifted W x l) • C.b i x := by
    rw [C.pull_smul i x (C.lifted_smooth hw l) (C.smooth_b l).first (C.b_tangent l x),
      C.D_lifted hw,transport_frame,smul_sub,← add_sub_assoc,Finset.smul_sum]
    simp only [Γ,lifted,mul_smul,smul_comm (up _ _ _ _)]
  have hu : ∑ l, pt x l * C.lifted W x l = 0 := C.lifted_normal hw x
  unfold carry
  rw [C.pull_sum i x (u := fun l y => C.lifted W y l • C.b l y)
      (fun l => (C.lifted_smooth hw l).smul (C.smooth_b l).first), ← C.b_sum]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_smul,
    hu,zero_smul,sub_zero,derivativeUp,add_smul]
  have h₂ : ∑ l, (pt x l * up C.G W i (pt x)) • C.b l x = 0 := by
    simp only [mul_comm (pt x _) _,mul_smul,← Finset.smul_sum,b_normal,smul_zero]
  rw [h₂,add_zero]
  congr 1
  simp only [Finset.sum_smul]
  exact Finset.sum_comm

/-- Trace of a tangent operator after transport by the isometry. -/
lemma trace_natural {x : Sph} {a b : V3} (F : Frame a b (C.y x))
    (T : V3 →ₗ[ℝ] V3) (V : Idx → V3) (c : ℝ)
    (ht : ∀ i, pt x ⬝ᵥ V i = 0)
    (he : ∀ i, C.push x (V i) = c • T (C.U i x)) :
    ∑ i, V i i = c * (T a ⬝ᵥ a + T b ⬝ᵥ b) := by
  obtain ⟨u,hu,ha⟩ := C.push_surjective x ((dotProduct_comm _ _).trans F.hux)
  obtain ⟨v,hv,hb⟩ := C.push_surjective x ((dotProduct_comm _ _).trans F.hvx)
  have hd (i : Idx) : V i = (C.push x (V i) ⬝ᵥ a) • u + (C.push x (V i) ⬝ᵥ b) • v := by
    apply C.push_injective x (ht i)
    · rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hu,hv,smul_zero,smul_zero,add_zero]
    rw [map_add,map_smul,map_smul,ha,hb]
    exact FG.plane_decompose F (C.push_tangent x _)
  have hsum (y w : V3) (h : C.push x w = y) :
      ∑ i, (C.push x (V i) ⬝ᵥ y) * w i = c * (T y ⬝ᵥ y) := by
    calc
      _ = (c • T (C.push x w)) ⬝ᵥ y := by
        rw [push_sum,map_sum,Finset.smul_sum,sum_dotProduct]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul,show C.push x (V i) = _ from he i,smul_dotProduct,smul_dotProduct,
            smul_dotProduct,smul_eq_mul,smul_eq_mul,smul_eq_mul]
          ring
      _ = _ := by rw [h,smul_dotProduct,smul_eq_mul]
  rw [mul_add,← hsum a u ha,← hsum b v hb,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => congrFun (hd i) i


namespace Form

variable {C : SkyChart p} {Z : V3 → V3} (h : C.Form W Z)
include h

lemma derivative (i : Idx) (x : Sph) :
    C.push x (fun l => derivativeUp C.G W i l x) =
      (C.scale x ^ 2)⁻¹ • FG.formMap (C.y x) (C.H x) (Z (C.y x))
        (fderiv ℝ Z (C.y x)) (C.U i x) := by
  have he : (fun y => Z (C.y y)) = fun y => C.scale y • C.carry W y := funext h.dual
  have hd : C.pull i (fun y => Z (C.y y)) x = project (C.y x)
      (fderiv ℝ Z (C.y x) (C.U i x)) + FG.skew (C.H x) (C.U i x) (Z (C.y x)) := by
    rw [pull,baseD,D_comp i x (h.smooth.differentiable one_ne_zero _) C.smooth_y1,C.D_y]
  rw [he,C.pull_smul i x C.smooth_scale.first (C.carry_smooth h.regular)
    (C.carry_tangent W x), C.D_scale,C.derivativeUp_carry h.regular,
    mul_comm (C.scale x),mul_smul,← h.dual,← mul_smul,← sq] at hd
  rw [FG.formMap_apply,← hd,add_sub_cancel_left,inv_smul_smul₀ (sq_pos_of_pos (C.scale_pos x)).ne']

theorem divergence_frame {x : Sph} {a b : V3} (F : Frame a b (C.y x)) :
    C.scale x ^ 2 * divergence C.G W x =
      fderiv ℝ Z (C.y x) a ⬝ᵥ a + fderiv ℝ Z (C.y x) b ⬝ᵥ b := by
  have he := C.trace_natural F
    (FG.formMap (C.y x) (C.H x) (Z (C.y x)) (fderiv ℝ Z (C.y x)))
    (fun i l => derivativeUp C.G W i l x) (C.scale x ^ 2)⁻¹
    (fun i => C.derivativeUp_tangent h.regular i x) (fun i => h.derivative i x)
  rw [FG.formMap_trace F (C.H_tangent x)] at he
  rw [divergence, he,mul_inv_cancel_left₀ (sq_pos_of_pos (C.scale_pos x)).ne']

theorem div_target {x : Sph} {θ φ : ℝ} (hy : C.y x = nVec θ φ) :
    divS Z θ φ = C.scale x ^ 2 * divergence C.G W x := by
  have F : Frame (eθ θ φ) (eφ θ φ) (C.y x) := hy.symm ▸ frameS θ φ
  rw [h.divergence_frame F, hy, divS]

end Form

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
