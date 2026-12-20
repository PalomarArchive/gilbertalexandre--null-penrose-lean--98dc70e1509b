module

public import NullPenrose.Uniformization.FGConformalChart

/-!
# Connection transfer under a spherical conformal chart

After multiplying vectors by the target radius, the connection differs
from the projected derivative by a skew map. The torsion identity and
metric compatibility force this formula on the projected frame. The
Leibniz rule then gives it for all differentiable tangent fields.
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

/-- The skew term in the connection of a conformally round metric. -/
def skew (h e : V3) : V3 →ₗ[ℝ] V3 where
  toFun v := (h ⬝ᵥ v) • e - (e ⬝ᵥ v) • h
  map_add' a b := by simp only [dotProduct_add,add_smul]; abel
  map_smul' s v := by simp only [dotProduct_smul,RingHom.id_apply,smul_eq_mul]; module

lemma skew_apply (h e v : V3) : skew h e v = (h ⬝ᵥ v) • e - (e ⬝ᵥ v) • h := rfl

lemma skew_tangent {y h e : V3} (hh : y ⬝ᵥ h = 0) (he : y ⬝ᵥ e = 0) (v : V3) :
    y ⬝ᵥ skew h e v = 0 := by
  rw [skew_apply,dotProduct_sub,dotProduct_smul,dotProduct_smul,hh,he,smul_zero,smul_zero,sub_zero]

lemma skew_pair (h e u v : V3) : skew h e u ⬝ᵥ v + u ⬝ᵥ skew h e v = 0 := by
  simp only [skew_apply,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm u h,dotProduct_comm u e]
  ring

namespace Chart

variable {A : Data} {z : ℝ} {M : RoundMetric}
variable (C : Chart A z M)

/-- Covariant derivative of a radius-scaled vector in the target sky. -/
def pull (i : J) (V : Vector) (p : X) : V3 :=
  project (C.y p) (dv i V p) + skew (C.grad p) (C.e i p) (V p)

/-- Transport a source field by the scaled differential. -/
def carry (V : Vector) (p : X) : V3 := C.push p (V p)

lemma pull_tan (i : J) (V : Vector) (x : Sph) : C.y (cut z x) ⬝ᵥ C.pull i V (cut z x) = 0 := by
  rw [pull,dotProduct_add,skew_tangent (C.grad_tan x) (C.e_tan i x),add_zero,y_eq]
  exact project_tan _ _

lemma pull_metric (i : J) (V W : Vector) (x : Sph) (hv : DifferentiableAt ℝ V (cut z x))
    (hw : DifferentiableAt ℝ W (cut z x)) (ht : C.y (cut z x) ⬝ᵥ V (cut z x) = 0)
    (hs : C.y (cut z x) ⬝ᵥ W (cut z x) = 0) :
    da i (fun p => V p ⬝ᵥ W p) (cut z x) =
      C.pull i V (cut z x) ⬝ᵥ W (cut z x) + V (cut z x) ⬝ᵥ C.pull i W (cut z x) := by
  rw [da_pair hv hw,pull,pull,add_dotProduct,dotProduct_add,project_left hs,project_right ht]
  linear_combination -skew_pair (C.grad (cut z x)) (C.e i (cut z x)) (V (cut z x)) (W (cut z x))

lemma pull_dir (i j : J) (x : Sph) :
    C.pull i (C.b j) (cut z x) =
      C.r (cut z x) • (project (C.y (cut z x)) (dv i (C.e j) (cut z x)) +
        (C.grad (cut z x) ⬝ᵥ C.e i (cut z x)) • C.e j (cut z x) +
        skew (C.grad (cut z x)) (C.e i (cut z x)) (C.e j (cut z x))) := by
  unfold pull b
  rw [dv_smul (C.r_diff x) (C.e_diff j x),dr,map_add,map_smul,map_smul,
    project_eq (C.e_tan j x),map_smul]
  module

lemma pull_torsion (i j : J) (x : Sph) :
    C.pull i (C.b j) (cut z x) - C.pull j (C.b i) (cut z x) =
      C.push (cut z x) (bracket i j (cut z x)) := by
  let p := cut z x
  have hd : dv i (C.e j) p - dv j (C.e i) p = p.2 i • C.e j p - p.2 j • C.e i p :=
    dv_comm ((C.y_smooth x).of_le (by norm_num)) i j
  have he : project (C.y p) (dv i (C.e j) p) =
      p.2 i • C.e j p - p.2 j • C.e i p + project (C.y p) (dv j (C.e i) p) := by
    apply sub_eq_iff_eq_add.mp
    rw [← map_sub,hd,map_sub,map_smul,map_smul,
      project_eq (C.e_tan j x),project_eq (C.e_tan i x)]
  rw [pull_dir,pull_dir,frame_bracket,map_sub,map_smul,map_smul,push_dir,push_dir,b,b]
  dsimp only [p] at he
  rw [he,skew_apply,skew_apply,dotProduct_comm (C.e i (cut z x)) (C.e j (cut z x))]
  module

def defect (i j : J) (p : X) : V3 := C.pull i (C.b j) p - C.push p (A.cov i (dir j) p)

lemma defect_symm (i j : J) (x : Sph) :
    C.defect i j (cut z x) = C.defect j i (cut z x) := by
  have h := C.pull_torsion i j x
  rw [← C.regular.torsion,map_sub] at h
  rw [defect,defect,sub_eq_iff_eq_add.mp h]
  abel

lemma defect_metric (i j k : J) (x : Sph) :
    C.defect i j (cut z x) ⬝ᵥ C.b k (cut z x) + C.b j (cut z x) ⬝ᵥ C.defect i k (cut z x) = 0 := by
  let d := A.L ^ 2 / z ^ 2
  let g (p : X) := dir j p ⬝ᵥ A.Q p *ᵥ dir k p
  have hg : DifferentiableAt ℝ g (cut z x) := C.regular.metricDiff x j k
  have h (y : Sph) : C.b j (cut z y) ⬝ᵥ C.b k (cut z y) = d * g (cut z y) := by
    rw [← push_dir,← push_dir]
    exact C.push_pair y (project_tan y _) (project_tan y _)
  have he := da_congr (dot_differentiable (C.b_diff j x) (C.b_diff k x))
    (show DifferentiableAt ℝ (fun p => d * g p) (cut z x) from hg.const_mul _) h i
  rw [C.pull_metric i _ _ x (C.b_diff j x) (C.b_diff k x) (C.b_tan j x) (C.b_tan k x),
    da_mul (differentiableAt_const _) hg] at he
  have hz : da i (fun _ => d) (cut z x) = 0 := by simp [da]
  dsimp only [d,g] at he hz
  rw [hz,zero_mul,zero_add,C.regular.compatibility] at he
  have h₁ : C.push (cut z x) (A.cov i (dir j) (cut z x)) ⬝ᵥ C.b k (cut z x) =
      d * (A.cov i (dir j) (cut z x) ⬝ᵥ A.Q (cut z x) *ᵥ dir k (cut z x)) := by
    rw [← push_dir]
    exact C.push_pair x (C.regular.tangent x _ _) (project_tan x _)
  have h₂ : C.b j (cut z x) ⬝ᵥ C.push (cut z x) (A.cov i (dir k) (cut z x)) =
      d * (dir j (cut z x) ⬝ᵥ A.Q (cut z x) *ᵥ A.cov i (dir k) (cut z x)) := by
    rw [← push_dir]
    exact C.push_pair x (project_tan x _) (C.regular.tangent x _ _)
  rw [defect,defect,sub_dotProduct,dotProduct_sub,h₁,h₂]
  unfold d
  linear_combination he

/-- Uniqueness from the two symmetries of the connection difference. -/
theorem carry_basis (i j : J) (x : Sph) :
    C.pull i (C.b j) (cut z x) = C.push (cut z x) (A.cov i (dir j) (cut z x)) := by
  apply sub_eq_zero.mp
  change C.defect i j (cut z x) = 0
  refine C.push_ext x ?_ (fun k => ?_)
  · rw [defect,dotProduct_sub,pull_tan,push_tan,sub_zero]
  · have h₁ := C.defect_metric i j k x
    have h₂ := C.defect_metric j i k x
    have h₃ := C.defect_metric k i j x
    rw [dotProduct_comm (C.b j _)] at h₁
    rw [C.defect_symm j i x,dotProduct_comm (C.b i _)] at h₂
    rw [C.defect_symm k i x,C.defect_symm k j x,dotProduct_comm (C.b i _)] at h₃
    linarith

lemma carry_diff {V : Vector} {x : Sph} (hv : DifferentiableAt ℝ V (cut z x)) :
    DifferentiableAt ℝ (C.carry V) (cut z x) :=
  DifferentiableAt.fun_sum (u := Finset.univ) fun i _ =>
    (coord_differentiable hv i).smul (C.b_diff i x)

lemma dv_carry {V : Vector} {x : Sph} (hv : DifferentiableAt ℝ V (cut z x)) (i : J) :
    dv i (C.carry V) (cut z x) =
      (∑ j, V (cut z x) j • dv i (C.b j) (cut z x)) + C.push (cut z x) (dv i V (cut z x)) := by
  have hd (j : J) : DifferentiableAt ℝ (fun p => V p j • C.b j p) (cut z x) :=
    (coord_differentiable hv j).smul (C.b_diff j x)
  change dv i (fun p => ∑ j, V p j • C.b j p) (cut z x) = _
  rw [dv_sum hd,push_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ =>
    dv_smul (coord_differentiable hv j) (C.b_diff j x) i

lemma cov_sum (A : Data) (i : J) {x : Sph} {v : V3} (ht : pt x ⬝ᵥ v = 0) :
    ∑ j, v j • A.cov i (dir j) (cut z x) = A.correction i (cut z x) *ᵥ v := by
  simp only [Data.cov,round_dir,smul_add,Finset.sum_add_distrib,smul_smul,
    ← Matrix.mulVec_smul,← Matrix.mulVec_sum,dir_sum]
  rw [show project (cut z x).2 v = v from project_eq ht,← Finset.sum_smul]
  have hz : ∑ j, v j * -pt x j = 0 := by
    rw [show ∑ j, v j * -pt x j = v ⬝ᵥ (-pt x) from rfl,dotProduct_neg,dotProduct_comm,ht,neg_zero]
  rw [hz,zero_smul,zero_add]

/-- Connection transfer on arbitrary differentiable tangent fields. -/
theorem carry_connection {V : Vector} {x : Sph} (hv : DifferentiableAt ℝ V (cut z x))
    (ht : pt x ⬝ᵥ V (cut z x) = 0) (i : J) :
    C.pull i (C.carry V) (cut z x) = C.push (cut z x) (A.cov i V (cut z x)) := by
  let p := cut z x
  have h : ∑ j, V p j • C.pull i (C.b j) p =
      C.push p (A.correction i p *ᵥ V p) := by
    rw [← cov_sum A i ht,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,C.carry_basis]
  simp only [pull,smul_add,Finset.sum_add_distrib] at h
  rw [pull,C.dv_carry hv,map_add,map_sum,project_eq (C.push_tan x _),
    carry,push_sum _ _ (V _),map_sum,Data.cov,round,P_mulVec,map_add,
    show (cut z x).2 = pt x from rfl,C.push_project,
    ← show _ = C.push (cut z x) (A.correction i (cut z x) *ᵥ V (cut z x)) from h]
  simp only [map_smul]
  abel

lemma pull_congr {V W : Vector} {x : Sph} (hv : DifferentiableAt ℝ V (cut z x))
    (hw : DifferentiableAt ℝ W (cut z x)) (he : ∀ y, V (cut z y) = W (cut z y)) (i : J) :
    C.pull i V (cut z x) = C.pull i W (cut z x) := by
  rw [pull,pull,dv_congr hv hw he,he]

lemma pull_diff {V : Vector} {x : Sph} (hv : ContDiffAt ℝ 2 V (cut z x)) (i : J) :
    DifferentiableAt ℝ (C.pull i V) (cut z x) := by
  have hd := hv.differentiableAt (by norm_num)
  have hf : ContDiffAt ℝ 1 (dv i V) (cut z x) :=
    dv_smooth (k := 1) (by norm_num; exact hv) i
  have hg := C.grad_diff x
  have he := C.e_diff i x
  exact (project_diff (C.y_diff x) (hf.differentiableAt one_ne_zero)).add
    (((dot_differentiable hg hd).smul he).sub ((dot_differentiable he hd).smul hg))

lemma carry_twice (i j k : J) (x : Sph) :
    C.pull i (C.pull j (C.b k)) (cut z x) =
      C.push (cut z x) (A.cov i (A.cov j (dir k)) (cut z x)) := by
  have h := C.regular.connDiff x j k
  exact (C.pull_congr (C.pull_diff (C.b_smooth k x) j) (C.carry_diff h)
    (C.carry_basis j k) i).trans (C.carry_connection h (C.regular.tangent x _ _) i)

/-- The curvature operator in the target frame. -/
def commutator (i j : J) (V : Vector) (p : X) : V3 :=
  C.pull i (C.pull j V) p - C.pull j (C.pull i V) p -
    (p.2 i • C.pull j V p - p.2 j • C.pull i V p)

theorem carry_curvature (i j k : J) (x : Sph) :
    C.commutator i j (C.b k) (cut z x) =
      C.push (cut z x) (A.curvature i j k (cut z x)) := by
  rw [commutator,carry_twice,carry_twice,carry_basis,carry_basis,Data.curvature,
    map_sub,map_sub,map_sub,map_smul,map_smul]

end Chart

end NullPenrose.Uniformization.FG
end
