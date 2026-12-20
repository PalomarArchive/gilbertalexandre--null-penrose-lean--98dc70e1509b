module

public import NullPenrose.Uniformization.FGTransportCurvature

/-!
# Gaussian curvature in aligned coordinates

The transported curvature determines the source Ricci tensor and its
trace. This identifies the Gaussian curvature computed by the physical
cut connection with the spherical conformal expression on the fitted sky.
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

namespace Data
variable {A : Data} {z : ℝ}

/-- The physical two-metric on the projected ambient frame. -/
def q (A : Data) (p : X) : Mat := (A.L ^ 2 / p.1 ^ 2) • squash A.Q p

lemma q_dir (A : Data) (p : X) (i j : J) :
    A.q p i j = A.L ^ 2 / p.1 ^ 2 * (dir i p ⬝ᵥ A.Q p *ᵥ dir j p) := by
  rw [q,Matrix.smul_apply,dir_pair]
  rfl

lemma q_project (A : Data) (z : ℝ) (x : Sph) : P (cut z x) * A.q (cut z x) = A.q (cut z x) := by
  rw [q,Matrix.mul_smul,squash,← mul_assoc,← mul_assoc,P_idem]

lemma q_symm (A : Data) (z : ℝ) (x : Sph) : (A.q (cut z x)).IsSymm := by
  refine Matrix.IsSymm.smul ?_ _
  rw [Matrix.IsSymm,squash,Matrix.transpose_mul,Matrix.transpose_mul,
    (P_symm _).eq,(A.Q_symm z x).eq,mul_assoc]

lemma curvature_tan (h : A.RegularCut z) (i j k : J) (x : Sph) :
    pt x ⬝ᵥ A.curvature i j k (cut z x) = 0 := by
  simp only [curvature,dotProduct_sub,dotProduct_smul,h.tangent,smul_zero,sub_zero]

lemma q_trace (h : A.RegularCut z) (x : Sph) :
    Matrix.trace (A.qInv (cut z x) * A.q (cut z x)) = 2 := by
  have hL := A.length
  have hz := h.positive
  rw [qInv,q,Matrix.smul_mul,Matrix.mul_smul,h.inverse,Matrix.trace_smul,
    Matrix.trace_smul,P_trace,smul_eq_mul,smul_eq_mul,show (cut z x).1 = z from rfl]
  field_simp

end Data

namespace Chart

variable {A : Data} {z : ℝ} {M : RoundMetric}
variable (C : Chart A z M)

lemma b_pair (x : Sph) (i j : J) :
    C.b i (cut z x) ⬝ᵥ C.b j (cut z x) = A.q (cut z x) i j := by
  rw [Data.q_dir,← push_dir,← push_dir]
  exact C.push_pair x (project_tan x _) (project_tan x _)

lemma skew_image (x : Sph) (i j k : J) :
    let p := cut z x
    skew (C.e j p) (C.e i p) (C.b k p) =
      (C.r p ^ 2)⁻¹ • (A.q p j k • C.b i p - A.q p i k • C.b j p) := by
  dsimp only
  have hr := C.r_pos x
  rw [← C.b_pair,← C.b_pair,skew_apply]
  simp only [b,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  apply_fun (fun v => (C.r (cut z x) ^ 2) • v) using
    (show Function.Injective (fun v : V3 => (C.r (cut z x) ^ 2) • v) from
      smul_right_injective _ (pow_ne_zero 2 hr.ne'))
  dsimp only
  rw [smul_inv_smul₀ (pow_ne_zero 2 hr.ne')]
  module

/-- Curvature of the graph as an endomorphism on its physical tangent plane. -/
lemma curvature_frame {x : Sph} {a b : V3} (F : Frame a b (C.y (cut z x))) (i j k : J) :
    let p := cut z x
    A.curvature i j k p =
      ((1 - (fderiv ℝ M.H (C.y p) a ⬝ᵥ a + fderiv ℝ M.H (C.y p) b ⬝ᵥ b)) / C.r p ^ 2) •
        (A.q p j k • dir i p - A.q p i k • dir j p) := by
  dsimp only
  have ht (l : J) : pt x ⬝ᵥ dir l (cut z x) = 0 := project_tan x _
  refine C.push_injective x (Data.curvature_tan C.regular i j k x) ?_ ?_
  · simp only [dotProduct_smul,dotProduct_sub,ht,smul_zero,sub_zero]
  rw [← C.carry_curvature,C.pull_curvature (C.b_smooth k x) (C.b_tan k) i j F,
    C.skew_image,map_smul,map_sub,map_smul,map_smul,push_dir,push_dir,
    smul_smul,div_eq_mul_inv]

lemma ric_frame {x : Sph} {a b : V3} (F : Frame a b (C.y (cut z x))) :
    let p := cut z x
    A.Ric p =
      ((1 - (fderiv ℝ M.H (C.y p) a ⬝ᵥ a + fderiv ℝ M.H (C.y p) b ⬝ᵥ b)) / C.r p ^ 2) •
        A.q p := by
  dsimp only
  ext i j
  have he (k : J) : A.q (cut z x) k i * dir j (cut z x) k =
      P (cut z x) j k * A.q (cut z x) k i := by
    rw [dir,← P_apply,(P_symm _).apply,mul_comm]
  have ht : ∑ k, dir k (cut z x) k = 2 := by
    simp only [dir,← P_apply]
    exact P_trace z x
  simp only [Data.Ric,Matrix.of_apply,C.curvature_frame F,Pi.smul_apply,Pi.sub_apply,
    Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,Finset.sum_sub_distrib,ht,he,
    ← Matrix.mul_apply,A.q_project,(A.q_symm z x).apply i j]
  ring

theorem gauss_frame {x : Sph} {a b : V3} (F : Frame a b (C.y (cut z x))) :
    let p := cut z x
    contract A.qInv A.Ric p / 2 =
      (1 - (fderiv ℝ M.H (C.y p) a ⬝ᵥ a + fderiv ℝ M.H (C.y p) b ⬝ᵥ b)) / C.r p ^ 2 := by
  dsimp only
  rw [contract,C.ric_frame F,Matrix.mul_smul,Matrix.trace_smul,Data.q_trace C.regular,smul_eq_mul]
  ring

/-- Pointwise Gaussian curvature in the target sky. -/
theorem gauss_target {x : Sph} {θ φ : ℝ} (h : C.y (cut z x) = nVec θ φ) :
    contract A.qInv A.Ric (cut z x) / 2 =
      (1 - divS M.H θ φ) / M.R (nVec θ φ) ^ 2 := by
  have F : Frame (eθ θ φ) (eφ θ φ) (C.y (cut z x)) := h.symm ▸ frameS θ φ
  rw [C.gauss_frame F,r,h,divS]

end Chart

end NullPenrose.Uniformization.FG
end
