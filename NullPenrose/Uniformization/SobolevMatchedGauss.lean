module

public import NullPenrose.Uniformization.SobolevSourceCurvature

/-!
# Gaussian curvature of the matched sphere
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

lemma push_project (x : Sph) (i : Idx) :
    C.push x (project (pt x) (basis i)) = C.U i x := by
  rw [project_apply,map_sub,map_smul,push_basis,push_normal,smul_zero,sub_zero]

lemma b_sum (x : Sph) (v : V3) :
    ∑ l, v l • C.b l x = C.scale x • C.push x v := by
  simp only [b,smul_comm _ (C.scale x),← Finset.smul_sum,← C.push_sum]

lemma curvature_formula (i j k : Idx) {x : Sph} {a b : V3} (F : Frame a b (C.y x)) :
    C.curvature i j k x = (C.targetCurvature x a b / C.scale x ^ 2) •
      (C.G j k (pt x) • project (pt x) (basis i) -
        C.G i k (pt x) • project (pt x) (basis j)) := by
  apply C.push_injective x (C.curvature_tangent i j k x)
  · simp only [dotProduct_smul,dotProduct_sub,project_tan,smul_zero,sub_zero]
  apply smul_right_injective _ (C.scale_pos x).ne'
  dsimp only
  rw [← C.b_sum, ← C.source_commutator,C.target_commutator (C.smooth_b k)
    (C.b_tangent k) i j F,FG.skew_apply,SkyChart.b,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,C.U_dot,C.U_dot,map_smul,map_sub,map_smul,map_smul,
    push_project,push_project]
  simp only [div_eq_mul_inv]
  module

lemma G_symm (x : Sph) (i j : Idx) : C.G i j (pt x) = C.G j i (pt x) := by
  rw [C.U_metric,C.U_metric,dotProduct_comm]

lemma G_normal (x : Sph) (i : Idx) : ∑ l, pt x l * C.G l i (pt x) = 0 := by
  have h := congrArg (fun u => u ⬝ᵥ C.b i x) (C.b_normal x)
  simpa only [sum_dotProduct, smul_dotProduct,smul_eq_mul,b_metric,zero_dotProduct] using h

lemma G_project (x : Sph) (i j : Idx) :
    ∑ l, C.G l i (pt x) * sphere j l (pt x) = C.G j i (pt x) := by
  simp only [sphere, mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have h (l : Idx) : C.G l i (pt x) * (pt x j * pt x l) =
      pt x j * (pt x l * C.G l i (pt x)) := by ring
  simp only [h,← Finset.mul_sum,G_normal,mul_zero,sub_zero]

lemma sphere_trace (x : Sph) : ∑ l, sphere l l (pt x) = 2 := by
  have hu : ∑ l, pt x l * pt x l = 1 := pt_dot_self x
  simp [sphere, Finset.sum_sub_distrib, hu, Idx]
  norm_num

lemma sphere_project (x : Sph) (i j : Idx) :
    ∑ l, sphere l i (pt x) * sphere j l (pt x) = sphere j i (pt x) := by
  have hs (l : Idx) : sphere l i (pt x) = sphere i l (pt x) := by
    simp [sphere,eq_comm,mul_comm]
  simp only [hs,sphere_entry]
  change project (pt x) (basis i) ⬝ᵥ project (pt x) (basis j) = _
  rw [project_symm,project_eq (project_tan x _),
    Sobolev.ContinuousGradient.coordinate_dot,← sphere_entry,← sphere_entry,hs]

lemma deriv3_symm (l i j k : Idx) (x : Sph) :
    deriv3 (gamma (C.G - sphere)) i l j k (pt x) =
    deriv3 (gamma (C.G - sphere)) i l k j (pt x) := by
  have hd := congrArg (fun u => D i u x) (funext (C.Γ_symm l j k))
  rw [C.D_Γ,C.D_Γ] at hd
  have hs (l j k : Idx) : gamma (C.G - sphere) l j k (pt x) =
      gamma (C.G - sphere) l k j (pt x) := C.Γ_symm l j k x
  rw [deriv3,deriv3,hd,hs i j k,hs l i k,hs l j i]
  ring

lemma Q_ricci (l i j : Idx) (x : Sph) :
    C.Q l j i l x - C.Q j l i l x =
      deriv3 (gamma (C.G-sphere)) l l i j (pt x) -
        deriv3 (gamma (C.G-sphere)) j l i l (pt x) +
          ricciSquare (gamma (C.G-sphere)) l i j (pt x) := by
  have he : C.ΓΓ l j i l x - C.ΓΓ j l i l x =
      ricciSquare (gamma (C.G-sphere)) l i j (pt x) := by
    rw [ΓΓ,ΓΓ,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [C.Γ_symm m j i, C.Γ_symm m l i]; rfl
  rw [Q,Q,C.deriv3_symm l l j i,C.deriv3_symm l j l i,← he]
  ring

lemma curvature_trace (x : Sph) (i j : Idx) :
    ∑ l, C.curvature l j i x l = ricci (C.G-sphere) i j (pt x) := by
  have hs : sphere j i (pt x) = sphere i j (pt x) := by simp [sphere,eq_comm,mul_comm]
  simp only [curvature,Q_ricci,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sphere_trace,sphere_project,ricci,hs]
  ring

lemma ricci_matched (i j : Idx) {x : Sph} {a b : V3} (F : Frame a b (C.y x)) :
    ricci (C.G-sphere) i j (pt x) = (C.targetCurvature x a b / C.scale x ^ 2) *
      C.G i j (pt x) := by
  rw [← C.curvature_trace]
  simp only [C.curvature_formula _ _ _ F,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    ← sphere_entry,← Finset.mul_sum,Finset.sum_sub_distrib,sphere_trace,G_project]
  rw [G_symm]
  ring

lemma inverse_contraction (x : Sph) (i j : Idx) :
    ∑ l, Ambient.inverse (C.G-sphere) l j (pt x) * C.G i l (pt x) = sphere i j (pt x) := by
  let s := Sobolev.scale p
  simp only [C.extendsMetric.eq]
  exact inverse_metric C.covariant C.area (C.extendsMetric.sub extends_sphere) x i j

/-- Gauss curvature after transport to the fitted sky. -/
theorem gauss_matched {x : Sph} {a b : V3} (F : Frame a b (C.y x)) :
    gauss (C.G-sphere) x = C.targetCurvature x a b / C.scale x ^ 2 := by
  rw [gauss,Finset.sum_comm]
  have h (i j : Idx) : Ambient.inverse (C.G-sphere) i j (pt x) * ricci (C.G-sphere) i j (pt x) =
      C.targetCurvature x a b / C.scale x ^ 2 *
        (Ambient.inverse (C.G-sphere) i j (pt x) * C.G j i (pt x)) := by
    rw [C.ricci_matched i j F,C.G_symm]
    ring
  simp only [h,← Finset.mul_sum,inverse_contraction,sphere_trace]
  ring

lemma gauss_target {x : Sph} {θ φ : ℝ} (h : C.y x = nVec θ φ) :
    gauss (C.G-sphere) x = (1 - divS C.M.H θ φ) / C.scale x ^ 2 := by
  have F : Frame (eθ θ φ) (eφ θ φ) (C.y x) := h.symm ▸ frameS θ φ
  rw [C.gauss_matched F,targetCurvature,h,divS]

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
