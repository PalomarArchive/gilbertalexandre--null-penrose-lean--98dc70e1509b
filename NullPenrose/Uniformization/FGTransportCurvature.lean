module

public import NullPenrose.Uniformization.FGConnectionTransport

/-!
# Curvature of the transported connection

The ordinary projected derivative has curvature one. On a tangent
plane skew endomorphisms commute. Differentiating the skew correction
therefore contributes a single scalar, the negative divergence of the
logarithmic radius gradient, times the round curvature tensor.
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

lemma plane_decompose {a b y u : V3} (F : Frame a b y) (hu : y ⬝ᵥ u = 0) :
    u = (u ⬝ᵥ a) • a + (u ⬝ᵥ b) • b := by
  simpa only [dotProduct_comm u y,hu,zero_smul,add_zero] using F.decomp u

def area (a b u v : V3) : ℝ := (u ⬝ᵥ a) * (v ⬝ᵥ b) - (u ⬝ᵥ b) * (v ⬝ᵥ a)

lemma skew_plane {a b y u v : V3} (F : Frame a b y) (hu : y ⬝ᵥ u = 0)
    (hv : y ⬝ᵥ v = 0) (w : V3) :
    skew u v w = area a b u v • skew a b w := by
  conv_lhs => rw [plane_decompose F hu,plane_decompose F hv]
  simp only [area,skew_apply,add_dotProduct,smul_dotProduct,smul_eq_mul]
  module

lemma skew_comm {a b y h u v : V3} (F : Frame a b y) (hh : y ⬝ᵥ h = 0)
    (hu : y ⬝ᵥ u = 0) (hv : y ⬝ᵥ v = 0) (w : V3) :
    skew h u (skew h v w) = skew h v (skew h u w) := by
  rw [skew_plane F hh hu,skew_plane F hh hv,skew_plane F hh hv,skew_plane F hh hu,
    map_smul,map_smul,smul_comm]

lemma skew_trace {a b y u v : V3} (F : Frame a b y) (hu : y ⬝ᵥ u = 0)
    (hv : y ⬝ᵥ v = 0) (D : V3 →L[ℝ] V3) (w : V3) :
    skew (project y (D u)) v w - skew (project y (D v)) u w =
      (D a ⬝ᵥ a + D b ⬝ᵥ b) • skew u v w := by
  have ht (v : V3) : y ⬝ᵥ project y v = 0 := by
    rw [project_apply,dotProduct_sub,dotProduct_smul,F.hxx,smul_eq_mul,mul_one,sub_self]
  rw [skew_plane F (ht _) hv,skew_plane F (ht _) hu,skew_plane F hu hv,
    ← sub_smul,smul_smul]
  apply congrArg (fun r : ℝ => r • skew a b w)
  have ha : y ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans F.hux
  have hb : y ⬝ᵥ b = 0 := (dotProduct_comm _ _).trans F.hvx
  have he (x : V3) (h : y ⬝ᵥ x = 0) :
      project y (D x) = project y ((x ⬝ᵥ a) • D a + (x ⬝ᵥ b) • D b) := by
    conv_lhs => rw [plane_decompose F h,map_add,map_smul,map_smul]
  rw [he u hu,he v hv]
  simp only [area,project_left ha,project_left hb,add_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

lemma skew_diff {H E V : Vector} {p : X} (hh : DifferentiableAt ℝ H p)
    (he : DifferentiableAt ℝ E p) (hv : DifferentiableAt ℝ V p) :
    DifferentiableAt ℝ (fun q => skew (H q) (E q) (V q)) p :=
  ((dot_differentiable hh hv).smul he).sub ((dot_differentiable he hv).smul hh)

lemma dv_skew {H E V : Vector} {p : X} (hh : DifferentiableAt ℝ H p)
    (he : DifferentiableAt ℝ E p) (hv : DifferentiableAt ℝ V p) (i : J) :
    dv i (fun q => skew (H q) (E q) (V q)) p =
      skew (dv i H p) (E p) (V p) + skew (H p) (dv i E p) (V p) +
        skew (H p) (E p) (dv i V p) := by
  have h₁ : DifferentiableAt ℝ (fun q => (H q ⬝ᵥ V q) • E q) p :=
    (dot_differentiable hh hv).smul he
  have h₂ : DifferentiableAt ℝ (fun q => (E q ⬝ᵥ V q) • H q) p :=
    (dot_differentiable he hv).smul hh
  simp only [skew_apply]
  rw [dv_sub h₁ h₂,dv_smul (dot_differentiable hh hv) he,
    dv_smul (dot_differentiable he hv) hh,da_pair hh hv,da_pair he hv]
  module

lemma project_skew {h e y v : V3} (hh : y ⬝ᵥ h = 0) (he : y ⬝ᵥ e = 0)
    (hv : y ⬝ᵥ v = 0) (a b c : V3) :
    project y (skew a e v + skew h b v + skew h e c) =
      skew (project y a) e v + skew h (project y b) v + skew h e (project y c) := by
  simp only [skew_apply,map_add,map_sub,map_smul,project_eq hh,project_eq he,
    project_left hv, project_right hh,project_right he]

namespace Chart

variable {A : Data} {z : ℝ} {M : RoundMetric}
variable (C : Chart A z M)

def baseD (i : J) (V : Vector) (p : X) : V3 :=
  project (C.y p) (dv i V p)

lemma baseD_tangent {V : Vector} {x : Sph} (hd : DifferentiableAt ℝ V (cut z x))
    (ht : ∀ t, C.y (cut z t) ⬝ᵥ V (cut z t) = 0) (i : J) :
    C.y (cut z x) ⬝ᵥ dv i V (cut z x) = -(C.e i (cut z x) ⬝ᵥ V (cut z x)) := by
  have h := da_const_on_sphere (x := x) (z := z) (dot_differentiable (C.y_diff x) hd)
    (fun y => (ht y).trans (ht x).symm) i
  rw [da_pair (C.y_diff x) hd] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

lemma baseD_twice {V : Vector} {x : Sph} (hd : ContDiffAt ℝ 2 V (cut z x))
    (ht : ∀ t, C.y (cut z t) ⬝ᵥ V (cut z t) = 0) (i j : J) :
    C.baseD i (C.baseD j V) (cut z x) =
      C.baseD i (dv j V) (cut z x) +
        (C.e j (cut z x) ⬝ᵥ V (cut z x)) • C.e i (cut z x) := by
  let p := cut z x
  have hv := hd.differentiableAt (by norm_num)
  have hh : ContDiffAt ℝ 1 (dv j V) p := dv_smooth (k := 1) (by norm_num; exact hd) j
  have hy : project (C.y p) (C.y p) = 0 := by rw [y_eq,project_self]
  have he : project (C.y p) (dv i C.y p) = C.e i p := project_eq (C.e_tan i x)
  unfold baseD
  rw [dv_project (C.y_diff x) (hh.differentiableAt one_ne_zero),map_sub,map_add,
    map_smul,map_smul,hy,smul_zero,add_zero,he,C.baseD_tangent hv ht j,neg_smul,sub_neg_eq_add]

lemma baseD_comm {V : Vector} {x : Sph} (hd : ContDiffAt ℝ 2 V (cut z x))
    (ht : ∀ t, C.y (cut z t) ⬝ᵥ V (cut z t) = 0) (i j : J) :
    C.baseD i (C.baseD j V) (cut z x) - C.baseD j (C.baseD i V) (cut z x) -
      ((cut z x).2 i • C.baseD j V (cut z x) - (cut z x).2 j • C.baseD i V (cut z x)) =
      skew (C.e j (cut z x)) (C.e i (cut z x)) (V (cut z x)) := by
  have h : C.baseD i (dv j V) (cut z x) - C.baseD j (dv i V) (cut z x) =
      (cut z x).2 i • C.baseD j V (cut z x) - (cut z x).2 j • C.baseD i V (cut z x) := by
    unfold baseD
    rw [← map_sub,dv_comm hd,map_sub,map_smul,map_smul]
  rw [C.baseD_twice hd ht,C.baseD_twice hd ht,← h,skew_apply]
  abel

lemma baseD_e (x : Sph) (i j : J) :
    C.baseD i (C.e j) (cut z x) - C.baseD j (C.e i) (cut z x) =
      (cut z x).2 i • C.e j (cut z x) - (cut z x).2 j • C.e i (cut z x) := by
  have h : dv i (C.e j) (cut z x) - dv j (C.e i) (cut z x) =
      (cut z x).2 i • C.e j (cut z x) - (cut z x).2 j • C.e i (cut z x) :=
    dv_comm ((C.y_smooth x).of_le (by norm_num)) i j
  rw [baseD,baseD,← map_sub,h,map_sub,map_smul,map_smul,project_eq (C.e_tan j x),
    project_eq (C.e_tan i x)]

lemma pull_expand (i : J) (V : Vector) (p : X) :
    C.pull i V p = C.baseD i V p + skew (C.grad p) (C.e i p) (V p) := rfl

lemma pull_twice {V : Vector} {x : Sph} (hd : ContDiffAt ℝ 2 V (cut z x))
    (ht : C.y (cut z x) ⬝ᵥ V (cut z x) = 0) (i j : J) :
    let p := cut z x
    C.pull i (C.pull j V) p =
      C.baseD i (C.baseD j V) p +
        (skew (C.baseD i C.grad p) (C.e j p) (V p) +
          skew (C.grad p) (C.baseD i (C.e j) p) (V p) +
          skew (C.grad p) (C.e j p) (C.baseD i V p)) +
        (skew (C.grad p) (C.e i p) (C.baseD j V p) +
          skew (C.grad p) (C.e i p) (skew (C.grad p) (C.e j p) (V p))) := by
  dsimp only
  have hv := hd.differentiableAt (by norm_num)
  have hh : ContDiffAt ℝ 1 (dv j V) (cut z x) := dv_smooth (k := 1) (by norm_num; exact hd) j
  have h₁ := project_diff (C.y_diff x) (hh.differentiableAt one_ne_zero)
  have h₂ := skew_diff (C.grad_diff x) (C.e_diff j x) hv
  unfold pull
  rw [dv_add h₁ h₂,map_add,dv_skew (C.grad_diff x) (C.e_diff j x) hv,
    project_skew (C.grad_tan x) (C.e_tan j x) ht,map_add]
  rfl

lemma skew_bracket (x : Sph) (i j : J) (w : V3) :
    let p := cut z x
    skew (C.grad p) (C.baseD i (C.e j) p) w - skew (C.grad p) (C.baseD j (C.e i) p) w =
      p.2 i • skew (C.grad p) (C.e j p) w - p.2 j • skew (C.grad p) (C.e i p) w := by
  dsimp only
  rw [sub_eq_iff_eq_add.mp (C.baseD_e x i j)]
  simp only [skew_apply,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  module

/-- The round curvature and the conformal correction in an arbitrary
oriented target frame. -/
theorem pull_curvature {V : Vector} {x : Sph} (hd : ContDiffAt ℝ 2 V (cut z x))
    (ht : ∀ t, C.y (cut z t) ⬝ᵥ V (cut z t) = 0) (i j : J)
    {a b : V3} (F : Frame a b (C.y (cut z x))) :
    let p := cut z x
    C.commutator i j V p =
      (1 - (fderiv ℝ M.H (C.y p) a ⬝ᵥ a + fderiv ℝ M.H (C.y p) b ⬝ᵥ b)) •
        skew (C.e j p) (C.e i p) (V p) := by
  dsimp only
  let p := cut z x
  have h (l : J) :
      C.baseD l C.grad p = project (C.y p) (fderiv ℝ M.H (C.y p) (C.e l p)) := by
    unfold baseD grad
    rw [dv_comp (M.cH.differentiable one_ne_zero _) (C.y_diff x)]
    rfl
  have he := skew_trace F (C.e_tan j x) (C.e_tan i x) (fderiv ℝ M.H (C.y p)) (V p)
  rw [← h,← h] at he
  have hb := C.skew_bracket x i j (V p)
  have hs := C.baseD_comm hd ht i j
  have hc := skew_comm F (C.grad_tan x) (C.e_tan i x) (C.e_tan j x) (V p)
  rw [commutator,C.pull_twice hd (ht x),C.pull_twice hd (ht x),
    C.pull_expand j V,C.pull_expand i V,smul_add,smul_add,sub_smul,one_smul,
    ← he,← hs]
  rw [sub_eq_iff_eq_add.mp hb,hc]
  abel

end Chart

end NullPenrose.Uniformization.FG
end
