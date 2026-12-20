module

public import NullPenrose.Uniformization.SobolevFrameCalculus
public import NullPenrose.Uniformization.FGTransportForm

/-!
# The matched moving frame

The normalized frame bᵢ is the pushed coordinate frame multiplied
by the radius ratio. Its pairings recover the source metric. The
connection pulled back from the round target with conformal
correction transports it by the source Christoffel coefficients.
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

def b (i : Idx) (x : Sph) := C.scale x • C.U i x

def baseD (i : Idx) (V : Sph → V3) (x : Sph) :=
  project (C.y x) (D i V x)

def pull (i : Idx) (V : Sph → V3) (x : Sph) :=
  C.baseD i V x + FG.skew (C.H x) (C.U i x) (V x)

lemma smooth_y : Smooth 3 C.y :=
  fun x => C.angularMap_c3.contDiffAt (shell_open.mem_nhds (shell_pt x))

lemma smooth_y1 : Smooth 1 C.y := C.smooth_y.lower (by norm_num)

lemma smooth_H : Smooth 1 C.H := Smooth.comp (F := C.M.H) C.M.cH C.smooth_y1

lemma smooth_scale : Smooth 2 C.scale := by
  have h : C.scale = fun x => C.r⁻¹ * C.M.R (C.y x) := by
    funext x
    rw [C.R_eq, inv_mul_cancel_left₀ C.positive.ne']
  rw [h]
  exact (Smooth.const _).mul ((C.smooth_y.lower (by norm_num)).comp C.M.cR)

lemma smooth_U (i : Idx) : Smooth 2 (C.U i) :=
  fun x => (C.frame_c2 i).contDiffAt (shell_open.mem_nhds (shell_pt x))

lemma smooth_b (i : Idx) : Smooth 2 (C.b i) := C.smooth_scale.smul (C.smooth_U i)

lemma smooth_Γ (l i j : Idx) : Smooth 1 (C.Γ l i j) :=
  fun x => (C.Γ_c1 l i j).contDiffAt (shell_open.mem_nhds (shell_pt x))

lemma D_y (i : Idx) (x : Sph) : D i C.y x = C.U i x := by
  change fderiv ℝ C.angularMap (pt x) (basis i) = _
  rw [angularMap_deriv,push_basis]

lemma D_H (i : Idx) (x : Sph) :
    D i C.H x = fderiv ℝ C.M.H (C.y x) (C.U i x) := by
  rw [← C.D_y]
  exact D_comp i x (C.M.cH.differentiable one_ne_zero _) C.smooth_y1

lemma D_U (i j : Idx) (x : Sph) : D i (C.U j) x = C.rhs i j x :=
  C.frame_deriv x i j

lemma D_scale (i : Idx) (x : Sph) : D i C.scale x = C.scale x * (C.H x ⬝ᵥ C.U i x) := by
  have he : (fun y => C.M.R (C.y y)) = fun y => C.r * C.scale y := funext C.R_eq
  have h := congrArg (fun f => D i f x) he
  rw [D_comp i x (C.M.cR.differentiable (by norm_num) _) C.smooth_y1, D_y,
    D_mul i x (Smooth.const C.r) C.smooth_scale.first, D_const, zero_mul, zero_add] at h
  have hd : fderiv ℝ C.M.R (C.y x) (C.U i x) =
      C.M.R (C.y x) * (C.H x ⬝ᵥ C.U i x) := C.M.derivative _ _ (C.U_tangent i x)
  rw [hd, C.R_eq, mul_assoc] at h
  exact (mul_left_cancel₀ C.positive.ne' h).symm

lemma D_Γ (i l j k : Idx) (x : Sph) :
    D i (C.Γ l j k) x = Sobolev.tangentD i (gamma (C.G-sphere) l j k) (pt x) := by
  let s := Sobolev.scale p
  exact D_trace i x (((C.extendsMetric.sub extends_sphere).gamma_cont l j k).differentiable
    one_ne_zero _)

lemma b_tangent (i : Idx) (x : Sph) : C.y x ⬝ᵥ C.b i x = 0 := by
  rw [b, dotProduct_smul, C.U_tangent, smul_zero]

lemma b_metric (i j : Idx) (x : Sph) : C.b i x ⬝ᵥ C.b j x = C.G i j (pt x) := by
  rw [C.U_metric,b,b,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma b_normal (x : Sph) : ∑ i, pt x i • C.b i x = 0 := by
  simp only [b, smul_comm (pt x _) (C.scale x), ← Finset.smul_sum, ← C.push_sum, C.push_normal,
    smul_zero]

lemma b_project (x : Sph) (i : Idx) :
    ∑ l, sphere i l (pt x) • C.b l x = C.b i x := by
  simp only [sphere,sub_smul,ite_smul,zero_smul,one_smul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_smul,← Finset.smul_sum,C.b_normal,smul_zero,sub_zero]

lemma baseD_tangent (i : Idx) (V : Sph → V3) (x : Sph) :
    C.y x ⬝ᵥ C.baseD i V x = 0 := project_tan (C.φ x) _

lemma pull_tangent (i : Idx) (V : Sph → V3) (x : Sph) :
    C.y x ⬝ᵥ C.pull i V x = 0 := by
  rw [pull,dotProduct_add,baseD_tangent,FG.skew_tangent (C.H_tangent x) (C.U_tangent i x),zero_add]

lemma pull_U (i j : Idx) (x : Sph) :
    C.pull i (C.U j) x = C.transport i j x - (C.H x ⬝ᵥ C.U i x) • C.U j x := by
  rw [pull,baseD,D_U,rhs,correction, map_add,project_eq (C.transport_tangent i j x),
    map_sub,map_sub,map_smul,map_sub,project_eq (C.H_tangent x),
    show project (C.y x) (C.y x) = 0 from project_self (C.φ x),sub_zero,
    map_smul,project_eq (C.U_tangent j x),map_smul,project_eq (C.U_tangent i x),FG.skew_apply]
  abel

variable {V W : Sph → V3} {a : Sph → ℝ}

lemma pull_smul (i : Idx) (x : Sph) (ha : Smooth 1 a) (hv : Smooth 1 V)
    (ht : C.y x ⬝ᵥ V x = 0) :
    C.pull i (fun y => a y • V y) x = D i a x • V x + a x • C.pull i V x := by
  simp only [pull, baseD, D_smul i x ha hv, map_add,map_smul,project_eq ht,smul_add,add_assoc]

lemma pull_sub (i : Idx) (x : Sph) (hv : Smooth 1 V) (hw : Smooth 1 W) :
    C.pull i (fun y => V y - W y) x = C.pull i V x - C.pull i W x := by
  simp only [pull,baseD,D_sub i x hv hw,map_sub]
  abel

lemma pull_sum (i : Idx) (x : Sph) {u : Idx → Sph → V3} (h : ∀ j, Smooth 1 (u j)) :
    C.pull i (fun y => ∑ j, u j y) x = ∑ j, C.pull i (u j) x := by
  simp only [pull,baseD,D_sum i x h,map_sum, Finset.sum_add_distrib]

theorem transport_frame (i j : Idx) (x : Sph) :
    C.pull i (C.b j) x = (∑ l, C.Γ l i j x • C.b l x) - pt x j • C.b i x := by
  unfold b
  rw [C.pull_smul i x C.smooth_scale.first (C.smooth_U j).first (C.U_tangent j x),
    C.D_scale, C.pull_U]
  simp only [transport,smul_sub,Finset.smul_sum,smul_comm _ (C.scale x),mul_smul]
  abel

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
