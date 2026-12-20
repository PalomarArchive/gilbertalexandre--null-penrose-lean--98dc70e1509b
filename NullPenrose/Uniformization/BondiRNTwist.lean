module

public import NullPenrose.Uniformization.BondiRNKoszul
public import NullPenrose.Uniformization.BondiTiltedFlux

/-!
# Symmetry and twist of the exterior Jacobi coframe

The ambient potential is used only through tangent derivatives.
The radial component of its ambient gradient contributes an isotropic
term to the angular Hessian. Thus the comparison rows have zero twist.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open NullPenrose.SphereGreenOperator NullPenrose.Uniformization.Bondi
open NullPenrose.Potential.Schauder

variable {p : V3 → ℝ} (hp : Generates Z p)

include hp

lemma gradient_with_normal {x : V3} (hx : x ⬝ᵥ x = 1) (v : V3) :
    v ⬝ᵥ Z.b x = fderiv ℝ p x v - (v ⬝ᵥ x) * fderiv ℝ p x x := by
  have ht : x ⬝ᵥ (v - (v ⬝ᵥ x) • x) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,hx,smul_eq_mul,mul_one,dotProduct_comm,sub_self]
  have hg := hp.2 x hx _ ht
  rw [map_sub,map_smul,smul_eq_mul,dotProduct_sub,dotProduct_smul,Z.htan _ hx,smul_zero,
    sub_zero,dotProduct_comm (Z.b x) v] at hg
  exact hg.symm

lemma angular_hessian {x : V3} (hx : x ⬝ᵥ x = 1) {u v : V3}
    (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    fderiv ℝ Z.b x u ⬝ᵥ v = fderiv ℝ (fderiv ℝ p) x u v - (v ⬝ᵥ u) * fderiv ℝ p x x := by
  obtain ⟨x,rfl⟩ := Sky.point_of_unit hx
  let V := ContinuousLinearMap.apply ℝ ℝ v
  have hF := (dotLV v).hasFDerivAt.comp (pt x)
    (Z.hb.differentiable (by norm_num) _).hasFDerivAt
  have hP := ((hp.1.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (pt x)).hasFDerivAt
  have hG := (V.hasFDerivAt.comp (pt x) hP).sub ((dotLV v).hasFDerivAt.mul
    (hP.clm_apply (hasFDerivAt_id _)))
  have he : ∀ y : Sph, ((dotLV v) ∘ Z.b) (pt y) =
      (V ∘ fderiv ℝ p - (⇑(dotLV v)) * fun x => fderiv ℝ p x x) (pt y) :=
    fun y => gradient_with_normal hp (pt_dot_self y) v
  have hh := Rest.tangent_congr he hF.differentiableAt hG.differentiableAt hu
  erw [hF.fderiv,hG.fderiv] at hh
  simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,
    _root_.add_apply,_root_.smul_apply,smul_eq_mul,
    show dotLV v (pt x) = 0 from hv,zero_mul,zero_add] at hh
  rw [dotProduct_comm]
  rw [mul_comm]
  exact hh

lemma symmetric : Global.ClosedForm Z.b := by
  intro x hx u v hu hv
  rw [angular_hessian hp hx hu hv,angular_hessian hp hx hv hu,
    hp.1.contDiffAt.isSymmSndFDerivAt (by norm_num) u v,dotProduct_comm]

lemma hessian_symm (ω : Angle) : (Z.H ω).IsSymm := by
  ext i j
  rw [transpose_apply,H_entry,H_entry]
  exact symmetric hp _ (nVec_dot_self _ _) _ _ (basis_tangent Z ω i) (basis_tangent Z ω j)

omit hp

lemma Basis.wronskian {q : ℝ → ℝ} {c : ℝ} (B : Basis q c) (hs : 0 ≤ s)
    (x y a b : ℝ) :
    (B.mode x y).val s * (B.mode a b).vel s -
      (B.mode x y).vel s * (B.mode a b).val s = x*b - y*a := by
  dsimp only [mode]
  linear_combination (x*b-y*a) * B.normalized s hs

def predicted (N : Beam) (s : ℝ) := frame N.θ N.a N.d N.H (N.r s)

lemma predicted_jet (N : Beam) (hh : N.H.IsSymm) :
    ∃ V : ℝ → M2, ∀ s ≥ 0,
      (∀ i j, HasDerivAt (fun t => predicted N t i j) (V s i j) s) ∧
        ((predicted N s)ᵀ * V s).IsSymm := by
  choose B hB using row_basis N
  let Y (i j : Fin 2) := (B i).mode ((1:M2) i j) (N.H i j)
  let V : ℝ → M2 := fun s => Matrix.of fun i j => (Y i j).vel s
  refine ⟨V,fun s hs => ⟨fun i j => ?_,?_⟩⟩
  · rw [show (fun t => predicted N t i j) = (Y i j).val from (funext (hB i j)).symm]
    exact (Y i j).first s hs
  ext i j
  have he (k : Fin 2) :
      predicted N s k j * V s k i - V s k j * predicted N s k i =
        (1:M2) k j * N.H k i - N.H k j * (1:M2) k i := by
    rw [predicted,←hB,←hB]
    exact (B k).wronskian hs _ _ _ _
  have hg : ((1:M2)ᵀ * N.H - N.Hᵀ * (1:M2)) j i = 0 := by
    rw [transpose_one,one_mul,mul_one,hh.eq,sub_self,Matrix.zero_apply]
  simp only [transpose_apply,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] at hg ⊢
  linarith only [he 0,he 1,hg]

lemma predicted_ratio (N : Beam) (i j : Fin 2) :
    Tendsto (fun t => predicted N t i j / t) atTop (𝓝 ((1:M2) i j)) := by
  obtain ⟨B,hB⟩ := row_basis N i
  have hd := ((B.mode_tends ((1:M2) i j) (N.H i j)).div_atTop tendsto_id).add_const
    ((1:M2) i j)
  rw [zero_add] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [predicted,←hB]
  simp only [id_eq]
  field_simp
  ring

end Exterior

end NullPenrose.ShearedFit.RN
