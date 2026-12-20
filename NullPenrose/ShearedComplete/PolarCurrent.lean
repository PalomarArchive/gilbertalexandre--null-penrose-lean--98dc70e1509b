module

public import NullPenrose.ShearedComplete.PolarMatter

/-!
# Continuous representative of the mixed current

The physical momentum equation recovers the current by differentiating the
difference between the coframe divergence and the cofactor-weighted connection.
The representative agrees on the open segment. Its one-sided traces inherit
the dominant energy condition by continuity.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)

lemma project_smul (U : Fin 2 → V3) (c : ℝ) (v : V3) : project U (c • v) = c • project U v := by
  ext i
  exact smul_dotProduct _ _ _

lemma project_add (U : Fin 2 → V3) (v w : V3) : project U (v+w) = project U v + project U w := by
  ext i
  exact add_dotProduct _ _ _

lemma project_sub (U : Fin 2 → V3) (v w : V3) : project U (v-w) = project U v - project U w := by
  ext i
  exact sub_dotProduct _ _ _

lemma recover_covector (M : M2) (hm : M.det ≠ 0) (p : Plane) :
    (1 / M.det) • (Mᵀ *ᵥ P M p) = p := by
  ext i
  rw [Matrix.det_fin_two] at hm ⊢
  fin_cases i <;> simp [P] <;> field_simp <;> ring

namespace Physical

open Polar

variable (S : Physical)

def columns (z : Base) : V3 := tproj z.2 (Screen.columns S.C z)
def weight (z : Base) : V3 := tproj z.2 (Screen.trans (S.C z) (tproj z.2 (S.W z.1 z.2)))

def difference (z : Base) : V3 := S.columns z - S.weight z
def total (z : Base) : V3 := S.columns z + S.weight z

def force (z : Base) : V3 := S.A z (S.total z) - radial S.difference z

def J (z : Base) : V3 := (1 / S.q z) • tangentPart z.2 (dual (S.Eamb z)) (S.force z)

lemma columns_C1 : ContDiff ℝ 1 S.columns :=
  contDiff_tproj contDiff_snd (Screen.columns_smooth S.C_C2)

lemma weight_C1 : ContDiff ℝ 1 S.weight :=
  contDiff_tproj contDiff_snd (Screen.trans_smooth (S.C_C2.of_le (by norm_num))
    (contDiff_tproj contDiff_snd S.hW))

lemma difference_C1 : ContDiff ℝ 1 S.difference := S.columns_C1.sub S.weight_C1
lemma total_C1 : ContDiff ℝ 1 S.total := S.columns_C1.add S.weight_C1

lemma force_cont : Continuous S.force :=
  (S.A_C1.continuous.clm_apply S.total_C1.continuous).sub (radial_cont S.difference_C1)

lemma J_cont : Continuous S.J :=
  (continuous_const.div S.q_C2.continuous (fun z => (S.q_pos z).ne')).smul
    ((smooth_tangentPart contDiff_snd (smooth_dual S.Eamb_C2)).continuous.clm_apply S.force_cont)

lemma J_tan {x : V3} (hx : x ∈ S2) (s : ℝ) : S.J (s,x) ⬝ᵥ x = 0 := by
  rw [J, smul_dotProduct, tangentPart_apply, tproj_tangent hx, smul_zero]

variable (ω : ℝ × ℝ) {s : ℝ}

lemma columns_eq (s : ℝ) :
    project (axes ω) (S.columns (s,nVec ω.1 ω.2)) = L (S.d ω s) := by
  rw [columns, project_tangent (axes_frame ω)]
  exact funext fun i => Screen.columns_jet S.C_C2 s (axes_frame ω) i

lemma weight_eq (hs : s ∈ Icc 0 (S.X ω).T) :
    project (axes ω) (S.weight (s,nVec ω.1 ω.2)) = P (E (S.X ω) s) (components S.W ω s) := by
  rw [weight, project_tangent (axes_frame ω)]
  exact funext fun i => Screen.trans_component (axes_frame ω) (S.realize ω s hs) _ i

lemma difference_eq (hs : s ∈ Icc 0 (S.X ω).T) :
    project (axes ω) (S.difference (s,nVec ω.1 ω.2)) = S.derivativeForm ω s := by
  rw [difference, project_sub, S.columns_eq, S.weight_eq ω hs]
  rfl

lemma total_eq (hs : s ∈ Icc 0 (S.X ω).T) :
    project (axes ω) (S.total (s,nVec ω.1 ω.2)) = S.plusForm ω s := by
  rw [total, project_add, S.columns_eq, S.weight_eq ω hs]
  rfl

lemma total_tan (s : ℝ) : S.total (s,nVec ω.1 ω.2) ⬝ᵥ nVec ω.1 ω.2 = 0 := by
  simp [total, columns, weight, add_dotProduct, tproj_tangent (nVec_dot_self _ _)]

lemma force_eq (hs : s ∈ Ioo 0 (S.X ω).T) :
    project (axes ω) (S.force (s,nVec ω.1 ω.2)) = P (E (S.X ω) s) (components S.Jm ω s) := by
  have hc := Ioo_subset_Icc_self hs
  rw [force, project_sub, block_apply (axes_frame ω) _ (S.total_tan ω s),
    S.block_A ω hc, S.total_eq ω hc]
  ext i
  have hd := radial_deriv (S.difference_C1.differentiable one_ne_zero (s,nVec ω.1 ω.2))
  have h := hasDerivAt_dot hd (hasDerivAt_const s (axes ω i))
  rw [dotProduct_zero, add_zero] at h
  have he := h.unique ((S.vector_equation ω hs i).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs)
      (fun t ht => congrFun (S.difference_eq ω (Ioo_subset_Icc_self ht)) i)))
  rw [Pi.sub_apply, project, he, sub_sub_cancel]

theorem J_eq (hs : s ∈ Ioo 0 (S.X ω).T) :
    project (axes ω) (S.J (s,nVec ω.1 ω.2)) = components S.Jm ω s := by
  have hc := Ioo_subset_Icc_self hs
  rw [J, project_smul, block_projected (axes_frame ω), block_dual, S.block_E ω hc,
    S.force_eq ω hs, S.q_det ω hc, recover_covector _ (det_E_pos _ hs.1.le).ne']

end Physical


namespace Polar

variable (S : Polar) (ω : ℝ × ℝ) {s : ℝ}

lemma hInv_project (hs : s ∈ Icc 0 (S.X ω).T) (v : V3) :
    project (axes ω) (S.hInv (s,nVec ω.1 ω.2) v) =
    ((1 / (E (S.X ω) s).det) • (adj (E (S.X ω) s) * (adj (E (S.X ω) s))ᵀ)) *ᵥ
      project (axes ω) v := by
  rw [← S.block_hInv ω hs, hInv, _root_.smul_apply, project_smul,
    block_projected (axes_frame ω), block_smul, block_tangentPart (axes_frame ω),
    Matrix.smul_mulVec]

lemma cofactor_quadratic (M : M2) (hm : M.det ≠ 0) (v : Plane) :
    let u := ((1 / M.det) • (adj M * (adj M)ᵀ)) *ᵥ v
    (u 0 * v 0 + u 1 * v 1) / M.det =
    NullConstraints.evF M v 0 ^ 2 + NullConstraints.evF M v 1 ^ 2 := by
  dsimp only
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp [NullConstraints.evF, NullConstraints.tinv, cof, adj]
  field_simp
  ring

lemma hInv_square (hs : s ∈ Icc 0 (S.X ω).T) (v : V3) :
    S.hInv (s,nVec ω.1 ω.2) v ⬝ᵥ v / S.q (s,nVec ω.1 ω.2) =
    NullConstraints.evF (E (S.X ω) s) (project (axes ω) v) 0 ^ 2 +
    NullConstraints.evF (E (S.X ω) s) (project (axes ω) v) 1 ^ 2 := by
  rw [(axes_frame ω).dot_eq, S.hInv_tan (nVec_dot_self _ _), zero_mul, add_zero,
    S.q_det ω hs]
  change (project (axes ω) (S.hInv (s,nVec ω.1 ω.2) v) 0 * project (axes ω) v 0 +
          project (axes ω) (S.hInv (s,nVec ω.1 ω.2) v) 1 * project (axes ω) v 1) / _ = _
  rw [S.hInv_project ω hs]
  exact cofactor_quadratic _ (det_E_pos _ hs.1).ne' _

end Polar

namespace Physical

variable (S : Physical)

theorem current_bound (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let z := (s,nVec ω.1 ω.2)
    S.hInv z (S.J z) ⬝ᵥ S.J z / S.q z ≤ 4 * S.j z * S.e s (nVec ω.1 ω.2) := by
  let f : Base → ℝ := fun z => S.hInv z (S.J z) ⬝ᵥ S.J z / S.q z
  let g : Base → ℝ := fun z => 4 * S.j z * S.e z.1 z.2
  have hf : Continuous f := ((S.hInv_C2.continuous.clm_apply S.J_cont).dotProduct
      S.J_cont).div S.q_C2.continuous (fun z => (S.q_pos z).ne')
  have hg : Continuous g := (continuous_const.mul S.j_cont).mul S.he
  have hc : Continuous (fun t : ℝ => (t,nVec ω.1 ω.2)) :=
    continuous_id.prodMk continuous_const
  rw [← closure_Ioo (S.X ω).hT.ne] at hs
  refine le_on_closure (fun t ht => ?_) (hf.comp hc).continuousOn (hg.comp hc).continuousOn hs
  have hm := Ioo_subset_Icc_self ht
  unfold Function.comp f g
  rw [S.hInv_square ω hm, S.J_eq ω ht, S.j_eq ω hm]
  exact (S.cone ω t hm).2

theorem current_cone : S.toPolar.Dominant (fun s x => S.J (s,x)) S.e := by
  intro ω s hs
  refine ⟨(S.cone ω s hs).1, ?_⟩
  have h := S.current_bound ω hs
  dsimp only at h
  rw [S.hInv_square ω hs, S.j_eq ω hs] at h
  exact h

end Physical

end

end NullPenrose.ShearedFit
