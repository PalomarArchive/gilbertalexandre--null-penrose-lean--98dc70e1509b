module

public import NullPenrose.ShearedComplete.FiniteCoframe
public import NullPenrose.ShearedComplete.PolarLaw

/-!
# Computing the mixed Ricci contraction on the finite sheet

The connection is prescribed only on the inner branch. Its equation then
determines the mixed current pointwise. The resulting ambient expression
uses the full coframe divergence and gives both coordinate equations, with
no choice of the comparison impact or its axes.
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

lemma reconstruct_force (M : M2) (hm : M.det ≠ 0) (p : Plane) :
    P M ((1 / M.det) • (Mᵀ *ᵥ p)) = p := by
  rw [P_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, cof_mul_transpose,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, one_div, inv_mul_cancel₀ hm, one_smul]

/-- The connection and the characteristic sources on the finite branch.
The two other matter contractions are determined by the geometry. -/
structure Incoming extends FiniteCoframe where
  W : Screen.Base → V3
  e : Screen.Base → ℝ
  p : V3 → ℝ
  torsion : ContDiff ℝ 1 W
  energy : Continuous e
  pressure : Continuous p

namespace Incoming

open Polar

variable (S : Incoming)

def columns (z : Base) : V3 := tproj z.2 (Screen.columns S.polar.C z)
def weight (z : Base) : V3 := tproj z.2 (Screen.trans (S.polar.C z) (tproj z.2 (S.W z)))
def difference (z : Base) : V3 := S.columns z - S.weight z
def total (z : Base) : V3 := S.columns z + S.weight z

/-- Cofactor times the mixed current. -/
def force (z : Base) : V3 := S.polar.A z (S.total z) - radial S.difference z

/-- The mixed Ricci contraction, recovered in the angular tangent bundle. -/
def mixedRicci (z : Base) : V3 :=
  (1 / S.polar.q z) • tangentPart z.2 (dual (S.polar.Eamb z)) (S.force z)

lemma columns_C1 : ContDiff ℝ 1 S.columns :=
  contDiff_tproj contDiff_snd (Screen.columns_smooth S.polar.C_C2)

lemma weight_C1 : ContDiff ℝ 1 S.weight :=
  contDiff_tproj contDiff_snd (Screen.trans_smooth (S.polar.C_C2.of_le (by norm_num))
    (contDiff_tproj contDiff_snd S.torsion))

lemma mixed_cont : Continuous S.mixedRicci := by
  have hd : ContDiff ℝ 1 S.difference := S.columns_C1.sub S.weight_C1
  have ht : Continuous S.total := S.columns_C1.continuous.add S.weight_C1.continuous
  have hf : Continuous S.force :=
    (S.polar.A_C1.continuous.clm_apply ht).sub (radial_cont hd)
  exact (continuous_const.div S.polar.q_C2.continuous (fun z => (S.polar.q_pos z).ne')).smul
    ((smooth_tangentPart contDiff_snd (smooth_dual S.polar.Eamb_C2)).continuous.clm_apply hf)

lemma mixed_tangent {x : V3} (hx : x ∈ S2) (s : ℝ) : S.mixedRicci (s,x) ⬝ᵥ x = 0 := by
  rw [mixedRicci, smul_dotProduct, tangentPart_apply, tproj_tangent hx, smul_zero]

variable (ω : ℝ × ℝ) {s : ℝ}

lemma columns_eq (s : ℝ) :
    project (axes ω) (S.columns (s,nVec ω.1 ω.2)) = L (S.polar.d ω s) := by
  rw [columns, project_tangent (axes_frame ω)]
  exact funext fun i => Screen.columns_jet S.polar.C_C2 s (axes_frame ω) i

lemma weight_eq (hs : s ∈ Icc 0 (S.polar.X ω).T) :
    project (axes ω) (S.weight (s,nVec ω.1 ω.2)) =
    P (E (S.polar.X ω) s) (components S.W.curry ω s) := by
  rw [weight, project_tangent (axes_frame ω)]
  exact funext fun i => Screen.trans_component (axes_frame ω) (S.polar.realize ω s hs) _ i

lemma total_tan (s : ℝ) : S.total (s,nVec ω.1 ω.2) ⬝ᵥ nVec ω.1 ω.2 = 0 := by
  simp [total, columns, weight, add_dotProduct, tproj_tangent (nVec_dot_self _ _)]

lemma force_eq (hs : s ∈ Icc 0 (S.polar.X ω).T) :
    project (axes ω) (S.force (s,nVec ω.1 ω.2)) =
      P (E (S.polar.X ω) s) (components S.mixedRicci.curry ω s) := by
  rw [components, Function.curry, mixedRicci, project_smul, block_projected (axes_frame ω),
    block_dual, S.polar.block_E ω hs, S.polar.q_det ω hs,
    reconstruct_force _ (det_E_pos _ hs.1).ne']

/-- Both coordinate equations hold with precisely the computed mixed current. -/
theorem momentum : S.polar.MomentumEquation S.W.curry S.mixedRicci.curry := by
  apply S.polar.momentum_of_vector (W := S.W.curry) (Jm := S.mixedRicci.curry) S.torsion
  intro ω s hs i
  have hc := Ioo_subset_Icc_self hs
  have he := S.force_eq ω hc
  rw [force, project_sub, block_apply (axes_frame ω) _ (S.total_tan ω s),
    S.polar.block_A ω hc, total, project_add, S.columns_eq, S.weight_eq ω hc] at he
  have hd : ContDiff ℝ 1 S.difference := S.columns_C1.sub S.weight_C1
  have hh := hasDerivAt_dot
    (radial_deriv (hd.differentiable one_ne_zero (s,nVec ω.1 ω.2)))
    (hasDerivAt_const s (axes ω i))
  rw [dotProduct_zero, add_zero] at hh
  rw [← he, Pi.sub_apply, sub_sub_cancel]
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  change _ = project (axes ω) (S.difference (t,nVec ω.1 ω.2)) i
  rw [difference,project_sub,S.columns_eq,S.weight_eq ω (Ioo_subset_Icc_self ht)]
  rfl

end Incoming


end

end NullPenrose.ShearedFit
