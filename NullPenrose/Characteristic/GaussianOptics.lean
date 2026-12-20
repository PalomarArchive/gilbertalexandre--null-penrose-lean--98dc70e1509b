module

public import NullPenrose.Characteristic.GaussianHessian

/-!
# The null Ricci component before imposing an energy condition

Both the Riccati focusing term and the nonnegative null curvature
hypothesis of the optical construction follow from the Riemann tensor
of the ambient metric.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Chart

variable (C : Chart)

lemma tidal {z : Base} (hz : z ∈ tube C.S.T) (u v a : V3) :
    C.M.R (atH z) (C.B z u) (C.B z v) (C.B z a) ell ell (C.B z a) =
      -(C.M.G (atH z) ell ell (C.B z a) (C.B z a)) / 2 +
      (C.M.d (atH z) ell (C.B z a) (C.B z u) / 2) ^ 2 +
      (C.M.d (atH z) ell (C.B z a) (C.B z v) / 2) ^ 2 := by
  have ha := C.B_tan (z := z) hz.1 a
  have hu := C.B_tan (z := z) hz.1 u
  have hv := C.B_tan (z := z) hz.1 v
  have qi : C.M.Q (atH z) ell ell = 0 := by
    change C.M.g _ 0 0 = 0
    rw [map_zero]
  have hi (a : Event) : inner ell a = 0 := zero_dotProduct _
  rw [C.M.R_formula, C.M.G_symm' _ ell (C.B z a) (C.B z a) ell,
    C.G_null hz ha (ell_tan _) rfl rfl, C.G_null hz (ell_tan _) ha rfl rfl,
    C.G_null hz ha ha rfl rfl, inner_symm (C.B z a) ell, hi, hi, qi]
  simp only [Raw.contraction, C.M.K_symm _ ell (C.B z a), C.K_axis hz ha hu rfl rfl,
    C.K_axis hz ha hv rfl rfl, C.K_pair hz ha, C.K_null hz hu, C.K_null hz hv,
    C.K_null hz (ell_tan _), C.K_null hz (other_tan _)]
  ring

lemma longitudinal_entry (A : Base → Endo) (ω : ℝ × ℝ) (s : ℝ) (i j : Fin 2) :
    let z := (s,nVec ω.1 ω.2)
    tangentPart z.2 (A z) (C.I z (axes ω j)) ⬝ᵥ C.I z (axes ω i) =
      ((inverse (skyBlock C.S.Q ω s))ᵀ * skyBlock A ω s * inverse (skyBlock C.S.Q ω s)) i j := by
  let z := (s,nVec ω.1 ω.2)
  let F := axes_frame ω
  let M := tangentPart z.2 (A z)
  have ht := (C.I_plane (z := z) F.hxx).tangent
  have hm := (plane_project F.hxx (A z)).tangent
  have hh := block_comp F (dual (C.I z)) (M.comp (C.I z)) (fun _ => hm _)
  rw [block_dual, block_comp F _ _ (fun _ => ht _)] at hh
  dsimp only
  rw [← C.I_block, Matrix.mul_assoc]
  change _ = ((block (axes ω) (C.I z))ᵀ * (block (axes ω) (A z) * block (axes ω) (C.I z))) i j
  rw [← block_tangentPart F (A z), ← hh, block, Matrix.of_apply,
    ContinuousLinearMap.comp_apply, dual_dot, ContinuousLinearMap.comp_apply]
  rw [dotProduct_comm]

end Chart

def inFrame (M H : M2) := (inverse M)ᵀ * H * inverse M

lemma frame_trace {M : M2} (hm : M.det ≠ 0) (A : M2) :
    Matrix.trace (inFrame M A) = Matrix.trace (inverse (Mᵀ * M) * A) := by
  have hi : inverse M * (inverse M)ᵀ = inverse (Mᵀ * M) := by
    rw [← Parallel.gram_inverse hm, ← Matrix.mul_assoc, inverse_left _ hm, Matrix.one_mul]
  rw [inFrame, Matrix.trace_mul_cycle, ← hi]

lemma frame_square {M : M2} (hm : M.det ≠ 0) (A : M2) :
    Matrix.trace (inFrame M A * inFrame M A) =
      Matrix.trace (inverse (Mᵀ * M) * A * (inverse (Mᵀ * M) * A)) := by
  have hi : inverse M * (inverse M)ᵀ = inverse (Mᵀ * M) := by
    rw [← Parallel.gram_inverse hm, ← Matrix.mul_assoc, inverse_left _ hm, Matrix.one_mul]
  rw [inFrame, ← Matrix.mul_assoc _ _ (inverse M), Matrix.trace_mul_comm _ (inverse M),
    ← hi]
  simp only [Matrix.mul_assoc]

lemma focus_identity {M : M2} (hm : M.det ≠ 0) (V A : M2)
    (hv : inFrame M V 0 1 = inFrame M V 1 0) :
    -(inFrame M A 0 0) / 2 + (inFrame M V 0 0 / 2)^2 + (inFrame M V 0 1 / 2)^2 +
      (-(inFrame M A 1 1) / 2 + (inFrame M V 1 0 / 2)^2 + (inFrame M V 1 1 / 2)^2) =
        2 * metricFocus (Mᵀ * M) V A := by
  rw [metricFocus, metricShape, metricShape, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, ← frame_trace hm,
    ← frame_square hm]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, hv, smul_eq_mul]
  ring

namespace Chart

variable (C : Chart)

theorem null_ricci (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    let z := (s,nVec ω.1 ω.2)
    C.M.ricci (atH z) (C.B z (axes ω 0)) (C.B z (axes ω 1)) ell ell = 2 * C.S.j ω s := by
  let z := (s,nVec ω.1 ω.2)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have hd (i j : Fin 2) :
      C.M.d (atH z) ell (C.B z (axes ω i)) (C.B z (axes ω j)) =
      inFrame (skyBlock C.S.Q ω s) (skyBlock (radial C.S.q) ω s) i j :=
    by rw [C.longitudinal hz]; simpa only [B,horizontal,z,inFrame] using C.longitudinal_entry (radial C.S.q) ω s i j
  have hg (i j : Fin 2) :
      C.M.G (atH z) ell ell (C.B z (axes ω i)) (C.B z (axes ω j)) =
      inFrame (skyBlock C.S.Q ω s) (skyBlock (radial (radial C.S.q)) ω s) i j :=
    by rw [C.longitudinal_second hz]; simpa only [B,horizontal,z,inFrame] using C.longitudinal_entry (radial (radial C.S.q)) ω s i j
  dsimp only
  rw [Raw.ricci, C.M.R_first, C.M.R_last, sub_zero, sub_zero,
    C.tidal hz, C.tidal hz, hg, hg, hd, hd, hd, hd, ScreenMetric.j, ← C.S.Q_metric ω hs]
  exact focus_identity (C.S.Q_positive ω hs).ne' _ _
    ((hd 0 1).symm.trans ((C.M.d_symm ..).trans (hd 1 0)))

lemma null_stress (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    C.stress ν (s,nVec ω.1 ω.2) (axes ω 0) (axes ω 1) ell = 2 * C.S.j ω s := by
  have hz : (s,nVec ω.1 ω.2) ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  rw [stress, Raw.einstein, C.null_ricci ω hs, (C.null_product hz ell).1,
    ell_zero, neg_zero, mul_zero, sub_zero]

variable {C} {ν : ℝ}

theorem Dominant.convergence (h : C.Dominant ν) : C.S.NullConvergence := by
  intro ω s hs
  have hz : (s,nVec ω.1 ω.2) ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have ht : C.Future (s,nVec ω.1 ω.2) ell :=
    ⟨ell_tan _, zero_le_one, le_rfl, by rw [(C.null_product hz ell).1, ell_zero, neg_zero]⟩
  have hh := h _ hz _ _ (axes_frame ω) ell ht
  rw [C.null_stress ν ω hs] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
