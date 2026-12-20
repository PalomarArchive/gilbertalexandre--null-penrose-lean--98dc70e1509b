module

public import NullPenrose.Characteristic.SpacetimeSharpness

/-!
# Connection correction on an equality cone

The graph may still be nonconstant in the rest sky. The graph tilt of
the unscaled connection cancels the logarithmic derivative of its radius.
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

namespace Chart.Radial

variable {C : Chart} {ν : ℝ} (hr : C.Radial ν)
include hr

lemma radius {x : V3} (hx : x ∈ S2) : C.S.R x = C.S.T x + C.S.aC := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have ht := C.S.hT _ hx
  have he := (C.S.graph (θ,φ)).symm.trans (hr (θ,φ) _ ⟨ht.le,le_rfl⟩).1
  have hs := congrArg (fun M : M2 => M 0 0) he
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at hs
  exact (sq_eq_sq₀ (C.S.hR _ hx).le (add_pos ht C.S.aC_pos).le).mp hs

lemma gradient (θ φ : ℝ) : tgrad C.S.R (nVec θ φ) = tgrad C.S.T (nVec θ φ) := by
  have hh := C.S.time.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hc : ContDiff ℝ 1 (fun _ : V3 => C.S.aC) := contDiff_const
  have he := tgrad_congr_S2 (C.S.size.of_le (by norm_num)) (hh.add hc)
    (fun a b => hr.radius (nVec_dot_self a b)) θ φ
  rw [he,congrFun (tgrad_add hh hc) _,tgrad_const,Pi.zero_apply,add_zero]

lemma rate {x : V3} (hx : x ∈ S2) :
    tangentPart x ((1/(2*C.S.R x ^ 2)) • dual (radial C.S.q (C.S.T x,x))) =
      tangentPart x ((1/C.S.R x) • ContinuousLinearMap.id ℝ V3) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have F := axes_frame (θ,φ)
  have ht := C.S.hT _ hx
  have he := (C.S.graph_shape (θ,φ)).symm.trans (hr (θ,φ) _ ⟨ht.le,le_rfl⟩).2.1
  have hs := congrArg Matrix.transpose he
  rw [Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_one] at hs
  apply map_ext F (plane_project hx _) (plane_project hx _)
  rw [block_tangentPart F,block_tangentPart F,block_smul,block_dual,block_smul,
    block_identity F,hr.radius hx]
  rw [hr.radius hx] at hs
  exact hs

lemma connection (θ φ : ℝ) : C.S.rawZ C.M.torsion (nVec θ φ) = 0 := by
  let x := nVec θ φ
  have hx : x ∈ S2 := nVec_dot_self _ _
  have ht := C.S.hT _ hx
  have hw := (hr (θ,φ) _ ⟨ht.le,le_rfl⟩).2.2.2.1
  have he := congrArg (fun M : Endo => M (tgrad C.S.T x)) (hr.rate hx)
  have hg (r : ℝ) (v : V3) : tproj x (r • v) = r • tproj x v := by
    rw [← tangentMap_apply,← tangentMap_apply,map_smul]
  simp only [tangentPart_apply,Screen.proj_eq (tgrad_tan C.S.T x hx),smul_apply,
    ContinuousLinearMap.id_apply,hg] at he
  dsimp only [ScreenMetric.rawZ]
  rw [hw,hr.gradient,he,zero_sub,neg_add_cancel]

end Chart.Radial

namespace Chart.Admissible

variable {C : Chart} {ν : ℝ} (H : C.Admissible ν)

lemma Z_eq (θ φ : ℝ) :
    (C.data H.dominant.convergence).Z (nVec θ φ) = C.S.rawZ C.M.torsion (nVec θ φ) := by
  let h := H.dominant.convergence
  let D := C.data h
  have hd := (C.S.collar_dominant h C.M.torsion (C.P h)
    C.torsion_C2 (C.P_C2 h) ν).mp H.optical.dominant
  exact (H.optical.Z_eq θ φ).symm.trans (C.S.graph_connection C.M.torsion (D.energy ν)
    D.p (C.torsion_C2.of_le (by norm_num)) (D.energy_cont ν) D.p_C2.continuous
    hd H.optical.expansion (θ,φ))

end Chart.Admissible

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
