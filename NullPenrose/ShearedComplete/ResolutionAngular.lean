module

public import NullPenrose.ShearedComplete.ResolutionCurrent

/-!
# Cancellation of curvature and connection terms on tilted cuts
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
open Polar FiniteInequality


open NullPenrose.ShearedComplete NullPenrose.Characteristic.ChargedResolution
open scoped ContDiff

namespace Resolution

namespace Lens

variable (A : Lens)

/-- The optical computation is extended to a constant time strip so angular
derivatives can be taken at all labels simultaneously. -/
def auxiliaryCone := A.family.metric.induced A.W 0 0 A.smooth_W continuous_const
  continuous_const A.auxiliary (fun _ _ => le_rfl)

lemma aux_delay : A.auxiliaryCone.u = A.u := by
  funext x
  change A.R + A.u x - A.R = _
  abel

lemma saturated : A.auxiliaryCone.Saturated := by
  intro x hx
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [A.aux_delay]
  have h := A.family.metric.q_volume A.family.convergence (θ,φ) (s:=0) ⟨le_rfl,A.R_pos.le⟩
  refine h.trans ((A.volume (θ,φ) 0).trans ?_)
  rw [zero_add]

lemma slot {s : ℝ} {x : V3} (hx : x ∈ S2) (hs : s ∈ Icc 0 A.R) :
    A.S.rawJ A.W (s,x) = A.W (s,x) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  change A.family.metric.rawJ A.W _ = _
  rw [← A.family.metric.flux_eq A.family.convergence A.W (θ,φ) hs]
  refine (A.saturated.hodge (θ,φ) hs).trans ?_
  change tproj _ (A.W _) = _
  have he := A.sheet.hWtan s θ φ
  change A.W _ ⬝ᵥ nVec θ φ = 0 at he
  rw [tproj,he,zero_smul,sub_zero]

lemma cancel {s : ℝ} (hs : s ∈ Ico 0 A.R) (θ φ : ℝ) :
    jdiv (A.S.rawJ A.W) s θ φ = -jdiv A.auxiliaryCone.fitted.H s θ φ := by
  let S := A.family.metric
  have hg := S.smoothJ_near A.W (z := (s,nVec θ φ)) ⟨nVec_dot_self _ _,hs.1,hs.2.le⟩
  have he : jdiv (A.S.rawJ A.W) s θ φ = jdiv (S.smoothJ A.W) s θ φ := by
    change jdiv (S.rawJ A.W) _ _ _ = _
    simp only [jdiv,hg.fderiv_eq]
  rw [he]
  let F := A.auxiliaryCone.fitted.H
  have hF : ContDiff ℝ 1 F := A.auxiliaryCone.fitted_smooth.H_C1
  have hid : jdiv (S.smoothJ A.W) s θ φ = jdiv (-F) s θ φ := by
    have hJ := S.smoothJ_C1 A.W A.smooth_W
    have hN : ContDiff ℝ 1 (-F) := hF.neg
    rw [jdiv_slice hJ,jdiv_slice hN]
    refine divS_congr_S2 (contDiff_slice hJ _) (contDiff_slice hN _) ?_ θ φ
    intro t f
    have hx := SphereGreenOperator.RotFamily.nVec_mem_S2 t f
    rw [(S.smoothJ_near A.W (z:=(s,nVec t f)) ⟨hx,hs.1,hs.2.le⟩).eq_of_nhds]
    change A.S.rawJ A.W (s,nVec t f) = -A.auxiliaryCone.fitted.H (s,nVec t f)
    rw [A.slot hx ⟨hs.1,hs.2.le⟩,A.saturated.spin (t,f) hs,A.aux_delay,
      A.W_value (by linarith [(A.inside_at hx).1,hs.1]),neg_div,neg_smul]
  rw [hid]
  change jdiv (-F) _ _ _ = -jdiv F _ _ _
  simp [jdiv,fderiv_neg,neg_dotProduct,add_comm]

end Lens

end Resolution

end

end NullPenrose.ShearedFit
