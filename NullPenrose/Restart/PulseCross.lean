module

public import NullPenrose.Restart.PulseMomentum

/-!
# Transverse trace from the original screen curvature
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


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Amplitude

variable (C : Amplitude) (δ Q ν : ℝ)

def pressure (z : Base) := δ * atSheet (C.trace Q ν) δ z

theorem pressure_smooth : ContDiff ℝ ∞ (C.pressure δ Q ν) :=
  contDiff_const.mul (sheet_smooth (C.trace_smooth Q ν) δ)

theorem pressure_initial (x : V3) : C.pressure δ Q ν (0,x) = 0 := by
  rw [pressure,atSheet,zero_div,C.trace_zero,mul_zero]

variable {δ T : ℝ} (hδ : 0 < δ) (hT : 2*δ ≤ T)

theorem pressure_eq (η : Angle) (s : ℝ) :
    (C.screen hδ hT).rawVolume (s,sky η) * C.pressure δ Q ν (s,sky η) =
      δ * (∫ t in (0:ℝ)..s/δ, C.transverse Q ν (δ,(sky η) 2) t) := by
  rw [C.screen_volume hδ hT,pressure,atSheet,trace,mul_left_comm]
  exact congrArg (δ * ·) (mul_div_cancel₀ _ (C.area_pos (δ,(sky η) 2) (s/δ)).ne')


theorem W_sq (s θ φ : ℝ) :
    C.W δ Q (s,nVec θ φ) ⬝ᵥ C.W δ Q (s,nVec θ φ) =
      (1-(cos θ)^2) * (C.connection Q (δ,cos θ) (s/δ))^2 := by
  rw [W,meridianField,smul_dotProduct,dotProduct_smul,
    height_norm (show nVec θ φ ∈ S2 from nVec_dot_self _ _),
    smul_eq_mul,smul_eq_mul,atSheet]
  change C.connection Q (δ,cos θ) (s/δ) *
    (C.connection Q (δ,cos θ) (s/δ) * (1-(cos θ)^2)) = _
  ring

theorem screen_cross_rhs {s : ℝ} (hs : s ∈ Icc 0 T) (θ φ : ℝ) :
    (C.screen hδ hT).rawCross (C.screen hδ hT).intrinsicGauss (C.W δ Q)
      (C.energy δ Q) ν s θ φ = C.transverse Q ν (δ,cos θ) (s/δ) := by
  let S := C.screen hδ hT
  have hv : S.rawVolume (s,nVec θ φ) = (C.r (δ,cos θ) (s/δ))^2 :=
    C.screen_volume hδ hT s (θ,φ)
  have hj : S.rawJ (C.W δ Q) (s,nVec θ φ) = C.W δ Q (s,nVec θ φ) :=
    C.screen_flux hδ hT (C.W δ Q) (θ,φ) s
      (C.W_tangent δ Q _ _ (nVec_dot_self _ _))
  have hd : jdiv (S.rawJ (C.W δ Q)) s θ φ =
      divergence (C.connection Q) (δ,cos θ) (s/δ) :=
    (C.screen_divergence hδ hT ((C.W_smooth δ Q).of_le (by norm_num))
      (C.W_tangent δ Q) hs θ φ).trans (meridian_div (C.connection_smooth Q) δ s θ φ)
  have he : C.energy δ Q (s,nVec θ φ) =
      (C.flux Q (δ,cos θ) (s/δ) / (C.r (δ,cos θ) (s/δ))^2)^2 := rfl
  have hp := C.r_pos (δ,cos θ) (s/δ)
  rw [ScreenMetric.rawCross,C.screen_gauss hδ hT hs,area,hd,hj,hv,C.W_sq,he,transverse]
  field_simp
  ring

theorem cross : (C.screen hδ hT).Cross (C.screen hδ hT).intrinsicGauss
    (C.W δ Q) (C.energy δ Q) (C.pressure δ Q ν) ν := by
  intro s θ φ hs
  have h := ((primitive_diff (C.transverse_smooth Q ν) 0 (δ,cos θ) (s/δ)).comp s
    ((hasDerivAt_id' s).div_const δ)).const_mul δ
  rw [mul_one_div,mul_div_cancel₀ _ hδ.ne'] at h
  rw [C.screen_cross_rhs Q ν hδ hT (Ioo_subset_Icc_self hs)]
  exact h.congr_of_eventuallyEq
    (Eventually.of_forall fun t => C.pressure_eq Q ν hδ hT (θ,φ) t)


theorem screen_Z : (C.screen hδ hT).rawZ (C.W δ Q) = 0 := by
  funext x
  simp [ScreenMetric.rawZ,screen,tgrad_const,C.W_zero Q hδ hT,tproj]

theorem screen_aspect (θ φ : ℝ) :
    (C.screen hδ hT).chargedAspect (C.W δ Q) (C.pressure δ Q ν) (C.maxwell δ Q) ν θ φ =
      C.b+T + ν*(C.b+T)^3 + Q^2/(C.b+T) +
        δ * (∫ t in (0:ℝ)..T/δ, C.transverse Q ν (δ,cos θ) t) := by
  have hp := add_pos C.b_pos ((mul_pos zero_lt_two hδ).trans_le hT)
  have ht : (C.b+T)^2 * C.pressure δ Q ν (T,nVec θ φ) =
      δ * (∫ t in (0:ℝ)..T/δ, C.transverse Q ν (δ,cos θ) t) := by
    have he := C.pressure_eq Q ν hδ hT (θ,φ) T
    rw [C.screen_volume,area,(C.terminal hδ hT _).1] at he
    exact he
  have hl (c : ℝ) : lapS (fun _ => c) θ φ = 0 := by
    rw [lapS_div contDiff_const,tgrad_const]
    simp [divS]
  rw [ScreenMetric.chargedAspect,C.screen_potential,ScreenMetric.rawMeasured,C.screen_Z,← ht]
  simp [ScreenMetric.rawKg,ScreenMetric.rawPg,screen,hl,tgrad_const,divS]
  field_simp
  ring

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
