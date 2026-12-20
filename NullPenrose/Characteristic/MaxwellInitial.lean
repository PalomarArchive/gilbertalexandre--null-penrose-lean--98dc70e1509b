module

public import NullPenrose.Characteristic.MaxwellOrientation

/-!
# Initial charge and its independence of terminal gauge

Both initial integrals use the original angular labels. The norm of
the electric and magnetic pair is independent of the terminal
uniformization and of its orientation.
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

open NullPenrose.SphereGreenOperator (skyMeasure)
open NullPenrose.Uniformization.FG.Rest.Geometry (gramDet)
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace EM

def initialDensity (M : Raw) (x : Sph) :=
  Real.sqrt (gramDet x (induced horizontal ⟨horizontal_add,fun r v => horizontal_smul v r⟩
    (M.g (atH (0,pt x)))))

def electricFlux (M : Raw) (W : TwoForm) :=
  ∫ x, initialDensity M x * W.electric (0,pt x) ∂skyMeasure

def magneticFlux (W : TwoForm) :=
  ∫ x, W.density (0,pt x) ∂skyMeasure

def initialCharge (M : Raw) (W : TwoForm) :=
  Real.sqrt (electricFlux M W ^ 2 + magneticFlux W ^ 2)

theorem initialCharge_congr {M N : Raw} {W V : TwoForm}
    (hm : ∀ x ∈ S2, M.g (atH (0,x)) = N.g (atH (0,x)))
    (hw : ∀ x ∈ S2, W.F (atH (0,x)) = V.F (atH (0,x))) :
    initialCharge M W = initialCharge N V := by
  have he : electricFlux M W = electricFlux N V := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [initialDensity,TwoForm.electric]
    rw [hm _ (pt_mem_S2 x),hw _ (pt_mem_S2 x)]
  have hb : magneticFlux W = magneticFlux V := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only [TwoForm.density,TwoForm.axial]
    rw [hw _ (pt_mem_S2 x)]
  rw [initialCharge,initialCharge,he,hb]

end EM

namespace Affine

open EM

namespace Sky

variable {G : Geometry} (S : Sky G) (W : TwoForm)

lemma electric_zero (x : V3) :
    (S.field W).p (0,x) = W.electric (0,S.φ x) := by
  let I := S.input
  change (W.pull I.map).F (atH (0,x)) ell other = W.F (atH (0,I.φ x)) ell other
  rw [W.pull_eq,I.initial,I.derivative_other,I.n_zero,I.derivative_eq,I.L_ell]
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp [(I.α_pos (0,x)).ne']

lemma magnetic_zero (ω : ℝ × ℝ) :
    let z := (0,nVec ω.1 ω.2)
    S.normalized.S.volume z * (S.field W).b z =
      S.signed ω * W.density (0,pt (S.homeo (skyPt ω))) := by
  dsimp only [field]
  rw [TwoForm.magnetic,TwoForm.density_eq,W.pull_eq,S.input.initial,
    S.input.horizontal_zero,S.input.horizontal_zero,W.angular]
  exact S.signed_area ω _

lemma initial_integral {f : Sph → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂skyMeasure) =
      ∫ ω, S.jac (skyPt ω) * f (S.homeo (skyPt ω)) ∂skyProb := by
  have ht : Continuous (fun x => S.jac x • f (S.homeo x)) :=
    S.jac_cont.smul (hf.comp S.homeo.continuous)
  rw [S.integral hf,skyMeasure,
    integral_map continuous_skyPt.measurable.aemeasurable ht.aestronglyMeasurable]
  rfl

lemma mean_zero (f : Base → ℝ) :
    S.normalized.S.fluxMean f =
      ∫ ω : ℝ × ℝ, S.normalized.S.volume (0,nVec ω.1 ω.2) * f (0,nVec ω.1 ω.2) ∂skyProb := by
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only [RN.sky]
  rw [S.normalized.S.rawVolume_eq ω ⟨le_rfl,(S.normalized.S.hT _ (nVec_dot_self _ _)).le⟩]

lemma electric_integrable :
    Integrable (fun x => initialDensity G.M x * W.electric (0,pt x)) skyMeasure :=
  (G.density_cont.mul (W.electric_C2.continuous.comp (continuous_const.prodMk
    continuous_pt))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma magnetic_integrable :
    Integrable (fun x => W.density (0,pt x)) skyMeasure :=
  (W.density_C2.continuous.comp (continuous_const.prodMk
    continuous_pt)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma electric_mean : S.normalized.S.fluxMean (S.field W).p = electricFlux G.M W := by
  have h : Continuous (fun x => initialDensity G.M x * W.electric (0,pt x)) :=
    G.density_cont.mul (W.electric_C2.continuous.comp (continuous_const.prodMk continuous_pt))
  rw [S.mean_zero,electricFlux,S.initial_integral h]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  dsimp only
  rw [S.initial_volume ω,S.electric_zero,mul_assoc]
  rfl

lemma magnetic_mean : S.normalized.S.fluxMean (S.field W).b ^ 2 = magneticFlux W ^ 2 := by
  have h : Continuous (fun x => W.density (0,pt x)) :=
    W.density_C2.continuous.comp (continuous_const.prodMk continuous_pt)
  obtain ⟨σ,hσ,he⟩ := S.orientation
  have hh : S.normalized.S.fluxMean (S.field W).b = σ * magneticFlux W := by
    rw [S.mean_zero,magneticFlux,S.initial_integral h,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun ω => ?_
    dsimp only
    rw [S.magnetic_zero W ω,he,mul_assoc]
  rw [hh,mul_pow,hσ,one_mul]

theorem charge_eq : S.normalized.S.charge (S.field W) = initialCharge G.M W := by
  rw [ScreenMetric.charge,initialCharge,S.electric_mean,S.magnetic_mean]

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
