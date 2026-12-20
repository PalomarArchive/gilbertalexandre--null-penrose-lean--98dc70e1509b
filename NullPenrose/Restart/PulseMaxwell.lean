module

public import NullPenrose.Restart.PulseGauss
public import NullPenrose.ShearedComplete.MaxwellMetricFlux

/-!
# A single smooth Maxwell field with return to constant electric density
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

variable (C : Amplitude) (δ Q : ℝ)

def scaledRadiation (p : Params) (y : ℝ) := C.radiation p y / δ

theorem scaled_smooth : ContDiff ℝ ∞ (C.scaledRadiation δ).uncurry :=
  C.radiation_smooth.div_const δ

theorem scaled_div (p : Params) (y : ℝ) :
    divergence (C.scaledRadiation δ) p y = divergence C.radiation p y / δ := by
  have hd : dx (C.scaledRadiation δ) p y = dx C.radiation p y / δ :=
    (dx_spec (C.scaled_smooth δ) p y).unique
      ((dx_spec C.radiation_smooth p y).div_const δ)
  rw [divergence,divergence,hd,scaledRadiation]
  ring

def maxwell : Maxwell.Field where
  p := atSheet (C.field Q) δ
  b := fun _ => 0
  t := meridianField (C.scaledRadiation δ) δ
  hp := (sheet_smooth (C.field_smooth Q) δ).continuous
  hb := continuous_const
  ht := (Pulse.meridian_smooth (C.scaled_smooth δ) δ).of_le (by norm_num)
  tangent z hz := Pulse.meridian_tangent _ _ _ hz

def gauge : Base → V3 := meridianField C.vectorPotential δ

theorem gauge_smooth : ContDiff ℝ ∞ (C.gauge δ) :=
  Pulse.meridian_smooth C.vectorPotential_smooth δ

theorem gauge_exact (s : ℝ) :
    tgrad (fun x => atSheet (primitiveX C.vectorPotential) δ (s,x)) =
      fun x => C.gauge δ (s,x) :=
  meridian_exact C.vectorPotential_smooth δ s

theorem gauge_diff (s : ℝ) (x : V3) :
    HasDerivAt (fun t => C.gauge δ (t,x)) ((C.maxwell δ Q).t (s,x)) s := by
  have h := (C.potential_equation (δ,x 2) (s/δ)).comp s ((hasDerivAt_id' s).div_const δ)
  have hd := h.smul_const (tproj x axis)
  simpa only [mul_one_div,comp_def,maxwell,scaledRadiation,atSheet,gauge,meridianField] using hd

theorem t_eq (s : ℝ) (x : V3) :
    (C.maxwell δ Q).t (s,x) =
      (C.wave (δ,x 2) (s/δ) / δ) • C.meridian x := by
  change (C.coefficient (x 2) * C.wave (δ,x 2) (s/δ) / δ) • tproj x axis = _
  rw [meridian,smul_smul]
  congr 1
  ring

theorem t_norm (s : ℝ) {x : V3} (hx : x ∈ S2) :
    (C.maxwell δ Q).t (s,x) ⬝ᵥ (C.maxwell δ Q).t (s,x) =
      C.weight (x 2) * C.r (δ,x 2) (s/δ) * C.power (δ,x 2) (s/δ) / δ^2 := by
  rw [C.t_eq,smul_dotProduct,dotProduct_smul,C.norm_identity hx,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_two,div_pow,C.wave_sq]
  ring


variable {δ T : ℝ} (hδ : 0 < δ) (hT : 2*δ ≤ T)

theorem electric_density (s : ℝ) (η : Angle) :
    (C.screen hδ hT).rawVolume (s,sky η) * (C.maxwell δ Q).p (s,sky η) =
      C.flux Q (δ,(sky η) 2) (s/δ) := by
  rw [C.screen_volume]
  exact mul_div_cancel₀ _ (C.area_pos _ _).ne'

theorem closed_fields : (C.screen hδ hT).ClosedFields (C.maxwell δ Q) := by
  intro η s hs
  let F := C.maxwell δ Q
  have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  rw [C.screen_divergence hδ hT (F.ht.of_le (by norm_num))
    (fun _ _ hx => F.tangent _ hx) hs']
  change HasDerivAt _ (jdiv (meridianField (C.scaledRadiation δ) δ) _ _ _) _ ∧
    HasDerivAt _ (jdiv (fun z => crossProduct (meridianField (C.scaledRadiation δ) δ z) z.2)
      _ _ _) _
  rw [meridian_div (C.scaled_smooth δ),C.scaled_div,
    meridian_closed (C.scaled_smooth δ)]
  constructor
  · have h := (C.maxwell_equation Q (δ,cos η.1) (s/δ)).comp s
      ((hasDerivAt_id' s).div_const δ)
    rw [mul_one_div] at h
    exact h.congr_of_eventuallyEq
      (Eventually.of_forall fun t => C.electric_density Q hδ hT t η)
  · simpa [maxwell] using hasDerivAt_const s (0:ℝ)

theorem screen_charge (hq : 0 ≤ Q) : (C.screen hδ hT).charge (C.maxwell δ Q) = Q := by
  have he : (C.screen hδ hT).fluxMean (C.maxwell δ Q).p = Q := by
    rw [ScreenMetric.fluxMean]
    simp_rw [C.electric_density Q hδ hT,zero_div,C.initial_flux]
    simp
  have hm : (C.screen hδ hT).fluxMean (C.maxwell δ Q).b = 0 := by
    simp [ScreenMetric.fluxMean,maxwell]
  rw [ScreenMetric.charge,he,hm,zero_pow (by norm_num),add_zero,Real.sqrt_sq hq]

theorem screen_potential (θ φ : ℝ) :
    (C.screen hδ hT).potential (C.maxwell δ Q) (nVec θ φ) = Q^2/(C.b+T) := by
  let S := C.screen hδ hT
  let F := C.maxwell δ Q
  let x := nVec θ φ
  have he : S.fieldTrace F.p (S.rawJ F.t) x = Q := by
    rw [ScreenMetric.fieldTrace]
    change S.rawVolume (T,sky (θ,φ)) * F.p (T,sky (θ,φ)) +
      fderiv ℝ (fun _ : V3 => T) x _ = _
    rw [fderiv_const_apply,zero_apply,add_zero]
    exact (C.electric_density Q hδ hT T (θ,φ)).trans
      (C.flux_tail Q _ ((le_div_iff₀ hδ).mpr hT))
  have hm : S.fieldTrace F.b (ScreenMetric.fieldFlux F) x = 0 := by
    simp [ScreenMetric.fieldTrace,S,F,maxwell,screen]
  rw [ScreenMetric.potential,he,hm,zero_pow (by norm_num),add_zero]
  rfl


theorem gauge_support (s : ℝ) (x : V3) (hs : s/δ ∉ Ioo (4/3:ℝ) (5/3)) :
    C.gauge δ (s,x) = 0 ∧ (C.maxwell δ Q).t (s,x) = 0 := by
  have hz : C.potential (δ,x 2) (s/δ) = 0 := by
    by_cases h : s/δ ≤ 4/3
    · exact C.potential_zero _ h
    · exact C.potential_after _ (le_of_not_gt fun h' => hs ⟨lt_of_not_ge h,h'⟩)
  rw [C.t_eq]
  simp [gauge,meridianField,atSheet,vectorPotential,hz,C.wave_zero _ _ hs]

theorem focusing (η : Angle) {s : ℝ} (hs : 0 ≤ s) :
    let v := project (axes η) ((C.maxwell δ Q).t (s,sky η))
    let A := inverse (skyBlock (C.screen hδ hT).q η s)
    (A *ᵥ v) ⬝ᵥ v = (C.screen hδ hT).j η s := by
  have hp := C.r_pos (δ,(sky η) 2) (s/δ)
  have ht := (C.maxwell δ Q).tangent (s,sky η) (nVec_dot_self _ _)
  dsimp only
  rw [C.screen_block,inverse_scalar _ (C.area_pos _ _).ne',Matrix.smul_mulVec,
    Matrix.one_mulVec,smul_dotProduct,smul_eq_mul,← Tilt.project_dot (axes_frame η) ht,
    C.t_norm δ Q s (show sky η ∈ S2 from nVec_dot_self _ _),C.screen_j hδ hT η hs,area]
  field_simp

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
