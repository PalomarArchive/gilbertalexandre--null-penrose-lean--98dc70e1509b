module

public import NullPenrose.Restart.Discard

/-!
# Observed charged energy and the cosmological surplus

The Coulomb tail supplies the extra measured term. The volume loss is the
average of two nonnegative terms, the strict power-mean defect and the optical
defect. Consequently its vanishing fixes both initial and asymptotic radii.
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

variable (S : Physical)

def pressure := ∫ ω, (S.X ω).r 0 ^ 2 * S.p (sky ω) ∂skyProb

def observed (H : V3 → ℝ) (ν : ℝ) :=
  S.fitted.fixedEnergy ν + (∫ ω, H (sky ω) / ((S.X ω).T + (S.X ω).u) ∂skyProb) / 2

def surplus := S.fitted.volumeTerm - rms S ^ 3

def defect (ω : Angle) :=
  ((S.X ω).u - rms S) ^ 2 * (2 * (S.X ω).u + rms S) +
    6 * (FittedMomentumCone.datum S.fitted_smooth 0).Cc ω.1 ω.2

lemma pressure_integrable :
    Integrable (fun ω => (S.X ω).r 0 ^ 2 * S.p (sky ω)) skyProb :=
  integrable_skyProb (((radius_sq_cont S le_rfl).mul
    (S.hpc.comp continuous_nVec)).continuousOn)

theorem pressure_nonneg : 0 ≤ pressure S :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (S.hp _ (nVec_dot_self _ _))

theorem continuous_defect : Continuous (defect S) :=
  ((((Current.u_cont S).sub continuous_const).pow 2).mul
    ((continuous_const.mul (Current.u_cont S)).add continuous_const)).add
    (continuous_const.mul (FittedMomentumCone.datum S.fitted_smooth 0).C2_Cc)

lemma cc_nonneg (ω : Angle) :
    0 ≤ (FittedMomentumCone.datum S.fitted_smooth 0).Cc ω.1 ω.2 :=
  intervalIntegral.integral_nonneg ((FittedMomentumCone.datum S.fitted_smooth 0).hTpos _ _).le
    fun _ hs => sub_nonneg.mpr ((FittedMomentumCone.observed S.fitted_smooth 0).radius_le _ _ _ hs)

lemma defect_nonneg (ω : Angle) : 0 ≤ defect S ω :=
  add_nonneg (mul_nonneg (sq_nonneg _) (by have := intercept_pos S ω; have := rms_pos S; positivity))
    (mul_nonneg (by norm_num) (cc_nonneg S ω))

theorem integral_defect : (∫ ω, defect S ω ∂skyProb) = 2 * surplus S := by
  let B := FittedMomentumCone.datum S.fitted_smooth 0
  have hu (ω : Angle) : B.u ω.1 ω.2 = (S.X ω).u :=
    (FittedMomentumCone.observed S.fitted_smooth 0).u_eq ω
  let f (ω : Angle) := B.u ω.1 ω.2 ^ 3 + 3 * B.Cc ω.1 ω.2
  have hf : Integrable f skyProb := integrable_skyProb B.C2_COS.continuousOn
  have he : defect S = fun ω => 2 * f ω - (3*rms S) * (S.X ω).u ^ 2 + rms S ^ 3 := by
    funext ω
    dsimp only [f,defect]
    rw [hu]
    change _ + 6 * B.Cc ω.1 ω.2 = _
    ring
  have hi : Integrable (fun ω => 2 * f ω - 3 * rms S * (S.X ω).u ^ 2) skyProb :=
    (hf.const_mul _).sub ((intercept_power S 2).const_mul _)
  rw [he,integral_add hi
    (integrable_const _), integral_sub (hf.const_mul _) ((intercept_power S 2).const_mul _),
    integral_const_mul,integral_const_mul,← rms_square,integral_const,
    probReal_univ,one_smul,surplus]
  change 2 * S.fitted.volumeTerm - _ + _ = _
  ring

theorem surplus_nonneg : 0 ≤ surplus S := by
  have h : 0 ≤ ∫ ω, defect S ω ∂skyProb := integral_nonneg (defect_nonneg S)
  rw [integral_defect] at h
  linarith


lemma defect_zero {ω : Angle} (h : defect S ω = 0) :
    (S.X ω).u = rms S ∧ (S.X ω).r 0 = rms S := by
  let B := FittedMomentumCone.datum S.fitted_smooth 0
  have ho := FittedMomentumCone.observed S.fitted_smooth 0
  have hp : 0 < 2 * (S.X ω).u + rms S := by
    have := intercept_pos S ω
    have := rms_pos S
    positivity
  have hn := mul_nonneg (sq_nonneg ((S.X ω).u - rms S)) hp.le
  have hc : 0 ≤ B.Cc ω.1 ω.2 := cc_nonneg S ω
  change _ + 6 * B.Cc ω.1 ω.2 = 0 at h
  have hz : ((S.X ω).u - rms S) ^ 2 * (2 * (S.X ω).u + rms S) = 0 := by linarith
  have hu : (S.X ω).u = rms S :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right hp.ne'))
  refine ⟨hu, ?_⟩
  by_contra hm
  have hl : (S.X ω).r 0 < (S.X ω).u := lt_of_le_of_ne (radius_le_intercept _)
    (fun he => hm (he.trans hu))
  have hd : 0 < B.Cc ω.1 ω.2 := by
    apply intervalIntegral.integral_pos (B.hTpos _ _)
    · exact (((continuous_id'.add continuous_const).pow 2).sub
        ((B.hrc.slice _ _).pow 2)).continuousOn
    · exact fun _ hs => sub_nonneg.mpr (ho.radius_le _ _ _ (Ioc_subset_Icc_self hs))
    · refine ⟨0,⟨le_rfl,(B.hTpos _ _).le⟩,sub_pos.mpr ?_⟩
      have hi : B.r 0 ω.1 ω.2 = (S.X ω).r 0 :=
        (ho.initial_eq ω).trans (S.comparison_radius S.solution.trial ω 0)
      have hu' : B.u ω.1 ω.2 = (S.X ω).u := ho.u_eq ω
      rw [hi,hu',zero_add]
      exact pow_lt_pow_left₀ hl ((S.X ω).r_pos le_rfl).le (by norm_num)
  linarith

structure RoundRadii : Prop where
  delay : ∀ ω, (S.X ω).u = S.aC
  initial : ∀ ω, (S.X ω).r 0 = S.aC

theorem round_of_surplus (h : surplus S = 0) : RoundRadii S := by
  have he : ∀ᵐ ω ∂skyProb, defect S ω = 0 :=
    (integral_eq_zero_iff_of_nonneg (defect_nonneg S)
      (integrable_skyProb (continuous_defect S).continuousOn)).mp (by rw [integral_defect,h,mul_zero])
  have hr : S.aC = rms S := by
    apply (sq_eq_sq₀ S.aC_pos.le (rms_pos S).le).mp
    rw [area_sq,rms_square]
    apply integral_congr_ae
    filter_upwards [he] with ω hω
    rw [(defect_zero S hω).1,(defect_zero S hω).2]
  have hd : ∀ ω ∈ skyDomain, defect S ω = 0 :=
    eqOn_skyDomain_of_ae (continuous_defect S).continuousOn he
  have ha (ω : Angle) : (S.X ω).u = S.aC ∧ (S.X ω).r 0 = S.aC := by
    obtain ⟨η,hη,heq⟩ := exists_skyDomain_nVec (nVec_dot_self ω.1 ω.2)
    obtain ⟨hu,h₀⟩ := defect_zero S (hd η hη)
    constructor
    · rw [S.radius,← heq,← S.radius η,hu,hr]
    · apply (sq_eq_sq₀ ((S.X ω).r_pos le_rfl).le S.aC_pos.le).mp
      rw [← S.q_eq ω ⟨le_rfl,(S.X ω).hT.le⟩,← heq,S.q_eq η ⟨le_rfl,(S.X η).hT.le⟩,h₀,hr]
  exact ⟨fun ω => (ha ω).1,fun ω => (ha ω).2⟩


namespace RoundRadii

variable {S} (h : RoundRadii S)
include h

theorem horizon (ω : Angle) : (S.X ω).r 0 = (S.X ω).u :=
  (h.initial ω).trans (h.delay ω).symm

theorem radius (ω : Angle) {s : ℝ} (hs : 0 ≤ s) : (S.X ω).r s = s + S.aC := by
  rw [Optical.radius (h.horizon ω) hs,h.delay]

theorem coframe (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    E (S.X ω) s = !![s + S.aC, 0; 0, s + S.aC] := by
  rw [E, Optical.conformal (h.horizon ω) hs, Optical.anticonformal (h.horizon ω) hs,h.delay]
  simp [ofPM]

theorem j_zero (ω : Angle) {s : ℝ} (hs : 0 ≤ s) : (S.X ω).j s = 0 :=
  Optical.density (h.horizon ω) hs

theorem rms_eq : rms S = S.aC := by
  apply (sq_eq_sq₀ (rms_pos S).le S.aC_pos.le).mp
  rw [rms_square]
  simp [h.delay]

theorem volume : S.fitted.volumeTerm = S.aC ^ 3 := by
  let B := FittedMomentumCone.datum S.fitted_smooth 0
  have ho := FittedMomentumCone.observed S.fitted_smooth 0
  have hu (t p : ℝ) : B.u t p = S.aC := (ho.u_eq (t,p)).trans (h.delay (t,p))
  have hc (t p : ℝ) : B.Cc t p = 0 := by
    have hi (s : ℝ) (hs : s ∈ Ioo 0 (B.T t p)) :
        (s + B.u t p) ^ 2 - B.r s t p ^ 2 = 0 := by
      have hr : B.r s t p = (S.X (t,p)).r s :=
        (ho.radius t p s (Ioo_subset_Icc_self hs)).trans
          (S.comparison_radius S.solution.trial (t,p) s)
      rw [hr,hu,h.radius _ hs.1.le,sub_self]
    simpa [BalanceDatum.Cc] using intervalIntegral.integral_congr_Ioo_of_le
      (f := fun s => (s + B.u t p) ^ 2 - B.r s t p ^ 2) (g := fun _ => 0)
      (μ := MeasureTheory.volume) (B.hTpos t p).le hi
  change (∫ ω, B.u ω.1 ω.2 ^ 3 + 3 * B.Cc ω.1 ω.2 ∂skyProb) = _
  simp [hu,hc]

end RoundRadii

def surcharge (H : V3 → ℝ) := ∫ ω, H (sky ω) / ((S.X ω).T + (S.X ω).u) ∂skyProb

lemma measured_balance (H : V3 → ℝ) (ν : ℝ) :
    2 * observed S H ν = (S.Estar2 + surcharge S H) + ν * (rms S ^ 3 + surplus S) := by
  rw [observed,FittedMomentumCone.fixed_balance S.fitted_smooth,S.fitted_energy,
    surcharge,surplus]
  ring

lemma surcharge_integrable {H : V3 → ℝ} (hH : Continuous H) :
    Integrable (fun ω => H (sky ω) / ((S.X ω).T + (S.X ω).u)) skyProb :=
  integrable_skyProb (((hH.comp continuous_nVec).div
    ((Current.T_cont S).add (Current.u_cont S)) (fun ω => (S.X ω).hTu.ne')).continuousOn)

theorem observed_eq {H : V3 → ℝ} (hH : Continuous H) (ν : ℝ) :
    observed S H ν =
      (∫ ω, S.fitted.measured ν ω.1 ω.2 + H (sky ω) / ((S.X ω).T + (S.X ω).u) ∂skyProb) / 2 := by
  have hm : Integrable (fun ω : Angle => S.fitted.measured ν ω.1 ω.2) skyProb :=
    integrable_skyProb (FittedMomentumCone.measured_cont S.fitted_smooth ν).continuousOn
  rw [integral_add hm (surcharge_integrable S hH),observed,FittedMomentumCone.fixedEnergy,
    add_div]


namespace Current.Coulomb

variable {S} {H : V3 → ℝ} {A : Current} (h : A.Coulomb S H)
include h

/-- The measured flat-space energy after removing initial pressure contains
the actual two-sided cost, including the Coulomb exterior. -/
theorem flat :
    S.Estar2 + surcharge S H - pressure S =
      (∫ ω, (S.X ω).u ∂skyProb) + ∫ ω, (∫ s in Ioi (0:ℝ), A.price S 0 ω s) ∂skyProb := by
  have h₀ := intercept_integrable S
  have h₁ := pressure_integrable S
  have h₂ := h.angular 0 le_rfl
  have h₃ := surcharge_integrable S h.continuous
  have h₄ : Integrable (fun ω => (S.X ω).u + (S.X ω).r 0 ^ 2 * S.p (sky ω)) skyProb :=
    h₀.add h₁
  have h₅ : Integrable S.flatPrice skyProb := by
    refine (h₂.sub h₃).congr ?_
    exact Eventually.of_forall fun ω => by
      rw [Pi.sub_apply,h.price_eq,add_sub_cancel_right]
  rw [Physical.Estar2,pressure,surcharge]
  simp_rw [h.price_eq]
  change (∫ ω, ((S.X ω).u + (S.X ω).r 0 ^ 2 * S.p (sky ω)) + S.flatPrice ω ∂skyProb) + _ - _ = _
  rw [integral_add h₄ h₅,integral_add h₀ h₁,integral_add h₅ h₃]
  ring

theorem flat_average :
    S.Estar2 + surcharge S H - pressure S =
      (∫ ω, (S.X ω).u ∂skyProb) + ∫ s in Ioi (0:ℝ), A.average S s := by
  rw [h.flat,h.price_swap 0 le_rfl]
  rfl

theorem measured_average (ν : ℝ) :
    2 * observed S H ν =
      (∫ ω, (S.X ω).u ∂skyProb) + (∫ s in Ioi (0:ℝ), A.average S s) +
        pressure S + ν * S.fitted.volumeTerm := by
  rw [measured_balance,← h.flat_average,surplus]
  ring

end Current.Coulomb

end RN


end

end NullPenrose.ShearedFit
