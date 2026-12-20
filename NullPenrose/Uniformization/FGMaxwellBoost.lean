module

public import NullPenrose.Uniformization.FGMaxwellObservations

/-!
# Rest-frame equality for any boundary labelling sky

The equality test for a fixed sky asks whether its Lorentz transform
of the boundary four-charge is the rest vector of the sharp mass.
The invariant inequality holds for every label choice. The rest condition
and saturation together are equivalent to the intrinsic radial fields and
the extremal radius condition.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace BoundaryMaxwell

open EM NullPenrose.ChargedPenrose AffineChart

/-- In an arbitrary labelling sky the boosted energy attains the bound
precisely when the invariant mass attains it and the dipole is the inverse
boost of a rest vector of that mass. This allows either sign of rapidity. -/
theorem boost_equality_iff {v d : Fit.E3} {t e m : ℝ} (hv : ‖v‖ = 1)
    (hm : 0 < m) (he : Real.sqrt (‖d‖ ^ 2 + m ^ 2) ≤ e) :
    Real.cosh t * e + Real.sinh t * inner ℝ v d = m ↔
      e = Real.sqrt (‖d‖ ^ 2 + m ^ 2) ∧ d = (-(Real.sinh t * m)) • v := by
  let s := Real.sinh t
  let c := Real.cosh t
  let x := inner ℝ v d
  have hh : c^2 - s^2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hc : 0 < c := Real.cosh_pos _
  have hs : ‖d‖^2 + m^2 ≤ e^2 := (Real.sqrt_le_iff.mp he).2
  change c*e + s*x = m ↔ e = _ ∧ d = (-(s*m)) • v
  constructor
  · intro h
    have hx : x^2 ≤ ‖d‖^2 := by
      have hi := abs_real_inner_le_norm v d
      rw [hv,one_mul] at hi
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hp : (e-c*m)^2 ≤ 0 := by
      have hu := mul_le_mul_of_nonneg_left (show x^2 + m^2 ≤ e^2 by linarith)
        (sq_nonneg s)
      linear_combination hu + (m-c*e+s*x)*(-h) + (m^2-e^2)*hh
    have hb : e = c*m := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hp (sq_nonneg _)))
    have hd : d = (-(s*m)) • v := by
      have ht : ‖d + (s*m) • v‖^2 ≤ 0 := by
        rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm v,
          norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
        change ‖d‖^2 + 2 * (s*m*x) + (s*m)^2 ≤ 0
        linear_combination hs + 2*m*h + (e-c*m)*hb - m^2*hh
      have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hz
    refine ⟨?_,hd⟩
    rw [hd,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs,neg_sq,hb,eq_comm]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos hc hm)).mpr
    linear_combination m^2*hh
  · rintro ⟨heq,rfl⟩
    have h₁ : e = c*m := by
      rw [heq,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs,neg_sq]
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos hc hm)).mpr
      linear_combination m^2*hh
    dsimp only [x]
    rw [h₁,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
    linear_combination m*hh


/-- The dipole equation in the equality clause says exactly that the Lorentz
transform with the same boost as the boundary labels takes the four-charge
to the rest vector of mass m. -/
theorem boost_rest_iff {v d : Fit.E3} {t e m : ℝ} (hv : ‖v‖ = 1)
    (hm : 0 < m) (he : Real.sqrt (‖d‖ ^ 2 + m ^ 2) ≤ e) :
    (e = Real.sqrt (‖d‖ ^ 2 + m ^ 2) ∧ d = (-(Real.sinh t * m)) • v) ↔
    Real.cosh t * e + Real.sinh t * inner ℝ v d = m ∧
    d + ((Real.cosh t - 1) * inner ℝ v d + Real.sinh t * e) • v = 0 := by
  have hi := boost_equality_iff (t := t) hv hm he
  refine ⟨fun h => ⟨hi.mpr h,?_⟩,fun h => hi.mp h.1⟩
  have hE : e = Real.cosh t * m := by
    rw [h.1,h.2,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs,neg_sq]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos (Real.cosh_pos _) hm)).mpr
    linear_combination m^2 * Real.cosh_sq_sub_sinh_sq t
  rw [h.2,hE,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,← add_smul]
  ring_nf
  exact zero_smul ℝ v


open Polar Rest.Exhaustion

theorem energy_iff {A : Data} {B : A.Atlas} {a Q : ℝ} {D : Exhaustion B a}
    {O : Observer} {J : A.GeneratorFlow 1} {P : Rest.Sheet}
    (H : D.OnSheet O J P) (h : B.AlignedJets) (ha : 0 < a) (he : P.horizon = a)
    (L : Series (D.boosted O) a A.nu Q)
    (hl : Tendsto L.costAt atTop (𝓝 (observedEnergy A O))) :
    observedEnergy A O = mCharged A.nu Q a ↔
      ChargedPenrose.ae A.nu Q ≤ a ∧ RNGeometry P a Q := by
  constructor
  · intro heq
    rw [heq] at hl
    have hr := optical_saturation H h he ha L hl
    let G := (H.common h hr).gauge h
    exact ⟨(Series.extremal G hr ha L A.nu_pos.le hl).1,
      (intrinsic_iff H h hr).mp (spherical G hr ha (D.cap_limit O) L A.nu_pos.le hl)⟩
  · rintro ⟨hb,hP⟩
    have hr := affine_of_RN H h ha hP
    exact tendsto_nhds_unique hl (((intrinsic_iff H h hr).mpr hP).cost_limit L ha hb)

variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer}
    {W U : TwoForm} {P : ℝ → Cyl → Event} {q : Base → Endo} {c : V3 → ℝ}

/-- In the labelling sky the radial data characterize simultaneous
saturation and stationarity of the charge. No assumption is imposed on
the sign, size, or axis of the boundary boost. -/
theorem observed_iff {F k : Base → V3} {T : ℝ → V3 → ℝ}
    (m : Matter S W U A.nu) (D : Compactification A W P) (E : Compactification A U P)
    (hq : Metric S q) (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (hj : Joined A S F k T P) :
    let Q := measuredCharge q W
    let d := LastCut.chargeD A.L (LastCut.aspect A)
    let e := LastCut.chargeE A.L (LastCut.aspect A)
    let a := areaRadius q
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ 0 < a ∧
    Integrable (LastCut.aspect A) skyProb ∧
    Integrable (fun w => LastCut.aspect A w • LastCut.dir w) skyProb ∧
    ‖d‖ < e ∧ Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ≤ e ∧
    (∃ c : V3 → ℝ, ContDiff ℝ 5 c ∧ Speed q c ∧
      (e = Real.sqrt (‖d‖^2 + mCharged A.nu Q a^2) ∧
      d = (-(Real.sinh O.t * mCharged A.nu Q a)) • (WithLp.toLp 2 O.v : Fit.E3) ↔
        ChargedPenrose.ae A.nu Q ≤ a ∧ HorizontalRN S.M A.nu a Q c)) ∧
    ChargedLimit A S.M W U P := by
  have hn := hj.isNull
  obtain ⟨G⟩ := Data.generatorFlow hn 5
  obtain ⟨B,hal,hB⟩ := SmoothSky.charts hn
  obtain ⟨f,hf,hp⟩ := hj.samples hF hw G hB
  obtain ⟨ha,hi,hv,_,ht,_⟩ := GaussianEnd.comparison hn m.full hf
  obtain ⟨c,hc,he⟩ := hq.exists_speed
  have hb := bound m hn D E hf hp
  dsimp only
  rw [measuredCharge_eq hq,LastCut.energy,LastCut.dipole,hq.area.2]
  refine ⟨hq.area.1,ha,hi,hv,ht,hb,⟨c,hc,he,?_⟩,charged_limit hn m.full D E hf hp⟩
  have hv' : ‖(WithLp.toLp 2 O.v : Fit.E3)‖ = 1 := by
    have hs := (NullPenrose.Theorem12Fit.norm_sq_toLp O.v).trans O.unit
    nlinarith [norm_nonneg (WithLp.toLp 2 O.v : Fit.E3)]
  refine (boost_equality_iff (t := O.t) hv' (mCharged_pos ha A.nu_pos.le) hb).symm.trans ?_
  obtain ⟨R,L,⟨H⟩,hL⟩ := exhaustion m hn D E hf hp
  have hh := radial_iff (ν := A.nu) (Q := initialCharge S.M W) hq (hc.of_le (by norm_num)) he
  rw [hq.area.2] at hh
  exact (energy_iff H hal ha rfl L hL).trans (and_congr_right' (hh.trans horizontal_iff))

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
