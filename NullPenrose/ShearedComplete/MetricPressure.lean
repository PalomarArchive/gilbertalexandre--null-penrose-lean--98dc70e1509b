module

public import NullPenrose.ShearedComplete.MetricRadial

/-!
# Construction of the fixed-level expansion from initial data

Trace the angular derivative intrinsically using the ambient projection.
The formula agrees with the sky divergence, including at both poles.
The integrated pressure then solves cross-focusing for any continuous
matter, initial pressure, and differentiable normal connection.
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


def angularDiv (F : Base → V3) (z : Base) : ℝ :=
  Screen.tr z.2 ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ ℝ V3))

lemma angularDiv_eq (F : Base → V3) (s θ φ : ℝ) :
    angularDiv F (s,nVec θ φ) = jdiv F s θ φ := by
  rw [angularDiv,Screen.tr_eq (frameS θ φ)]
  rfl

lemma angularDiv_cont {F : Base → V3} (hF : ContDiff ℝ 1 F) : Continuous (angularDiv F) := by
  have hd : ContDiff ℝ 0 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact (Screen.tr_smooth contDiff_snd (hd.clm_comp contDiff_const)).continuous

namespace ScreenMetric

variable (S : ScreenMetric) (W : Base → V3) (e : Base → ℝ) (p₀ : V3 → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p₀) (ν : ℝ)

def smoothJ (z : Base) : V3 := (1 / S.volume z) • adjugate z.2 (S.q z) (W z)

include hW in
lemma smoothJ_C1 : ContDiff ℝ 1 (S.smoothJ W) :=
  (contDiff_const.div (S.volume_C4.of_le (by norm_num)) (fun z => (S.volume_pos z).ne')).smul
    ((smooth_adjugate contDiff_snd (S.smooth.of_le (by norm_num))).clm_apply hW)

lemma smoothJ_near {z : Base} (hz : z ∈ tube S.T) : S.smoothJ W =ᶠ[𝓝 z] S.rawJ W := by
  filter_upwards [S.det_rep.choose_spec.2.2.2 z hz] with y hy
  simp only [smoothJ,rawJ,volume,determinant,rawVolume,hy]

def source (W : Base → V3) (e : Base → ℝ) (ν : ℝ) (z : Base) : ℝ :=
  -1 + angularDiv S.rootFlux z + angularDiv (S.smoothJ W) z + S.smoothJ W z ⬝ᵥ W z +
    S.volume z * (e z - 3*ν)

include hW he in
lemma source_cont : Continuous (S.source W e ν) :=
  (((continuous_const.add (angularDiv_cont S.rootFlux_C1)).add
    (angularDiv_cont (S.smoothJ_C1 W hW))).add
      ((S.smoothJ_C1 W hW).continuous.dotProduct hW.continuous)).add
    (S.volume_C4.continuous.mul (he.sub continuous_const))

lemma source_eq (s θ φ : ℝ) (hs : s ∈ Icc 0 (S.T (nVec θ φ))) :
    S.source W e ν (s,nVec θ φ) = S.rawCross S.intrinsicGauss W e ν s θ φ := by
  have hz : (s,nVec θ φ) ∈ tube S.T := ⟨nVec_dot_self _ _,hs⟩
  have hH := S.rawFlux_near hz
  have hJ := S.smoothJ_near W hz
  have hV := S.rawVolume_pos (θ,φ) hs
  unfold source
  dsimp only [rawCross,intrinsicGauss]
  rw [angularDiv_eq,angularDiv_eq,hJ.eq_of_nhds,← S.rawVolume_eq (θ,φ) hs]
  simp only [jdiv,hJ.fderiv_eq,hH.fderiv_eq]
  field_simp
  ring

def prescribed (W : Base → V3) (e : Base → ℝ) (p₀ : V3 → ℝ) (ν : ℝ) (z : Base) : ℝ :=
  (S.volume (0,z.2) * p₀ z.2 + ∫ t in (0:ℝ)..z.1, S.source W e ν (t,z.2)) / S.volume z

include hW he hp in
theorem prescribed_cont : Continuous (S.prescribed W e p₀ ν) := by
  have hf : Continuous (fun z : Base × ℝ => S.source W e ν (z.2,z.1.2)) :=
    (S.source_cont W e hW he ν).comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : Base => fun t => S.source W e ν (t,z.2)) hf continuous_fst (a₀ := 0) (μ := MeasureTheory.volume)
  exact (((S.volume_C4.continuous.comp (continuous_const.prodMk continuous_snd)).mul
    (hp.comp continuous_snd)).add hi).div S.volume_C4.continuous (fun z => (S.volume_pos z).ne')

lemma prescribed_initial (x : V3) : S.prescribed W e p₀ ν (0,x) = p₀ x := by
  dsimp only [prescribed]
  rw [intervalIntegral.integral_same,add_zero,mul_div_cancel_left₀ _ (S.volume_pos _).ne']


include hW he in
theorem prescribed_cross : S.Cross S.intrinsicGauss W e (S.prescribed W e p₀ ν) ν := by
  intro s θ φ hs
  let x := nVec θ φ
  have hg : Continuous (fun t => S.source W e ν (t,x)) :=
    (S.source_cont W e hW he ν).comp (continuous_id.prodMk continuous_const)
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  rw [← S.source_eq W e ν s θ φ (Ioo_subset_Icc_self hs)]
  refine (hd.const_add (S.volume (0,x) * p₀ x)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  dsimp only [prescribed]
  rw [S.rawVolume_eq (θ,φ) (Ioo_subset_Icc_self ht),mul_div_cancel₀ _ (S.volume_pos _).ne']

include hW he in
theorem prescribed_unique {p : Base → ℝ} (hp : Continuous p)
    (hc : S.Cross S.intrinsicGauss W e p ν) :
    EqOn (S.prescribed W e (fun y => p (0,y)) ν) p (tube S.T) := by
  rintro ⟨s,x⟩ ⟨hx,hs⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  let x := nVec θ φ
  let F := fun t => S.rawVolume (t,x) * p (t,x)
  have hf : Continuous F := (S.rawDet_C4.continuous.sqrt.mul hp).comp
    (continuous_id.prodMk continuous_const)
  have hg : Continuous (fun t => S.source W e ν (t,x)) :=
    (S.source_cont W e hW he ν).comp (continuous_id.prodMk continuous_const)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt F (S.source W e ν (t,x)) t := by
    have hi : t ∈ Ioo 0 (S.T x) := ⟨ht.1,ht.2.trans_le hs.2⟩
    exact (hc _ _ _ hi).congr_deriv (S.source_eq W e ν _ _ _ (Ioo_subset_Icc_self hi)).symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hf.continuousOn hd
    (hg.intervalIntegrable 0 s)
  dsimp only [prescribed]
  rw [hFTC]
  dsimp only [F]
  rw [S.rawVolume_eq (θ,φ) hs,S.rawVolume_eq (θ,φ) ⟨le_rfl,hs.1.trans hs.2⟩,
    add_sub_cancel,mul_div_cancel_left₀ _ (S.volume_pos _).ne']

end ScreenMetric


end

end NullPenrose.ShearedFit
