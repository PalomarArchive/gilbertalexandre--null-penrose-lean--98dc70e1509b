module

public import NullPenrose.ShearedComplete.D3Cone
public import NullPenrose.ShearedComplete.RNConvergent

/-!
# Positive angular weights and total mass of the complete ray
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


variable (a y : ℝ)

def massKernel (s : ℝ) := kY uncharged a y s + KY uncharged a y s

def transportKernel (s : ℝ) := massKernel a y s * (s+1)

namespace Sub

variable {a y} (h : Sub uncharged a y) {s : ℝ}
include h

lemma kY_nonneg (hs : 0 ≤ s) : 0 ≤ kY uncharged a y s :=
  k_nonneg _ h.ha (h.ge hs)

lemma hY_nonneg (hs : 0 ≤ s) : 0 ≤ hY uncharged a y s := by
  have hg := h.g_pos hs
  have hl := (h.l_bounds_s hs).1
  have ht : 0 ≤ tidal uncharged a (R uncharged a y s) := by
    have hp := h.pos hs
    have ha := h.ha
    rw [tidal,charge,mass2,show uncharged.val = 0 from rfl]
    simp
    positivity
  unfold hY
  positivity

lemma KY_nonneg (hs : 0 ≤ s) : 0 ≤ KY uncharged a y s :=
  add_nonneg (h.kY_nonneg hs) (mul_nonneg h.hy (h.hY_nonneg hs))

lemma massKernel_nonneg (hs : 0 ≤ s) : 0 ≤ massKernel a y s :=
  add_nonneg (h.kY_nonneg hs) (h.KY_nonneg hs)

lemma transportKernel_nonneg (hs : 0 ≤ s) : 0 ≤ transportKernel a y s :=
  mul_nonneg (h.massKernel_nonneg hs) (by linarith)


lemma massKernel_shift (u : ℝ) :
    IntegrableOn (fun t => massKernel a y t * (t+u)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), massKernel a y t * (t+u)) =
      2 + 2*Lker uncharged a y*(u-c uncharged a y) := by
  have he : (fun t => massKernel a y t * (t+u)) =
      fun t => shiftedK uncharged a y u t + shiftedY uncharged a y u t := by
    funext t
    rw [massKernel,add_mul]
    rfl
  rw [he]
  have hk := h.integrableK u
  have hy := h.integrableY u
  refine ⟨hk.fun_add hy,?_⟩
  rw [integral_add hk hy]
  exact tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi 0 hk tendsto_id).add
      (intervalIntegral_tendsto_integral_Ioi 0 hy tendsto_id)) (h.tends_sum u)

lemma massKernel_int : IntegrableOn (massKernel a y) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), massKernel a y t) = 2*Lker uncharged a y := by
  obtain ⟨h₁,e₁⟩ := h.massKernel_shift 1
  obtain ⟨h₀,e₀⟩ := h.massKernel_shift 0
  have he : massKernel a y = fun t => massKernel a y t * (t+1) - massKernel a y t * (t+0) := by
    funext t
    ring
  rw [he]
  refine ⟨h₁.sub h₀,?_⟩
  rw [integral_sub h₁ h₀,e₁,e₀]
  ring

end Sub


abbrev passage := skyProb.prod (MeasureTheory.volume.restrict (Ioi (0:ℝ)))

lemma measurable_passage {F : Angle → ℝ → ℝ}
    (hc : ContinuousOn F.uncurry (univ ×ˢ Ioi 0)) : AEStronglyMeasurable F.uncurry passage := by
  have he : passage = (skyProb.prod MeasureTheory.volume).restrict (univ ×ˢ Ioi 0) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [he]
  exact hc.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)

namespace Test

variable (Z : Test uncharged)

def majorant (ω : Angle) := transportKernel Z.a (Z.y (sky ω))

lemma majorant_cont : ContinuousOn Z.majorant.uncurry (univ ×ˢ Ioi 0) := by
  rintro ⟨ω,t⟩ ⟨_,ht⟩
  have hy : Continuous (fun p : Angle × ℝ => Z.y (sky p.1)) :=
    Z.smooth_y.continuous.comp (continuous_nVec.comp continuous_fst)
  have hp : Continuous (fun p : Angle × ℝ => (Z.a,Z.y (sky p.1),p.2)) :=
    continuous_const.prodMk (hy.prodMk continuous_snd)
  have hk := ((Z.domain ω).smooth_kY ht.le).continuousAt.comp (x := (ω,t)) hp.continuousAt
  have hh := ((Z.domain ω).smooth_hY ht.le).continuousAt.comp (x := (ω,t)) hp.continuousAt
  exact ((hk.add (hk.add (hy.continuousAt.mul hh))).mul
    (continuous_snd.continuousAt.add continuousAt_const)).continuousWithinAt


lemma majorant_int : Integrable Z.majorant.uncurry passage := by
  rw [integrable_prod_iff (measurable_passage Z.majorant_cont)]
  refine ⟨Eventually.of_forall (fun ω => ((Z.domain ω).massKernel_shift 1).1),?_⟩
  have hy : Continuous (fun ω => Z.y (sky ω)) := Z.smooth_y.continuous.comp continuous_nVec
  have hu : Continuous (fun ω => 2 + 2*Lker uncharged Z.a (Z.y (sky ω))*
      (1-c uncharged Z.a (Z.y (sky ω)))) := by
    apply continuous_iff_continuousAt.mpr
    intro ω
    have hp : ContinuousAt (fun η => (Z.a,Z.y (sky η))) ω :=
      continuousAt_const.prodMk hy.continuousAt
    have hl := (Z.domain ω).smooth_L.continuousAt.comp (f := fun η => (Z.a,Z.y (sky η))) hp
    have hc := (Z.domain ω).smooth_c.continuousAt.comp (f := fun η => (Z.a,Z.y (sky η))) hp
    exact continuousAt_const.add ((continuousAt_const.mul hl).mul (continuousAt_const.sub hc))
  refine (integrable_skyProb hu.continuousOn).congr (Eventually.of_forall (fun ω => ?_))
  dsimp only
  rw [← ((Z.domain ω).massKernel_shift 1).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (Real.norm_of_nonneg ((Z.domain ω).transportKernel_nonneg ht.le)).symm


lemma transport_int {F : Angle → ℝ → ℝ}
    (hm : ContinuousOn F.uncurry (univ ×ˢ Ioi 0))
    (hb : ∃ C : ℝ, ∀ ω t, 0 < t → |F ω t| ≤ C*Z.majorant ω t) :
    (∀ ω, IntegrableOn (F ω) (Ioi 0)) ∧ Integrable F.uncurry passage := by
  obtain ⟨C,hC⟩ := hb
  constructor
  · intro ω
    have hu : IntegrableOn (Z.majorant ω) (Ioi 0) :=
      ((Z.domain ω).massKernel_shift 1).1
    refine (hu.const_mul C).mono' ?_ ?_
    · have hc : ContinuousOn (F ω) (Ioi 0) :=
        hm.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ ht => ⟨mem_univ _,ht⟩)
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      exact hC ω t ht
  · refine (Z.majorant_int.const_mul C).mono' (measurable_passage hm) ?_
    have he : passage = (skyProb.prod MeasureTheory.volume).restrict (univ ×ˢ Ioi 0) := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [he]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    rw [Real.norm_eq_abs]
    exact hC p.1 p.2 hp.2

end Test

end RN


end

end NullPenrose.ShearedFit
