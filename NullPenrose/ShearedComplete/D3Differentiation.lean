module

public import NullPenrose.ShearedComplete.D3Control

/-!
# Differentiation on the complete generator without compact support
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


namespace Tail

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : E} {f : E → ℝ → F} {U : Set E} {w : ℝ → ℝ}

def angular (f : E → ℝ → F) (p : E) (s : ℝ) := fderiv ℝ (fun q => f q s) p

lemma angular_smooth {n : WithTop ℕ∞} {t : ℝ}
    (h : ContDiffAt ℝ (n+1) f.uncurry (p,t)) :
    ContDiffAt ℝ n (angular f).uncurry (p,t) := by
  let G (q : E × ℝ) (r : E) := f r q.2
  have hG : ContDiffAt ℝ (n+1) G.uncurry ((p,t),p) :=
    h.comp (g := f.uncurry) ((p,t),p)
      (show ContDiffAt ℝ (n+1) (fun z : (E × ℝ) × E => (z.2,z.1.2)) ((p,t),p) by fun_prop)
  exact hG.fderiv (g := Prod.fst) contDiffAt_fst le_rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma measurable (h : ∀ t, 0 < t → ContinuousAt f.uncurry (p,t)) :
    AEStronglyMeasurable (f p) ((MeasureTheory.volume : Measure ℝ).restrict (Ioi 0)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  exact fun t ht => ((h _ ht).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma integrable (h : ∀ t, 0 < t → ContinuousAt f.uncurry (p,t))
    (hw : IntegrableOn w (Ioi 0))
    (hB : ∀ t, 0 < t → ‖f p t‖ ≤ w t) : IntegrableOn (f p) (Ioi 0) :=
  hw.mono' (measurable h) ((ae_restrict_mem measurableSet_Ioi).mono hB)

omit [NormedSpace ℝ E] in
lemma continuous (hu : U ∈ 𝓝 p) (h : ∀ q ∈ U, ∀ t, 0 < t → ContinuousAt f.uncurry (q,t))
    (hw : IntegrableOn w (Ioi 0)) (hB : ∀ q ∈ U, ∀ t, 0 < t → ‖f q t‖ ≤ w t) :
    ContinuousAt (fun q => ∫ t in Ioi (0:ℝ), f q t) p := by
  refine continuousAt_of_dominated (eventually_of_mem hu fun q hq => measurable (h _ hq))
    (eventually_of_mem hu fun q hq => (ae_restrict_mem measurableSet_Ioi).mono (hB q hq))
    hw ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    (h _ (mem_of_mem_nhds hu) _ ht).comp (f := fun q => (q,t)) (continuousAt_id.prodMk continuousAt_const)


lemma derivative (hu : U ∈ 𝓝 p)
    (h : ∀ q ∈ U, ∀ t, 0 < t → ContDiffAt ℝ 1 f.uncurry (q,t))
    (hw : IntegrableOn w (Ioi 0))
    (hB : ∀ q ∈ U, ∀ t, 0 < t → ‖f q t‖ ≤ w t ∧ ‖angular f q t‖ ≤ w t) :
    HasFDerivAt (fun q => ∫ t in Ioi (0:ℝ), f q t)
      (∫ t in Ioi (0:ℝ), angular f p t) p := by
  have hp := mem_of_mem_nhds hu
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := angular f) hu
    (eventually_of_mem hu fun q hq => measurable fun t ht => (h q hq t ht).continuousAt)
    (integrable (fun t ht => (h p hp t ht).continuousAt) hw fun t ht => (hB _ hp t ht).1)
    (measurable fun t ht => (angular_smooth (n := 0) (by simpa using h _ hp t ht)).continuousAt)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht q hq => (hB q hq t ht).2) hw ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht q hq => ?_
  exact (((h q hq t ht).comp q
    (show ContDiffAt ℝ 1 (fun r => (r,t)) q by fun_prop)).differentiableAt one_ne_zero).hasFDerivAt


lemma smooth (hu : U ∈ 𝓝 p)
    (h : ∀ q ∈ U, ∀ t, 0 < t → ContDiffAt ℝ 2 f.uncurry (q,t))
    (hw : IntegrableOn w (Ioi 0))
    (hB : ∀ q ∈ U, ∀ t, 0 < t → JetBound (fun r => f r t) q (w t)) :
    ContDiffAt ℝ 2 (fun q => ∫ t in Ioi (0:ℝ), f q t) p := by
  have hi := interior_mem_nhds.mpr hu
  have h' (q) (hq : q ∈ U) (t) (ht : 0 < t) : ContDiffAt ℝ 1 (angular f).uncurry (q,t) :=
    angular_smooth (h q hq t ht)
  have h'' (q) (hq : q ∈ U) (t) (ht : 0 < t) :
      ContinuousAt (angular (angular f)).uncurry (q,t) :=
    (angular_smooth (n := 0) (by simpa using h' q hq t ht)).continuousAt
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨fun q => ∫ t in Ioi (0:ℝ), angular f q t,⟨_,hi,fun q hq =>
    derivative (mem_interior_iff_mem_nhds.mp hq)
      (fun r hr t ht => (h r hr t ht).of_le (by norm_num)) hw fun r hr t ht =>
        ⟨(hB r hr t ht).val,(hB r hr t ht).fst⟩⟩,?_⟩
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
  refine ⟨fun q => ∫ t in Ioi (0:ℝ), angular (angular f) q t,⟨_,hi,fun q hq =>
    derivative (mem_interior_iff_mem_nhds.mp hq) h' hw fun r hr t ht =>
        ⟨(hB r hr t ht).fst,(hB r hr t ht).snd⟩⟩,?_⟩
  exact contDiffAt_zero.mpr ⟨_,hi,fun q hq =>
    (continuous (mem_interior_iff_mem_nhds.mp hq) h'' hw fun r hr t ht =>
      (hB r hr t ht).snd).continuousWithinAt⟩


lemma decay_integrable : IntegrableOn (fun t : ℝ => 1/(1+t)^3) (Ioi 0) := by
  have hi := ((measurePreserving_add_left (MeasureTheory.volume : Measure ℝ) 1).integrableOn_comp_preimage
    (Homeomorph.addLeft (1:ℝ)).measurableEmbedding).mpr
      (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) one_pos)
  rw [show (fun x => (1:ℝ)+x) ⁻¹' Ioi 1 = Ioi 0 by ext; simp] at hi
  refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : 0 < t := ht
  change (1+t)^(-(3:ℝ)) = _
  rw [Real.rpow_neg (by positivity),one_div]
  norm_num

end Tail


lemma JetBound.scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → ℝ} {M w : ℝ} (h : JetBound f x M) (hf : ContDiffAt ℝ 2 f x)
    (hw : 0 ≤ w) : JetBound (fun q => w*f q) x (w*M) := by
  have hd := hf.differentiableAt (by norm_num)
  have hd' := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have he : fderiv ℝ (fun q => w * f q) =ᶠ[𝓝 x] w • fderiv ℝ f := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact fderiv_const_mul (hy.differentiableAt (by norm_num)) _
  apply JetBound.of_apply (mul_nonneg hw ((norm_nonneg _).trans h.val))
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left h.val hw
  · rw [fderiv_const_mul hd,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left h.fst hw
  intro u v hu hv
  rw [he.fderiv_eq,fderiv_const_smul hd']
  change ‖w * fderiv ℝ (fderiv ℝ f) x u v‖ ≤ w*M
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (h.apply₂ hu hv) hw

end RN


end

end NullPenrose.ShearedFit
