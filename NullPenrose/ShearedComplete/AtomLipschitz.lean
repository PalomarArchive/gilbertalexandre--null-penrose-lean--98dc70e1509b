module

public import NullPenrose.ShearedComplete.D3Pointwise

/-!
# Local calculus for the first jets of atom-free coframes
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


namespace Atom


variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {f : E → F}

def NearLip {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) (x : X) :=
  ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t

namespace NearLip

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  {y : X} {φ : X → Y}

lemma congr {ψ : X → Y} (h : NearLip φ y) (he : ψ =ᶠ[𝓝 y] φ) : NearLip ψ y := by
  obtain ⟨K,U,hu,hK⟩ := h
  refine ⟨K,U ∩ {x | ψ x = φ x},inter_mem hu he,fun a ha b hb => ?_⟩
  rw [show ψ a = φ a from ha.2,show ψ b = φ b from hb.2]
  exact hK ha.1 hb.1

lemma comp {ψ : Y → Z} (h : NearLip ψ (φ y)) (hg : NearLip φ y) :
    NearLip (ψ ∘ φ) y := by
  obtain ⟨K,U,hu,hK⟩ := h
  obtain ⟨L,V,hv,hL⟩ := hg
  have hc := (hL.continuousOn.continuousAt hv)
  exact ⟨K*L,V ∩ φ ⁻¹' U,inter_mem hv (hc hu),
    hK.comp (hL.mono inter_subset_left) (fun _ h => h.2)⟩

lemma prodMk {ψ : X → Z} (h : NearLip φ y) (hg : NearLip ψ y) :
    NearLip (fun x => (φ x,ψ x)) y := by
  obtain ⟨K,U,hu,hK⟩ := h
  obtain ⟨L,V,hv,hL⟩ := hg
  exact ⟨max K L,U ∩ V,inter_mem hu hv,
    (hK.mono inter_subset_left).prodMk (hL.mono inter_subset_right)⟩

lemma smooth (h : ContDiffAt ℝ 1 f x) : NearLip f x := h.exists_lipschitzOnWith

lemma compact {K : Set X} (hK : IsCompact K) (h : ∀ z ∈ K, NearLip φ z) :
    ∃ C, LipschitzOnWith C φ K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro z hz
  obtain ⟨C,U,hu,hc⟩ := h z hz
  exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hu,hc⟩

end NearLip

/-- Local C¹ regularity with locally Lipschitz differential. -/
structure First (f : E → F) (x : E) : Prop where
  smooth : ContDiffAt ℝ 1 f x
  lip : NearLip (fderiv ℝ f) x

namespace First

lemma of_two (h : ContDiffAt ℝ 2 f x) : First f x :=
  ⟨h.of_le (by norm_num),NearLip.smooth (h.fderiv_right le_rfl)⟩


lemma comp {g : F → G} (h : First g (f x)) (hf : First f x) : First (g ∘ f) x := by
  have hc : ContDiff ℝ 1 (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1 ∘L p.2) :=
    contDiff_fst.clm_comp contDiff_snd
  refine ⟨h.smooth.comp x hf.smooth,?_⟩
  apply ((NearLip.smooth hc.contDiffAt).comp
    ((h.lip.comp (NearLip.smooth hf.smooth)).prodMk hf.lip)).congr
  filter_upwards [hf.smooth.eventually (by norm_num),
    hf.smooth.continuousAt.eventually (h.smooth.eventually (by norm_num))] with y hy hg
  exact fderiv_comp y (hg.differentiableAt one_ne_zero) (hy.differentiableAt one_ne_zero)

lemma prodMk {g : E → G} (h : First f x) (hg : First g x) : First (fun y => (f y,g y)) x := by
  have hc : ContDiff ℝ 1 (fun p : (E →L[ℝ] F) × (E →L[ℝ] G) => p.1.prod p.2) :=
    (show ((E →L[ℝ] F) × (E →L[ℝ] G)) ≃L[ℝ] (E →L[ℝ] F × G) from
      ContinuousLinearMap.prodL ℝ).contDiff
  refine ⟨h.smooth.prodMk hg.smooth,?_⟩
  apply ((NearLip.smooth hc.contDiffAt).comp (h.lip.prodMk hg.lip)).congr
  filter_upwards [h.smooth.eventually (by norm_num),hg.smooth.eventually (by norm_num)]
    with y hy hz
  exact ((hy.differentiableAt one_ne_zero).hasFDerivAt.prodMk
    (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv

lemma mul {a b : E → ℝ} (ha : First a x) (hb : First b x) :
    First (fun y => a y * b y) x :=
  (of_two (f := fun z : ℝ × ℝ => z.1*z.2)
    (contDiffAt_fst.mul contDiffAt_snd)).comp (ha.prodMk hb)


lemma angular {A : E → ℝ → F} {s : ℝ} (h : First A.uncurry (x,s)) :
    NearLip (Tail.angular A).uncurry (x,s) := by
  have hc : ContDiff ℝ 1 (fun L : (E × ℝ) →L[ℝ] F =>
      L ∘L (ContinuousLinearMap.inl ℝ E ℝ)) :=
    contDiff_id.clm_comp contDiff_const
  apply ((NearLip.smooth hc.contDiffAt).comp h.lip).congr
  filter_upwards [h.smooth.eventually (by norm_num)] with z hz
  exact ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).fderiv

end First

end Atom

end RN


end

end NullPenrose.ShearedFit
