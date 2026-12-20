module

public import NullPenrose.ShearedComplete.D3Probe
public import NullPenrose.Restart.Matching

/-!
# Uniform inverse-cube decay on a fixed charged comparison sky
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


namespace Compact

def kScale (θ : Voltage) (p : Triple) := 2 * Lker θ p.1 p.2.1 * first θ p

def KScale (θ : Voltage) (p : Triple) :=
  2 * Lker θ p.1 p.2.1 * (first θ p + p.2.1 * second θ p)

variable {θ : Voltage} {p : Triple}

lemma smooth_kScale (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (kScale θ) p :=
  (contDiffAt_const.mul (hp.1.smooth_L.comp p
    (contDiffAt_fst.prodMk contDiffAt_snd.fst))).mul (smooth_first hp)

lemma smooth_KScale (hp : p ∈ domain θ) : ContDiffAt ℝ 2 (KScale θ) p :=
  (contDiffAt_const.mul (hp.1.smooth_L.comp p
    (contDiffAt_fst.prodMk contDiffAt_snd.fst))).mul
      ((smooth_first hp).add (contDiffAt_snd.fst.mul (smooth_second hp)))

lemma kScale_eq {a y s : ℝ} (h : Sub θ a y) (hs : 0 ≤ s) :
    (1+s)^3 * kY θ a y s = kScale θ (a,y,reciprocal θ a y s) ∧
    (1+s)^3 * KY θ a y s = KScale θ (a,y,reciprocal θ a y s) := by
  have hp := add_pos_of_pos_of_nonneg one_pos hs
  have hk := h.reciprocal_iso hs
  have hh := h.reciprocal_aniso hs
  have hl := h.L_pos
  rw [isotropic] at hk
  rw [anisotropic] at hh
  field_simp at hk hh
  simp only [kScale,KScale,KY]
  constructor
  · linarith
  · linear_combination hk + y * hh

end Compact


namespace Test

variable {θ : Voltage} (Z : Test θ)

lemma charged_decay : ∃ C, 0 ≤ C ∧ ∀ ω s, 0 ≤ s →
    (|kY θ Z.a (Z.y (sky ω)) s| + |KY θ Z.a (Z.y (sky ω)) s|) * (s+1) ≤
      C / (1+s)^2 := by
  let params (x : V3) := (Z.a,x,Z.b x)
  have hc : Continuous params := continuous_const.prodMk (continuous_id'.prodMk Z.hb.continuous)
  have hk := isCompact_S2.image hc
  have hp : ∀ q ∈ params '' S2, Sub θ q.1 (impact q.2) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨φ,ψ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    exact Z.domain (φ,ψ)
  obtain ⟨C,hC,hc⟩ := Compact.on_params (G := Compact.kScale θ)
    (fun _ => Compact.smooth_kScale) hk hp
  obtain ⟨D,hD,hd⟩ := Compact.on_params (G := Compact.KScale θ)
    (fun _ => Compact.smooth_KScale) hk hp
  refine ⟨C+D,by linarith,fun ω s hs => ?_⟩
  have hu : params (sky ω) ∈ params '' S2 := ⟨_,nVec_dot_self _ _,rfl⟩
  obtain ⟨he,hf⟩ := Compact.kScale_eq (Z.domain ω) hs
  have ha := (hc s hs _ hu).val
  have hb := (hd s hs _ hu).val
  simp only [params,Compact.params,Compact.scale,impact,Real.norm_eq_abs] at ha hb
  change |Compact.kScale θ (Z.a,Z.y (sky ω),reciprocal θ Z.a (Z.y (sky ω)) s)| ≤ C at ha
  change |Compact.KScale θ (Z.a,Z.y (sky ω),reciprocal θ Z.a (Z.y (sky ω)) s)| ≤ D at hb
  have ht := add_pos_of_pos_of_nonneg one_pos hs
  rw [← he,abs_mul,abs_of_pos (pow_pos ht _)] at ha
  rw [← hf,abs_mul,abs_of_pos (pow_pos ht _)] at hb
  rw [le_div_iff₀ (pow_pos ht _)]
  linarith

end Test


namespace Tail

lemma quadratic (C : ℝ) :
    IntegrableOn (fun t : ℝ => C/(1+t)^2) (Ioi 0) := by
  have hi := ((measurePreserving_add_left (MeasureTheory.volume : Measure ℝ) 1).integrableOn_comp_preimage
    (Homeomorph.addLeft (1:ℝ)).measurableEmbedding).mpr
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos)
  rw [show (fun x => (1:ℝ)+x) ⁻¹' Ioi 1 = Ioi 0 by ext; simp] at hi
  refine (hi.const_mul C).congr (Eventually.mono (ae_restrict_mem measurableSet_Ioi)
    (fun t ht => ?_))
  have ht' : 0 < t := ht
  change C*(1+t)^(-(2:ℝ)) = C/(1+t)^2
  rw [Real.rpow_neg (by positivity),div_eq_mul_inv]
  norm_num

lemma angular_integral {F : Angle → ℝ → ℝ}
    (hm : ContinuousOn F.uncurry (univ ×ˢ Ioi 0))
    (hb : ∃ C : ℝ, ∀ ω t, 0 < t → |F ω t| ≤ C/(1+t)^2) :
    (∀ ω, IntegrableOn (F ω) (Ioi 0)) ∧ Integrable F.uncurry passage := by
  obtain ⟨C,hC⟩ := hb
  constructor
  · intro ω
    have hc : ContinuousOn (F ω) (Ioi 0) :=
      hm.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨mem_univ _,ht⟩)
    exact (quadratic C).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
        (Real.norm_eq_abs _).trans_le (hC ω _ ht))
  refine ((Integrable.comp_snd (quadratic C) skyProb)).mono' (measurable_passage hm) ?_
  have he : passage = (skyProb.prod MeasureTheory.volume).restrict (univ ×ˢ Ioi 0) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  change ∀ᵐ p ∂passage, _
  rw [he]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
  rw [Real.norm_eq_abs]
  exact hC p.1 p.2 hp.2

end Tail

end RN


end

end NullPenrose.ShearedFit
