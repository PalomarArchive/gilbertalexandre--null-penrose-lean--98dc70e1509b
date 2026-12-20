module

public import NullPenrose.ShearedComplete.AxisMoment

/-!
# Every fitted impact is nonzero near the equator

If the field vanished near a meridional point then so would its two
angular derivatives. The trace moment would be constant there, in
contradiction with the strict latitude dependence of the kernel integral.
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


namespace AxisSheet

variable (Q : Trial)

lemma div_zero_on_patch {ω : ℝ × ℝ} (hs : sin ω.1 ≠ 0)
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 ω, Q.b (nVec p.1 p.2) = 0) : divS Q.b ω.1 ω.2 = 0 := by
  have h1 : ContDiff ℝ 1 Q.b := Q.hb.of_le (by norm_num)
  have hd := (h1.differentiable one_ne_zero (nVec ω.1 ω.2)).hasFDerivAt
  have hθ := hd.comp_hasDerivAt ω.1 (hasDerivAt_nVec_θ ω.1 ω.2)
  have hφ := hd.comp_hasDerivAt ω.2 (hasDerivAt_nVec_φ ω.1 ω.2)
  have ht : Tendsto (fun t => (t,ω.2)) (𝓝 ω.1) (𝓝 ω) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hp : Tendsto (fun t => (ω.1,t)) (𝓝 ω.2) (𝓝 ω) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he := hθ.unique ((hasDerivAt_const ω.1 (0 : V3)).congr_of_eventuallyEq (ht.eventually h))
  have hf := hφ.unique ((hasDerivAt_const ω.2 (0 : V3)).congr_of_eventuallyEq (hp.eventually h))
  rw [map_smul,smul_eq_zero,or_iff_right hs] at hf
  rw [divS,he,hf,zero_dotProduct,zero_dotProduct,add_zero]

lemma off_equator {P : ℝ × ℝ → Prop} (h : ∀ᶠ ω in 𝓝 center, P ω) :
    ∃ ω, P ω ∧ sin ω.1 ≠ 0 ∧ 0 < cos ω.1 ^ 2 := by
  have ho : Tendsto (fun t : ℝ => (t, π)) (𝓝[<] (π/2)) (𝓝 center) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[<] (π/2), 0 < t := (eventually_gt_nhds
    (show (0:ℝ) < π/2 by positivity)).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ t : ℝ in 𝓝[<] (π/2), t < π/2 := self_mem_nhdsWithin
  obtain ⟨θ,hθ,hl,hr⟩ := ((ho.eventually h).and (ht.and hu)).exists
  exact ⟨(θ,π),hθ,(Real.sin_pos_of_pos_of_lt_pi hl (by linarith)).ne',
    sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith,hr⟩)⟩

lemma impact_frequent (ζ : ℂ) (hζ : ∀ ω, (sky.tested Q ω).ζr = ζ) :
    ∃ᶠ ω : ℝ × ℝ in 𝓝 center, Q.b (nVec ω.1 ω.2) ≠ 0 := by
  by_contra! h
  have hz := h.self_of_nhds
  have hc := real_moment Q center hz
    (div_zero_on_patch Q (by simp [center]) h)
  obtain ⟨ω,hω,hs,hk⟩ := off_equator h.eventually_nhds
  have ht := real_moment Q ω hω.self_of_nhds (div_zero_on_patch Q hs hω)
  rw [hζ,show cos center.1 ^ 2 = 0 by simp [center]] at hc
  rw [hζ] at ht
  linarith only [hc,ht,moment_smaller Q.ha hk (meridian ω).2]


lemma component_cont {A : Base → V3} (hA : Continuous A) (s : ℝ) (i : Fin 2) :
    Continuous (fun ω : ℝ × ℝ => project (axes ω) (A (s,nVec ω.1 ω.2)) i) := by
  have hc := hA.comp (continuous_const (y := s) |>.prodMk continuous_nVec)
  fin_cases i
  · exact hc.dotProduct continuous_eθ
  · exact hc.dotProduct continuous_eφ

lemma current_cont (s : ℝ) (hs : s ∈ Icc 0 1) (i : Fin 2) :
    Continuous (fun ω => metric.Jm W ω s i) := by
  let I := metric.incoming (metric.strict_convergence focusing) W
    (fun _ => 0) (fun _ => 0) W_smooth continuous_const continuous_const
  refine (component_cont I.mixed_cont s i).congr fun ω => ?_
  exact congrFun (metric.mixed_trace (metric.strict_convergence focusing) W _ _
    W_smooth continuous_const continuous_const ω hs) i

def Active (Q : Trial) (ω : ℝ × ℝ) (s : ℝ) : Prop :=
  Q.b (nVec ω.1 ω.2) ≠ 0 ∧ metric.B ω s 0 0 < metric.B ω s 1 1 ∧
    ∀ i : Fin 2, 0 < project (axes ω) (W (s,nVec ω.1 ω.2)) i ∧ 0 < metric.Jm W ω s i


lemma interior_center : skyDomain ∈ 𝓝 center := by
  have h₁ : (π/2:ℝ) ∈ Ioo 0 π := ⟨by positivity, by linarith [pi_pos]⟩
  have h₂ : π ∈ Ioo 0 (2*π) := ⟨pi_pos, by linarith [pi_pos]⟩
  exact mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    (show center ∈ Ioo 0 π ×ˢ Ioo 0 (2*π) from ⟨h₁,h₂⟩))
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem active_frequent (ζ : ℂ) (hζ : ∀ ω, (sky.tested Q ω).ζr = ζ)
    {s : ℝ} (hs : s ∈ Ico 0 1) :
    ∃ᶠ ω in 𝓝 center, ω ∈ skyDomain ∧ Active Q ω s := by
  have hc : ∀ᶠ ω in 𝓝 center, sin ω.1 ≠ 0 :=
    (continuous_sin.comp continuous_fst).continuousAt.eventually_ne
      (by simp [center])
  have hi : ∀ᶠ ω in 𝓝 center, ω ∈ skyDomain := interior_center
  have hj : ∀ᶠ ω in 𝓝 center, ∀ i : Fin 2,
      0 < project (axes ω) (W (s,nVec ω.1 ω.2)) i ∧ 0 < metric.Jm W ω s i := by
    apply eventually_all.mpr
    intro i
    have hw : 0 < project (axes center) (W (s,nVec center.1 center.2)) i := by
      rw [W_components]
      exact zero_lt_one
    have hm := Ico_subset_Icc_self hs
    exact ((component_cont W_smooth.continuous s i).continuousAt.eventually
      (eventually_gt_nhds hw)).and
      ((current_cont s hm i).continuousAt.eventually (eventually_gt_nhds (current_pos s hm i)))
  exact ((impact_frequent Q ζ hζ).and_eventually (hi.and (hc.and hj))).mono fun ω h =>
    ⟨h.2.1,h.1,nonzero_shear ω h.2.2.1 hs,h.2.2.2⟩

end AxisSheet


end

end NullPenrose.ShearedFit
