module

public import NullPenrose.ShearedComplete.D3Inequality

/-!
# Positive radial costs on a dense set of generators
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


/-- The angular average detects every open set of sky directions, including
neighborhoods of the polar directions. The approximating coordinates need
not converge to the chosen angular coordinates. -/
lemma sky_sequence {P : Angle → Prop} (hp : ∀ᵐ ω ∂skyProb, P ω) (ω : Angle) :
    ∃ w : ℕ → Angle, (∀ n, P (w n)) ∧
      Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)) := by
  have hc : sky ω ∈ closure (sky '' {η | P η}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    by_contra! hf
    let g (x : V3) := max 0 (ε - Dist.dist (sky ω) x)
    have hg : Continuous g := continuous_const.max
      (continuous_const.sub (continuous_const.dist continuous_id))
    have hz : ∀ᵐ η ∂skyProb, g (sky η) = 0 := by
      filter_upwards [hp] with η hη
      exact max_eq_left (sub_nonpos.mpr (hf _ ⟨η,hη,rfl⟩))
    have he := sky_zero hg hz (show sky ω ∈ S2 from nVec_dot_self _ _)
    exact hε.not_ge (by simpa [g] using he)
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose w hw he using hx
  exact ⟨w,hw,by simpa only [he]⟩

lemma liminf_integral {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] f n)
    (ht : ∀ᵐ t ∂μ, Tendsto (fun n => f n t) atTop (𝓝 (g t))) {b : ℝ}
    (hb : Tendsto (fun n => ∫ t, f n t ∂μ) atTop (𝓝 b)) :
    (∫ t, g t ∂μ) ≤ b := by
  have hv : Tendsto (fun n => ∫ t, min (g t) (f n t) ∂μ) atTop (𝓝 (∫ t, g t ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n => (hg.inf (hf n)).aestronglyMeasurable) hg ?_ ?_
    · intro n
      filter_upwards [hp n,ae_all_iff.mpr hp,ht] with t ht' hm hn
      have h : 0 ≤ g t := ge_of_tendsto' hn hm
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min h ht')]
      exact min_le_left _ _
    filter_upwards [ht] with t ht'
    simpa only [min_self] using (tendsto_const_nhds (x := g t)).min ht'
  exact le_of_tendsto_of_tendsto' hv hb fun n =>
    integral_mono (hg.inf (hf n)) (hf n) fun _ => min_le_right _ _


/-- A nonnegative gap vanishes on every ray if it vanishes almost
everywhere and has a decomposition into a positive cost integral minus
a continuous angular term. Only convergence for a.e. radial time is
used, allowing jumps along the moving graphs. -/
lemma zero_gap {F : Angle → ℝ → ℝ} {G H : Angle → ℝ}
    (hi : ∀ ω, IntegrableOn (F ω) (Ioi 0))
    (hp : ∀ ω, 0 ≤ᵐ[MeasureTheory.volume.restrict (Ioi 0)] F ω)
    (hv : ∀ ω (w : ℕ → Angle), Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)) →
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioi 0),
        Tendsto (fun n => F (w n) t) atTop (𝓝 (F ω t)))
    (hh : ∀ ω (w : ℕ → Angle), Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)) →
      Tendsto (fun n => H (w n)) atTop (𝓝 (H ω)))
    (he : ∀ ω, (∫ t in Ioi (0:ℝ), F ω t) = H ω + G ω)
    (hn : ∀ ω, 0 ≤ G ω) (hz : ∀ᵐ ω ∂skyProb, G ω = 0) (ω : Angle) :
    G ω = 0 := by
  obtain ⟨w,hw,ht⟩ := sky_sequence hz ω
  have hu : Tendsto (fun n => ∫ t in Ioi (0:ℝ), F (w n) t) atTop (𝓝 (H ω)) := by
    simpa only [he,hw,add_zero] using hh ω w ht
  have hl := liminf_integral (fun n => hi (w n)) (hi ω) (fun n => hp (w n))
    (hv _ _ ht) hu
  rw [he] at hl
  linarith [hn ω]

end RN


end

end NullPenrose.ShearedFit
