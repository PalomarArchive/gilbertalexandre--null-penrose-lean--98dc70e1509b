module

public import NullPenrose.Characteristic.QuasilinearLocalControl

/-!
# A multiplier with interior angular support

The support narrows only in the transverse null direction. A positive
width remains over the concentric half-size rectangle at every time.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation Goursat Goursat.Chart

namespace Rect

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {p : Point} {ε V r b t : ℝ} {x : Plane}

variable {K ρ : ℝ}

def taper (x : Plane) (r ρ K : ℝ) (p : Point) : ℝ :=
  Real.smoothTransition (shape x r ρ (rate K) p)

theorem taper_nonneg (x : Plane) (r ρ K : ℝ) (p : Point) :
    0 ≤ taper x r ρ K p := Real.smoothTransition.nonneg _

theorem taper_pos : 0 < taper x r ρ K p ↔ 0 < shape x r ρ (rate K) p := by
  refine ⟨fun h => ?_, Real.smoothTransition.pos_of_pos⟩
  exact lt_of_not_ge fun hn => h.ne' (Real.smoothTransition.zero_iff_nonpos.mpr hn)

theorem regular_taper (x : Plane) (r ρ K : ℝ) :
    ContDiff ℝ 1 (taper x r ρ K) :=
  Real.smoothTransition.contDiff.comp (regular_shape _ _ _ _)

theorem taper_interior (hr : 0 < r) (hp : p ∈ sector V x r)
    (ht : 0 < taper x r ρ K p) : ang p ∈ ball x r := by
  apply profile_interior hr hp.2.2.2
  intro he
  have h := taper_pos.mp ht
  have hu := hp.2.1
  simp only [shape,he,sq,mul_zero] at h
  unfold U at hu
  linarith

theorem taper_off (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ)
    (hp : p ∈ sector V x r) (hε : ε ≤ U p) :
    taper x r ρ K =ᶠ[𝓝 p] 0 := by
  have hn : shape x r ρ (rate K) p < 0 :=
    lt_of_not_ge fun h => hε.not_gt (shape_narrow hc hs hp h)
  filter_upwards [(regular_shape x r ρ (rate K)).continuous.continuousAt
    (gt_mem_nhds hn)] with q hq
  exact Real.smoothTransition.zero_iff_nonpos.mpr (le_of_lt hq)

theorem taper_width (x : Plane) (V : ℝ) (hr : 0 < r) (hρ : 0 < ρ) (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ ∀ p : Point, p.1 ≤ V → U p ≤ d →
      ang p ∈ closedBall x (r/2) → 0 < taper x r ρ K p := by
  obtain ⟨m,hm,hmin⟩ := profile_min x hr
  let m₀ := amplitude ρ (rate K) (V,0) * m^2
  have hm₀ : 0 < m₀ := mul_pos (mul_pos hρ (discount_pos _ _)) (sq_pos_of_pos hm)
  refine ⟨m₀/4,by positivity,fun p ht hu he => taper_pos.mpr ?_⟩
  have hd : amplitude ρ (rate K) (V,0) ≤ amplitude ρ (rate K) p :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (rate_pos hK).le))) hρ.le
  have hp : 0 < amplitude ρ (rate K) p := mul_pos hρ (discount_pos _ _)
  have h := mul_le_mul hd (pow_le_pow_left₀ hm.le (hmin _ he) 2) (sq_nonneg _) hp.le
  change m₀ ≤ _ at h
  unfold U at hu
  unfold shape
  linarith only [hm₀,hu,h]

variable [FiniteDimensional ℝ F]

theorem admissible_taper (h : LocalProblem B C w ε V x r)
    (hc : Control B C ε V x r K) (hs : SmallAmplitude K ε ρ)
    (hp : p ∈ sector V x r) (ht : 0 < taper x r ρ K p) :
    Admissible (energyAt F C) (matrixAt F B C) (taper x r ρ K) 0 p := by
  have hw := taper_pos.mp ht
  have hB := local_bounds h hc hs hp hw
  have he := (spatial h (sector_region hp (shape_narrow hc hs hp hw.le).le)).2
  have hφ := (regular_shape x r ρ (rate K)).differentiable one_ne_zero p
  have hm : ContDiffAt ℝ 1 Real.smoothTransition (shape x r ρ (rate K) p) :=
    Real.smoothTransition.contDiffAt
  have hd := (hm.differentiableAt one_ne_zero).hasDerivAt.comp_hasFDerivAt p
    hφ.hasFDerivAt
  intro z
  rw [zero_mul,zero_mul,show fderiv ℝ (taper x r ρ K) p = _ from hd.fderiv,
    smul_apply,smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
  have hx := flux_nonnegative (B := B p) (C := C p) (n := slope
    (amplitude ρ (rate K) p) (profile x r (ang p)) (gradient x r p))
    hB.symmetric he hB.normal_speed hB.causal z
  rw [shape_derivative]
  simp only [ray,energyAt,flux,matrixAt,ContinuousLinearMap.comp_apply,
    mul_neg,Finset.sum_neg_distrib,neg_mul]
  linarith only [hx]

end Rect

end Wave

end NullPenrose.Characteristic.Quasilinear
