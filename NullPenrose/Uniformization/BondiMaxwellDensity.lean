module

public import NullPenrose.Uniformization.BondiConormalIntercept
public import NullPenrose.Characteristic.SachsTotal
public import NullPenrose.ShearedComplete.CutBound

/-!
# A uniform electromagnetic flux bound from undifferentiated matter decay

We estimate the electric density on every boosted affine level by
the *total* null currents in the luminosity gauge. The bound involves
no derivatives of the electromagnetic field at infinity.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder
namespace Light

variable {O : Observer} {D : Gauge} {S : Expansion} {T : Radiation}

private lemma bounded {F : Base3 → ℝ} {k : WithTop ℕ∞}
    (hf : ∀ s, 0 ≤ s → ∀ x, SectionAt k (Function.curry F) (s,x))
    (hu : Uniform 0 F) : ∃ C : ℝ, ∀ s, 0 ≤ s → ∀ x ∈ S2, ‖F (s,x)‖ ≤ C := by
  let c := fun z : Base3 => (max 0 z.1,z.2)
  have hc : Continuous c := (continuous_const.max continuous_fst).prodMk continuous_snd
  have hf' : Continuous (F ∘ c) := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨g,hg,he⟩ := hf (c z).1 (le_max_left _ _) (c z).2
    change ContDiffAt ℝ k g (c z) at hg
    apply (hg.continuousAt.comp hc.continuousAt).congr
    filter_upwards [(hc.tendsto z).eventually he] with w hw
    exact (hw (le_max_left _ _)).symm
  have hU : Order 0 0 (F ∘ c) := by
    refine ⟨hf',?_⟩
    rw [uniform_iff] at hu ⊢
    intro x
    refine (hu x).congr' ?_ EventuallyEq.rfl
    filter_upwards [(radius_limit x).eventually (eventually_ge_atTop 0)] with z hz
    simp [c,max_eq_right hz]
  obtain ⟨C,hC⟩ := hU.compact_bound S2 isCompact_S2
  refine ⟨C,fun s hs x hx => ?_⟩
  simpa only [Function.comp_apply,c,max_eq_right hs] using hC s hs x hx

private lemma scaled_bound {F : Base3 → ℝ} (hf : Continuous F) (hu : Uniform 4 F) :
    ∃ C : ℝ, ∀ s, 0 ≤ s → ∀ x ∈ S2, |s^4 * F (s,x)| ≤ C := by
  have h : Order 0 0 (fun z : Base3 => z.1^4 * F z) := by
    refine ⟨(continuous_fst.pow _).mul hf,?_⟩
    rw [uniform_iff] at hu ⊢
    intro x
    refine (hu x).congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    rw [pow_zero,one_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ z.1^4)]
  exact h.compact_bound S2 isCompact_S2

lemma slope_bound (H : Rays O D S T) (hz : RegularFields S T) :
    ∃ C : ℝ, ∀ s, 0 ≤ s → ∀ x ∈ S2,
      |Matter.charge (D.cometric O S s x) (logSlope O D.R s x)| ≤ C := by
  apply bounded (k := 1) (F := fun z =>
    Matter.charge (D.cometric O S z.1 z.2) (logSlope O D.R z.1 z.2))
  · intro s hs x
    have hs' := D.slope O hs x
    exact (((D.dual_section O hs x hz).of_le (by norm_num)).clm hs').dot hs'
  rw [uniform_iff]
  intro x
  have hh : Tendsto S.A (skyEnd x) (𝓝 0) := H.order.value.zero x
  have ht := (reciprocal_smooth (k := 0)).continuous.continuousAt.tendsto.comp
    (hh.comp (D.tilted_escape O x))
  have hc := D.logSlope_joint O x
  have hu : Continuous (fun q : End3 × V3 => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hb := tendsto_dot ((hu.tendsto _).comp (ht.prodMk_nhds hc)) hc
  simp only [pow_zero,one_mul]
  exact hb.norm.isBigO_one ℝ

private lemma electric_bound {U J B F f r e j b p : ℝ}
    (he : |r^4 * e| ≤ U) (hj : |r^4 * j| ≤ J) (hb : |b| ≤ B) (hf : |f| ≤ F)
    (hp : p^2 ≤ 2 * (e + j * b)) :
    |(f*r)^2 * p| ≤ sqrt (F^4 * (2 * (U + J * B))) := by
  have hjb := (abs_le.mp ((abs_mul (r^4*j) b).trans_le
    (mul_le_mul hj hb (abs_nonneg _) ((abs_nonneg _).trans hj)))).2
  have he' : r^4 * p^2 ≤ 2 * (U + J * B) := by
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ r^4 by positivity)
    linarith only [hm,(abs_le.mp he).2,hjb]
  have hp' : f^4 ≤ F^4 := by
    simpa only [← abs_pow,abs_of_nonneg (show 0 ≤ f^4 by positivity)] using
      (pow_le_pow_left₀ (abs_nonneg _) hf 4)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine le_trans (show ((f*r)^2*p)^2 = f^4 * (r^4 * p^2) by ring).le ?_
  exact mul_le_mul hp' he' (by positivity) (by positivity)

theorem bounded_density (H : Rays O D S T) (hz : RegularFields S T)
    (hj : Uniform 4 T.j) (he : Uniform 4 T.e) (A : RN.Radiation)
    (hc : ∀ ω s, 0 ≤ s → A.Cone H.smoothData.toComplete ω s) :
    ∃ C, RN.Radiation.Cut.Bounded H.smoothData A C := by
  obtain ⟨U,hU⟩ := scaled_bound hz.incoming he
  obtain ⟨J,hJ⟩ := scaled_bound hz.outgoing hj
  obtain ⟨B,hB⟩ := slope_bound H hz
  obtain ⟨F,hF⟩ := isCompact_S2.exists_bound_of_continuousOn O.f_C2.continuous.continuousOn
  refine ⟨sqrt (F^4 * (2 * (U+J*B))),?_⟩
  intro ω s hs
  let x := sourceAt O ω
  have hx : pt x ∈ S2 := pt_dot_self x
  have hp := radius_pos O D ω hs
  have hh : (A.electric (s,RN.sky ω))^2 ≤ D.incoming O S T s (pt x) :=
    (le_add_of_nonneg_right (sq_nonneg (A.magnetic (s,RN.sky ω)))).trans
      (sub_nonneg.mp (hc ω s hs).energy)
  change |(H.ray ω).ρ s * A.electric (s,RN.sky ω)| ≤ _
  rw [H.ray_density ω hs,← rescale_radius]
  exact electric_bound (hU _ hp.le _ hx) (hJ _ hp.le _ hx) (hB _ hs _ hx)
    (hF _ hx) (hh.trans (D.cone_bound O S T hs (H.normalized hs) (H.matter s hs) x))

end Light

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
