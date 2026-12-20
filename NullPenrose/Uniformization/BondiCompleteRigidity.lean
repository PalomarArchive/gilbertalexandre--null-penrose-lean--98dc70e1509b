module

public import NullPenrose.ShearedComplete.D3Pointwise
public import NullPenrose.Uniformization.BondiMixedTransport

/-!
# All-angle equality from the complete smooth data

The four transported matter and connection fields are continuous up to
the initial cut. The optical velocity also has a continuous representative
through every marked parameter. Consequently the equality conditions
hold on every generator at each positive affine parameter.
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

namespace Rays

variable {O : Observer} {D : Gauge} {S : Expansion} {T : Radiation}
  (h : Rays O D S T)

lemma section_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {H : ℝ → V3 → E}
    (hh : ∀ s, 0 ≤ s → ∀ x, SectionAt k H (s,x)) :
    ContinuousOn (Function.uncurry H) (Ici 0 ×ˢ univ) := by
  rintro ⟨s,x⟩ ⟨hs,-⟩
  obtain ⟨f,hf,he⟩ := hh s hs x
  refine hf.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (he.self_of_nhds hs)
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with p hp hq
  exact hq hp.1

lemma pulled_continuous (O : Observer) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {H : ℝ → V3 → E}
    (hh : ∀ s, 0 ≤ s → ∀ x, SectionAt k H (s,x)) :
    ContinuousOn (fun z : Base3 => H z.1 (O.x z.2)) (Ici 0 ×ˢ S2) :=
  (section_continuous hh).comp
    (continuous_fst.prodMk (O.x_C2.continuous.comp continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1,trivial⟩)

lemma pushed_continuous (O : Observer) {H : ℝ → V3 → V3} {k : WithTop ℕ∞}
    (hh : ∀ s, 0 ≤ s → ∀ x, SectionAt k H (s,x)) :
    ContinuousOn (pushOne O H) (Ici 0 ×ˢ S2) := by
  have hc : Continuous (fun z : Base3 => O.x z.2) := O.x_C2.continuous.comp continuous_snd
  exact (O.f_C2.continuous.comp hc).continuousOn.smul
    ((O.U_C2.continuous.comp hc).continuousOn.clm_apply (pulled_continuous O hh))

variable (hr : RegularFields S T)
include h hr

lemma joint_connection : ContinuousOn h.smoothData.W (Ici 0 ×ˢ S2) :=
  pushed_continuous O (fun _ hs x => D.connection_section O hs x hr)

lemma joint_incoming : ContinuousOn h.smoothData.e (Ici 0 ×ˢ S2) :=
  pulled_continuous O (fun _ hs x => D.incoming_section O hs x hr)

lemma joint_mixed : ContinuousOn h.smoothData.Jm (Ici 0 ×ˢ S2) := by
  apply pushed_continuous O (k := 0)
  intro s hs x
  have hb := (D.slope O hs x).of_le (show (0:WithTop ℕ∞) ≤ 1 by norm_num)
  have hp := (D.polar O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
  have ht := (D.tilted_section O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
  have hi := (D.scale_section O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
  have hj := hp.comp (contDiff_zero.mpr hr.outgoing)
  have hJ := hp.comp (contDiff_zero.mpr hr.mixed)
  exact (hi.inv hs (D.scale_pos O s x).ne').smul
    (hJ.add ((((SectionAt.const 2).mul hj).mul ht).smul hb))

lemma joint_outgoing :
    ContinuousOn (fun z : RN.Angle × ℝ => (h.smoothData.X z.1).j z.2)
      (univ ×ˢ Ioi 0) := by
  have hc : ∀ s, 0 ≤ s → ∀ x, SectionAt 0 (D.outgoing O T) (s,x) := by
    intro s hs x
    have hp := (D.polar O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
    have hi := (D.scale_section O hs x).of_le (show (0:WithTop ℕ∞) ≤ 2 by norm_num)
    exact (hp.comp (contDiff_zero.mpr hr.outgoing)).div hi.sq hs
      (sq_pos_of_pos (D.scale_pos O s x)).ne'
  change ContinuousOn (fun z : RN.Angle × ℝ => D.outgoing O T z.2 (O.x (RN.sky z.1)))
    (univ ×ˢ Ioi 0)
  exact (pulled_continuous O hc).comp (f := fun z : RN.Angle × ℝ => (z.2,RN.sky z.1))
    (continuous_snd.prodMk (continuous_nVec.comp continuous_fst)).continuousOn
    (fun z hz => ⟨le_of_lt hz.2,nVec_dot_self z.1.1 z.1.2⟩)

omit hr in
lemma optical_continuous (ω : RN.Angle) (i j : Fin 2) :
    ContinuousOn (fun s => (h.smoothData.X ω).Dm s i j) (Ioi 0) := by
  change ContinuousOn (fun s => (h.ray ω).Dm s i j) (Ioi 0)
  simp_rw [h.ray_velocity ω]
  exact (velocity_continuous O D ω h.order i j).continuousOn

theorem rigidity (hl : h.smoothData.toComplete.Laws)
    (hp : h.smoothData.InitialPressure) :
    2*h.smoothData.energy = h.smoothData.area ↔
      ∃ Z : Test uncharged, h.smoothData.Matched Z 0 ∧ Z.a = h.smoothData.area ∧
        (∀ x ∈ S2, h.smoothData.p x = 0) ∧ ∀ ω, (h.smoothData.beam Z ω).moment = 0 ∧
          (h.smoothData.beam Z ω).MatchedJacobi ∧ ∀ s, 0 < s →
            (h.smoothData.X ω).j s = 0 ∧ h.smoothData.e (s,RN.sky ω) = 0 ∧
              h.smoothData.mixed ω s = 0 ∧ h.smoothData.Aligned Z ω s :=
  h.smoothData.iff_all hl hp (h.joint_connection hr) (h.joint_outgoing hr)
    (h.joint_incoming hr) (h.joint_mixed hr) h.optical_continuous

omit h hr in
lemma source_surj (O : Observer) (x : Sph) : ∃ ω : RN.Angle, sourceAt O ω = x := by
  obtain ⟨θ,φ,he⟩ := exists_nVec_eq (O.yp (pt_dot_self x))
  refine ⟨(θ,φ),?_⟩
  apply Subtype.ext
  apply WithLp.ofLp_injective
  change O.x (nVec θ φ) = pt x
  rw [he,O.xy (pt_dot_self x)]

omit h hr in
lemma tilted_surj (D : Gauge) (O : Observer) (x : V3) {r : ℝ}
    (hr : D.tilted O 0 x < r) : ∃ s : ℝ, 0 < s ∧ D.tilted O s x = r := by
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop 0).and
    ((D.tends_radius O x).eventually (eventually_gt_atTop r))).exists
  have hc : Continuous (fun t => D.tilted O t x) :=
    continuous_iff_continuousAt.mpr (fun t => (D.affine_speed O t x).continuousAt)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hb.le hc.continuousOn (show r ∈
    Icc (D.tilted O 0 x) (D.tilted O b x) from ⟨hr.le,hb'.le⟩)
  refine ⟨s,hs.1.lt_of_ne ?_,he⟩
  rintro rfl
  exact hr.ne he

omit hr in
theorem zero_matter (hz : ∀ ω s, 0 < s →
    (h.smoothData.X ω).j s = 0 ∧ h.smoothData.e (s,RN.sky ω) = 0)
    (x : Sph) {r : ℝ} (hr : D.tilted O 0 (pt x) < r) :
    T.j (r,pt x) = 0 ∧ T.e (r,pt x) = 0 ∧ T.J (r,pt x) = 0 := by
  obtain ⟨ω,rfl⟩ := source_surj O x
  let x := sourceAt O ω
  obtain ⟨s,hs,rfl⟩ := tilted_surj D O (pt x) hr
  let z : Base3 := (D.tilted O s (pt x),pt x)
  have hj : T.j z = 0 :=
    (div_eq_zero_iff.mp (show T.j z / D.scale O s (pt x) ^ 2 = 0 from (hz ω s hs).1)).resolve_right
      (pow_ne_zero _ (D.scale_pos O s (pt x)).ne')
  have hc := h.matter s hs.le x
  have hJ : T.J z = 0 := by
    by_contra hn
    have hp : 0 < Matter.charge (D.cometric O S s (pt x)) (T.J z) :=
      (h.normalized hs.le x).positive.strict _ hc.2 hn
    have hm : Matter.charge (D.cometric O S s (pt x)) (T.J z) ≤
        4 * z.1 ^ 2 * (T.j z * T.e z) := hc.1.cone
    rw [hj,zero_mul,mul_zero] at hm
    exact hp.not_ge hm
  refine ⟨hj,?_,hJ⟩
  have he : Matter.incoming (D.cometric O S s (pt x)) z.1 (T.j z) (T.e z) (T.J z)
      (logSlope O D.R s (pt x)) = 0 := (hz ω s hs).2
  simpa only [Matter.incoming,hJ,hj,dotProduct_zero,zero_div,zero_mul,add_zero] using he

theorem zero_matter_closed (hz : ∀ ω s, 0 < s →
    (h.smoothData.X ω).j s = 0 ∧ h.smoothData.e (s,RN.sky ω) = 0)
    (x : Sph) {r : ℝ} (hr₀ : D.tilted O 0 (pt x) ≤ r) :
    T.j (r,pt x) = 0 ∧ T.e (r,pt x) = 0 ∧ T.J (r,pt x) = 0 := by
  have hc : Continuous (fun t : ℝ => (t,pt x)) := continuous_id.prodMk continuous_const
  have he : ∀ᶠ t in 𝓝[>] r, T.j (t,pt x) = 0 ∧ T.e (t,pt x) = 0 ∧ T.J (t,pt x) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact h.zero_matter hz x (hr₀.trans_lt ht)
  refine ⟨?_,?_,?_⟩
  · exact tendsto_nhds_unique ((hr.outgoing.comp hc).continuousWithinAt.tendsto)
      (tendsto_const_nhds.congr' (he.mono fun _ h => h.1.symm))
  · exact tendsto_nhds_unique ((hr.incoming.comp hc).continuousWithinAt.tendsto)
      (tendsto_const_nhds.congr' (he.mono fun _ h => h.2.1.symm))
  · exact tendsto_nhds_unique ((hr.mixed.comp hc).continuousWithinAt.tendsto)
      (tendsto_const_nhds.congr' (he.mono fun _ h => h.2.2.symm))

end Rays

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
