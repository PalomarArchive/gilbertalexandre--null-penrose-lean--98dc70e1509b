module

public import NullPenrose.Characteristic.QuasilinearUpperOriginalJets
public import NullPenrose.Characteristic.QuasilinearUpperLegs

/-!
# Orientation and physical agreement in the original affine collar
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.Einstein Chart.Stereo Matrix
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open scoped Matrix.Norms.Operator

variable {ν a b d V : ℝ} {O J : Set ℝ} {D : Set Plane}
  {G : MetricFamily} {A : PotentialFamily} {χ : Bool → Spacetime → Spacetime}
  {w y : Bool → Slice → Value} {L : Bool → LegJet Spacetime}
  {i : Bool} {p : Spacetime}


open Leg (Parameters)

theorem Represents.signed {f : Slice → Spacetime} {B : LegJet Spacetime} {z : Parameters}
    (h : Represents f .u B z) (hb : ∀ y, B.point y 1 = 0) (hn : B.normal z 1 < 0) :
    ∀ᶠ q in 𝓝 ((0:ℝ),z), (0 < f q 1 ↔ q.1 < 0) ∧ (f q 1 < 0 ↔ 0 < q.1) := by
  have hs : ContDiffAt ℝ ∞ f (0,z) := h.smooth
  have ht : fderiv ℝ f (0,z) (axis 1) 1 < 0 := by
    change fderiv ℝ f (Face.u.includeLeg z) (axis Face.u.n) 1 < 0
    rw [h.normal]
    exact hn
  have hd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ f q (axis 1)) (0,z) :=
    (hs.fderiv_right (by simp)).clm_apply contDiffAt_const
  have he : ∀ᶠ q in 𝓝 ((0:ℝ),z),
      DifferentiableAt ℝ f q ∧ fderiv ℝ f q (axis 1) 1 < 0 := by
    filter_upwards [(hs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
      (contDiffAt_pi.mp hd 1).continuousAt.eventually (gt_mem_nhds ht)] with q hq hq'
    exact ⟨hq.differentiableAt one_ne_zero,hq'⟩
  obtain ⟨U,hU,W,hW,hc⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨l,r,hm,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hm),
    continuous_snd.continuousAt.eventually hW,
    continuous_snd.continuousAt.eventually h.trace] with q hq hw hh
  have hv : f (0,q.2) 1 = 0 := (congrFun hh 1).trans (hb _)
  have hD (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt (fun u => f (u,q.2) 1)
      (fderiv ℝ f (t,q.2) (axis 1) 1) t := by
    have hf : DifferentiableAt ℝ f (t,q.2) := (hc (a := (t,q.2)) ⟨hi ht,hw⟩).1
    have hl : HasDerivAt (fun u => (u,q.2)) (axis 1) t :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact hasDerivAt_pi.mp (hf.hasFDerivAt.comp_hasDerivAt t hl) 1
  have ha : StrictAntiOn (fun u => f (u,q.2) 1) (Ioo l r) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht => (hD t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(hD t (interior_subset ht)).deriv]
    exact (hc (a := (t,q.2)) ⟨hi (interior_subset ht),hw⟩).2
  exact ⟨by simpa only [hv] using ha.lt_iff_gt hm hq,
    by simpa only [hv] using ha.lt_iff_gt hq hm⟩

namespace Normalized

variable {P R : Spacetime → Spacetime} {F B : Spacetime → Mat}
  (h : Normalized w L ν a O J D G A χ)

include h

theorem reversed (i : Bool) (hp : p ∈ LegStrip 1 0 O D)
    (hb : ∀ z, (L i).point z 1 = 0) (hn : (L i).normal (fromChart p).2 1 < 0) :
    ∀ᶠ q in 𝓝 p, (0 < χ i q 1 ↔ q 1 < 0) ∧ (χ i q 1 < 0 ↔ 0 < q 1) := by
  have hχ := (h.represents i (fromChart p).2 hp.2.1 hp.2.2).signed hb hn
  have hm : ((0:ℝ),(fromChart p).2) = fromChart p := by
    rw [show (0:ℝ) = (fromChart p).1 from hp.1.symm]
  rw [hm] at hχ
  have he := fromChart.continuous.continuousAt.eventually hχ
  simp only [Function.comp_apply,to_from] at he
  exact he

theorem return_side (i : Bool) (hp : P p ∈ LegStrip 1 0 O D)
    (hb : ∀ z, (L i).point z 1 = 0) (hn : (L i).normal (fromChart (P p)).2 1 < 0)
    (hP : ContinuousAt P p) (hr : χ i ∘ P =ᶠ[𝓝 p] R) :
    ∀ᶠ q in 𝓝 p, (0 < R q 1 ↔ P q 1 < 0) ∧ (R q 1 < 0 ↔ 0 < P q 1) := by
  filter_upwards [hP.eventually (h.reversed i hp hb hn),hr] with q hq hR
  rw [← hR]
  exact hq

omit h in
theorem transport_germ (hP : ContinuousAt P p) (hf : F =ᶠ[𝓝 (P p)] B) :
    pullMetric P F =ᶠ[𝓝 p] pullMetric P B := by
  filter_upwards [hP.eventually hf] with z hz
  rw [pullMetric,pullMetric,hz]

variable (hc : Collared h.long ν b d V y)
include hc

theorem return_past (i : Bool) (hp : P p ∈ LegStrip 1 0 O D)
    (hv : P p 0 ∈ Ioo 0 V)
    (hb : ∀ z, (L i).point z 1 = 0) (hn : (L i).normal (fromChart (P p)).2 1 < 0)
    (hP : ContDiffAt ℝ ∞ P p) (hr : χ i ∘ P =ᶠ[𝓝 p] R) :
    ∀ᶠ q in 𝓝 p, 0 < R q 1 →
      pullMetric P (Einstein.metric (y i)) =ᶠ[𝓝 q] pullMetric R (Einstein.metric (w i)) ∧
      pullMetric P (exterior (potential (y i))) =ᶠ[𝓝 q]
        pullMetric R (exterior (potential (w i))) := by
  have ht (M : Spacetime → Mat) : pullMetric P (pullMetric (χ i) M) =ᶠ[𝓝 p] pullMetric R M :=
    (pull_comp hP (h.smooth i _ hp) M).trans (pull_germ hr M)
  filter_upwards [h.return_side i hp hb hn hP.continuousAt hr,
    hP.continuousAt.eventually (h.physical_past hc i hp hv),
    (hP.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
    (ht (Einstein.metric (w i))).eventuallyEq_nhds,
    (ht (exterior (potential (w i)))).eventuallyEq_nhds] with q hs hq hD hm hf
  intro ho
  obtain ⟨h₁,h₂⟩ := hq (hs.1.mp ho)
  exact ⟨(transport_germ hD.continuousAt h₁).trans hm,(transport_germ hD.continuousAt h₂).trans hf⟩


omit h hc in
theorem open_uniform {K : Set ℝ} {X : Bool → Set Plane} {P : Bool → Spacetime → Prop}
    (hK : IsCompact K) (hX : ∀ i, IsCompact (X i))
    (hh : ∀ i, ∀ z ∈ LegStrip 1 0 K (X i), ∀ᶠ r in 𝓝 z, P i r) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ, IsOpen W ∧ K ⊆ W ∧ ∀ i, ∀ p : Spacetime,
      p 1 ∈ Ioo (-ε) ε → p 0 ∈ W → (fromChart p).2.2 ∈ X i → P i p := by
  have ht (i : Bool) : ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ, IsOpen W ∧ K ⊆ W ∧ ∀ p : Spacetime,
      p 1 ∈ Ioo (-ε) ε → p 0 ∈ W → (fromChart p).2.2 ∈ X i → P i p := by
    let U := {q : Slice | P i (toChart q)}
    have hs : ({0} : Set ℝ) ×ˢ K ×ˢ X i ⊆ interior U := by
      rintro ⟨t,s,x⟩ ⟨ht,hs,hx⟩
      have hz : t = 0 := ht
      subst t
      exact mem_interior_iff_mem_nhds.mpr (toChart.continuous.continuousAt.eventually
        (hh i (toChart (0,s,x)) ⟨rfl,hs,by rw [from_to];exact hx⟩))
    obtain ⟨A,B,hA,hB,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton
      (hK.prod (hX i)) isOpen_interior hs
    obtain ⟨V,W,hV,_,h₄,h₅,h₆⟩ := generalized_tube_lemma hK (hX i) hB h₂
    obtain ⟨ε,hε,h₇⟩ := shrink (P := fun t => t ∈ A)
      (hA.eventually_mem (h₁ (mem_singleton _)))
    refine ⟨ε,hε,V,hV,h₄,?_⟩
    intro p hp hv hx
    have hf : P i (toChart (fromChart p)) :=
      interior_subset (h₃ (a := fromChart p) ⟨h₇ _ hp,h₆ ⟨hv,h₅ hx⟩⟩)
    rwa [to_from] at hf
  obtain ⟨ε,hε,W,hW,hw,h₁⟩ := ht false
  obtain ⟨δ,hδ,V,hV,hv,h₂⟩ := ht true
  refine ⟨min ε δ,lt_min hε hδ,W ∩ V,hW.inter hV,subset_inter hw hv,?_⟩
  intro i p hp hk hx
  cases i
  · exact h₁ _ (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hp) hk.1 hx
  exact h₂ _ (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hp) hk.2 hx

end Normalized

namespace Graph.Collar

variable {E Y : OpenPartialHomeomorph Site Site} {j : Bool}
  {l u : Stereo.Sphere → ℝ} {s₀ s₁ s₂ sTop δ : ℝ} {U : Set ℝ}


def SideAgreement (Y : OpenPartialHomeomorph Site Site) (s₀ : ℝ)
    (l : Stereo.Sphere → ℝ) (w y : Bool → Slice → Value) (i : Bool) (p : Spacetime) : Prop :=
  event i p ∈ Y.source ∧ Y (event i p) ∈ valid i ∧
  (0 < p 1 ↔ expression Y i i p 1 < 0) ∧
  (p 1 < 0 ↔ 0 < expression Y i i p 1) ∧ (0 < p 1 →
    pullMetric (expression Y i i) (metric (y i)) =ᶠ[𝓝 p]
      pullMetric (old s₀ l i) (metric (w i)) ∧
    pullMetric (expression Y i i) (exterior (potential (y i))) =ᶠ[𝓝 p]
      pullMetric (old s₀ l i) (exterior (potential (w i))))

variable {W H₀ : ℝ} {I : Set ℝ}
    (hl : Factor l) (h : Normalized w L ν a O J D G A χ)
    (hc : Collared h.long ν b d V y) (hw : Window ν W H₀ I w L)
    (he : Diffeomorphism χ (sTop - s₀) l u D (Icc 0 V) δ U E)
    (hO : Icc 0 V ⊆ O) (hI : Icc 0 V ⊆ I)

include hl h hc hw he hO hI

theorem Diffeomorphism.side_agreement
    (hp : event i p ∈ (physical E s₀ hl).target)
    (hy : (physical E s₀ hl).symm (event i p) ∈ valid i)
    (hx : expression (physical E s₀ hl).symm i i p ∈ LegStrip 1 0 (Ioo 0 V) D) :
    ∀ᶠ q in 𝓝 p, SideAgreement (physical E s₀ hl).symm s₀ l w y i q := by
  let Y := (physical E s₀ hl).symm
  let P := expression Y i i
  have hm := strip_mono 1 0 Ioo_subset_Icc_self Subset.rfl hx
  have hχ := he.return_change hl hp hy hm
  have hP := expression_smooth (physical_smooth hl he).2 hp hy
  have hz := strip_mono 1 0 hO Subset.rfl hm
  have hn := hw.negative i (fromChart (P p)).2 (hI hm.2.1)
  have hs := h.return_side i hz (hw.base i) hn hP.continuousAt hχ
  have ha := h.return_past hc i hz hx.2.1 (hw.base i) hn hP hχ
  have hy' := (Y.continuousAt hp).comp ((event_continuous i).continuousAt (x := p))
  filter_upwards [hs,ha,(event_continuous i).continuousAt.eventually
    (Y.open_source.eventually_mem hp),hy'.eventually ((valid_open i).eventually_mem hy)]
    with q ht hg hq hc'
  have h₁ : 0 < old s₀ l i q 1 ↔ 0 < q 1 := mul_pos_iff_of_pos_left (hl.positive (event i q).2.2)
  have h₂ : old s₀ l i q 1 < 0 ↔ q 1 < 0 := by
    have hlt : l (event i q).2.2 * q 1 < l (event i q).2.2 * 0 ↔ q 1 < 0 :=
      mul_lt_mul_iff_right₀ (hl.positive (event i q).2.2)
    rw [mul_zero] at hlt
    exact hlt
  exact ⟨hq,hc',h₁.symm.trans ht.1,h₂.symm.trans ht.2,fun ho => hg (h₁.mpr ho)⟩

/-- A single collar width works for both stereographic charts and the
whole closed affine band. The old physical solution is recovered on
the positive side of the original transverse coordinate. -/
theorem physical_agreement {A₀ H H' V' : ℝ} (hu : Factor u)
    (hm : Margins (sTop - s₀) (sTop - s₁) A₀ l u H H' V V')
    (hs₂ : s₂ < sTop) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Z : Set ℝ, IsOpen Z ∧ Icc s₁ s₂ ⊆ Z ∧
      ∀ i, ∀ p : Spacetime, p 1 ∈ Ioo (-ε) ε → p 0 ∈ Z →
      (fromChart p).2.2 ∈ closure (cover.angle i).target →
      SideAgreement (physical E s₀ hl).symm s₀ l w y i p := by
  apply Normalized.open_uniform isCompact_Icc target_compact
  intro i p hp
  obtain ⟨⟨s,x⟩,hs,hx,rfl⟩ := long_point hp
  obtain ⟨hp,heq,ht⟩ := meets_strip hl hu he hm hs₂ hs (Stereo.point i x)
  have hev : event i (toChart (0,s,x)) = (0,s,Stereo.point i x) := by rw [event,from_to]
  have hX : expression (physical E s₀ hl).symm i i (toChart (0,s,x)) =
      toChart (0,(sTop-s) / u (Stereo.point i x),x) := by
    simp only [expression,Function.comp_apply,hev,heq,coordinates,localData,Stereo.angular_point]
  apply he.side_agreement hl h hc hw hO hI
  · rwa [hev]
  · rw [hev,heq]
    exact Stereo.point_away i x
  rw [hX]
  exact ⟨rfl,ht,by rw [from_to];exact h.long.covers i hx⟩

end Graph.Collar

end NullPenrose.Characteristic.Goursat.Crossing.Upper
