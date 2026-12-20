module

public import NullPenrose.Characteristic.QuasilinearUpperAgreement
public import NullPenrose.Restart.CornerActualLegVacuum

/-!
# Agreement with the original physical fields on all angular representatives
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

namespace Graph.Collar

variable {E Y : OpenPartialHomeomorph Site Site} {j : Bool}
  {l u : Stereo.Sphere → ℝ} {s₀ s₁ s₂ sTop δ : ℝ} {U : Set ℝ}


namespace Past

variable {z : Bool → Slice → Value} {W : Set ℝ} {ε : ℝ} {q : Slice}


def Germ (z w : Bool → Slice → Value) (s₀ : ℝ) (l : Stereo.Sphere → ℝ)
    (i : Bool) (p : Spacetime) : Prop :=
  metric (z i) =ᶠ[𝓝 p] pullMetric (old s₀ l i) (metric (w i)) ∧
  exterior (potential (z i)) =ᶠ[𝓝 p] pullMetric (old s₀ l i) (exterior (potential (w i)))

theorem active {R : LegPatch 1 0 O D G A} (hc : Collared R ν b d V y)
    (hy : PhysicalCollar Y s₁ s₂ sTop u b d V ε W)
    (ha : SideAgreement Y s₀ l w y i (toChart q))
    (ht : q.1 ∈ Ioo 0 ε) (hs : q.2.1 ∈ W) :
    Germ (pulled Y y) w s₀ l i (toChart q) := by
  have hx : event i (toChart q) ∈ band ε W := by
    rw [event,from_to]
    exact ⟨⟨(neg_lt_zero.mpr hy.positive).trans ht.1,ht.2⟩,hs,mem_univ _⟩
  have hj := ha.2.1
  have hq : fromChart (expression Y i i (toChart q)) ∈ collar b d V univ := by
    have ht := hy.lands hx
    rw [← event_expression hj] at ht
    exact ⟨ht.1,ht.2.1,mem_univ _⟩
  have hm := (pulled_pair hy.smooth hc.coherent ha.1 hj).1
  have hf := pulled_maxwell hy.smooth hy.smooth_inv hc.coherent ha.1 hj
    (hc.smooth i _ hq) (hc.physical i _ hq)
  obtain ⟨he,hf'⟩ := ha.2.2.2.2 ht.1
  exact ⟨hm.trans he,hf.trans hf'⟩

theorem old_smooth (hl : Factor l) (s₀ : ℝ) (i : Bool) (p : Spacetime) :
    ContDiffAt ℝ ∞ (old s₀ l i) p :=
  expression_smooth (parameter_smooth s₀ hl) (i := i) (j := i) (p := p)
    (mem_univ _) (event_mem i p)

theorem old_domain (s₀ : ℝ) (l : Stereo.Sphere → ℝ) (hp : p ∈ Global.domain i j) :
    old s₀ l i p ∈ Global.domain i j := by
  change (fromChart (coordinates i (oldCoordinates s₀ l (event i p)))).2.2 ∈ Global.overlap i j
  simp only [coordinates,localData,from_to,oldCoordinates,event,Stereo.angular_point]
  exact hp

theorem commute (hl : Factor l) (s₀ : ℝ) (hp : p ∈ Global.domain i j) :
    Φ i j ∘ old s₀ l i =ᶠ[𝓝 p] old s₀ l j ∘ Φ i j := by
  let T := (parameter s₀ hl).toOpenPartialHomeomorph
  have hd : event i p ∈ T.source := mem_univ _
  have hv : T (event i p) ∈ valid i := event_mem i p
  exact (expression_change hd hv j).symm.trans (change_expression T hp j)

theorem transfer (hl : Factor l) (hp : p ∈ Global.domain i j)
    {Z Z' B B' : Spacetime → Mat}
    (hz : Z =ᶠ[𝓝 p] pullMetric (Φ i j) Z')
    (hb : B =ᶠ[𝓝 (old s₀ l i p)] pullMetric (Φ i j) B')
    (he : Z' =ᶠ[𝓝 (Φ i j p)] pullMetric (old s₀ l j) B') :
    Z =ᶠ[𝓝 p] pullMetric (old s₀ l i) B := by
  have h₁ := Global.smooth hp
  have h₂ := Global.smooth (old_domain s₀ l hp)
  have h₃ := old_smooth hl s₀ i p
  have h₄ := old_smooth hl s₀ j (Φ i j p)
  calc
    Z =ᶠ[𝓝 p] pullMetric (Φ i j) Z' := hz
    _ =ᶠ[𝓝 p] pullMetric (Φ i j) (pullMetric (old s₀ l j) B') :=
      Normalized.transport_germ h₁.continuousAt he
    _ =ᶠ[𝓝 p] pullMetric (old s₀ l j ∘ Φ i j) B' := Normalized.pull_comp h₁ h₄ B'
    _ =ᶠ[𝓝 p] pullMetric (Φ i j ∘ old s₀ l i) B' :=
      Normalized.pull_germ (commute hl s₀ hp).symm B'
    _ =ᶠ[𝓝 p] pullMetric (old s₀ l i) (pullMetric (Φ i j) B') :=
      (Normalized.pull_comp h₃ h₂ B').symm
    _ =ᶠ[𝓝 p] pullMetric (old s₀ l i) B := Normalized.transport_germ h₃.continuousAt hb.symm

theorem angular_fields (hz : Global.Coherent z) (hp : p ∈ Global.domain i j)
    (hi : ContDiffAt ℝ ∞ (z i) (fromChart p))
    (hj : ContDiffAt ℝ ∞ (z j) (fromChart (Φ i j p)))
    (hu : IsUnit (metric (z j) (Φ i j p))) :
    exterior (potential (z i)) =ᶠ[𝓝 p] pullMetric (Φ i j) (exterior (potential (z j))) := by
  have hJ : IsUnit (jacMat (Φ i j) p) := by
    have ht := Global.jac_unit (q := fromChart p) hp
    rwa [to_from] at ht
  have hiu : IsUnit (metric (z i) p) := by
    rw [(hz.germs hp).1.eq_of_nhds,pullMetric]
    exact (((isUnit_transpose _).mpr hJ).mul hu).mul hJ
  have h₁ := metric_smooth_at hi
  have h₂ := metric_smooth_at hj
  have h₃ := potential_smooth_at hi
  have h₄ := potential_smooth_at hj
  rw [to_from] at h₁ h₂ h₃ h₄
  have hχ : Rechart.Change (Φ i j) (metric (z i)) (metric (z j)) p :=
    ⟨(Global.smooth hp).of_le (by simp),
      Gauge.regular_at h₁ (Eventually.of_forall fun _ => metric_symm _) hiu,
      Gauge.regular_at h₂ (Eventually.of_forall fun _ => metric_symm _) hu,(hz.germs hp).1⟩
  exact hχ.form_germ h₃ h₄ (hz.germs hp).2

theorem Germ.change (h : Germ z w s₀ l j (Φ i j p)) (hl : Factor l)
    (hz : Solved ν ε W z) (hw : Global.Coherent w) (hs : ∀ i, ContDiff ℝ ∞ (w i))
    (hp : p ∈ Global.domain i j) (ht : p 1 ∈ Ioo (-ε) ε) (hv : p 0 ∈ W) :
    Germ z w s₀ l i p := by
  have ha : (fromChart (Φ i j p)).1 ∈ Ioo (-ε) ε := by rw [Φ,from_to];exact ht
  have hb : (fromChart (Φ i j p)).2.1 ∈ W := by rw [Φ,from_to];exact hv
  have hU := (hz.physical j _ ha hb).equations.nonsingular
  rw [to_from] at hU
  have ho : IsUnit (metric (w j) (Φ i j (old s₀ l i p))) := by
    have he : Φ i j (old s₀ l i p) = old s₀ l j (Φ i j p) := (commute hl s₀ hp).eq_of_nhds
    rw [h.1.eq_of_nhds,pullMetric,Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,
      Matrix.det_mul,isUnit_iff_ne_zero] at hU
    rw [he,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hU)
  have hp' := old_domain s₀ l hp
  exact ⟨transfer hl hp (hz.coherent.germs hp).1 (hw.germs hp').1 h.1,
    transfer hl hp (angular_fields hz.coherent hp (hz.smooth i _ ht hv) (hz.smooth j _ ha hb) hU)
      (angular_fields hw hp' (hs i).contDiffAt (hs j).contDiffAt ho) h.2⟩

theorem every_chart (hl : Factor l) (hz : Solved ν ε W z)
    (hw : Global.Coherent w) (hs : ∀ i, ContDiff ℝ ∞ (w i))
    (h : ∀ i, ∀ p : Spacetime, p 1 ∈ Ioo 0 ε → p 0 ∈ W →
      (fromChart p).2.2 ∈ closure (cover.angle i).target → Germ z w s₀ l i p)
    (i : Bool) (p : Spacetime) (ht : p 1 ∈ Ioo 0 ε) (hv : p 0 ∈ W) : Germ z w s₀ l i p := by
  obtain ⟨j,hj⟩ := Stereo.core_covers (Stereo.point i (fromChart p).2.2)
  have ⟨ha,hb⟩ := Stereo.core_inside j (interior_subset hj)
  have hp : p ∈ Global.domain i j := ha
  have hh : Germ z w s₀ l j (Φ i j p) := by
    apply h
    · exact ht
    · exact hv
    rw [Φ,from_to]
    exact subset_closure hb
  exact hh.change hl hz hw hs hp ⟨(neg_lt_zero.mpr hz.positive).trans ht.1,ht.2⟩ hv

theorem to_edge {F B : Spacetime → Mat}
    (hF : ContDiffAt ℝ ∞ F p) (hB : ContDiffAt ℝ ∞ B p) (hp : p 1 = 0)
    (hε : 0 < ε) (he : ∀ t ∈ Ioo 0 ε, F =ᶠ[𝓝 (Function.update p 1 t)] B) (n : ℕ) :
    iteratedFDeriv ℝ n F p = iteratedFDeriv ℝ n B p := by
  have ht : Tendsto (Function.update p 1) (𝓝[>] (0:ℝ)) (𝓝 p) := by
    have hh := (hasDerivAt_update p 1 (p 1)).continuousAt.tendsto
    rw [Function.update_eq_self,hp] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hF.continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp ht)
    ((hB.continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
    with t ht ht'
  exact ((he t ⟨ht,ht'⟩).iteratedFDeriv ℝ n).eq_of_nhds

theorem jet (hl : Factor l) (hz : Solved ν ε W z) (hs : ∀ i, ContDiff ℝ ∞ (w i))
    (h : ∀ i, ∀ p : Spacetime, p 1 ∈ Ioo 0 ε → p 0 ∈ W → Germ z w s₀ l i p)
    (i : Bool) (p : Spacetime) (ht : p 1 ∈ Ico 0 ε) (hv : p 0 ∈ W) :
    Agreement z w s₀ l i p := by
  intro n
  rcases ht.1.eq_or_lt with he|he
  · have hh (t : ℝ) (ht : t ∈ Ioo 0 ε) : Germ z w s₀ l i (Function.update p 1 t) :=
      h _ _ (by rw [Function.update_self];exact ht)
        (by rw [Function.update_of_ne (by decide : (0:Index) ≠ 1)];exact hv)
    have hh' := hz.smooth i (fromChart p) ⟨(neg_lt_zero.mpr hz.positive).trans_le ht.1,ht.2⟩ hv
    have ha : ContDiffAt ℝ ∞ (z i ∘ fromChart) p :=
      hh'.comp p fromChart.contDiff.contDiffAt
    have hg : ContDiffAt ℝ ∞ (metric (z i)) p := metricL.contDiff.contDiffAt.comp p ha
    have hA : ContDiffAt ℝ ∞ (potential (z i)) p := potentialL.contDiff.contDiffAt.comp p ha
    have hg' : ContDiffAt ℝ ∞ (metric (w i)) (old s₀ l i p) :=
      (metricL.contDiff.comp ((hs i).comp fromChart.contDiff)).contDiffAt
    have hA' : ContDiffAt ℝ ∞ (potential (w i)) (old s₀ l i p) :=
      (potentialL.contDiff.comp ((hs i).comp fromChart.contDiff)).contDiffAt
    have hχ := old_smooth hl s₀ i p
    exact ⟨to_edge hg (Normalized.pull_smooth hχ hg') he.symm hz.positive
        (fun t ht => (hh t ht).1) n,
      to_edge (Normalized.smooth_exterior hA)
        (Normalized.pull_smooth hχ (Normalized.smooth_exterior hA')) he.symm hz.positive
        (fun t ht => (hh t ht).2) n⟩
  obtain ⟨hm,hf⟩ := h i p ⟨he,ht.2⟩ hv
  exact ⟨(hm.iteratedFDeriv ℝ n).eq_of_nhds,(hf.iteratedFDeriv ℝ n).eq_of_nhds⟩

/-- Smooth tensor agreement on the entire old half of an open affine
band, including arbitrary transverse derivatives at its null edge. -/
structure Continuation (ν s₀ s₁ s₂ : ℝ) (l : Stereo.Sphere → ℝ)
    (w : Bool → Slice → Value) (ε : ℝ) (W : Set ℝ) (z : Bool → Slice → Value) : Prop
    extends Recovered ν s₀ s₁ s₂ l w ε W z where
  interior : ∀ i, ∀ p : Spacetime, p 1 ∈ Ioo 0 ε → p 0 ∈ W → Germ z w s₀ l i p
  boundary : ∀ i, ∀ p : Spacetime, p 1 ∈ Ico 0 ε → p 0 ∈ W → Agreement z w s₀ l i p

variable {H₀ H H' A₀ V' : ℝ} {I : Set ℝ} {W₀ : ℝ}

theorem extension (hl : Factor l) (hu : Factor u)
    (hw : Window ν W₀ H₀ I w (reversed w (sTop - s₀) l u))
    (h : Extended w (reversed w (sTop - s₀) l u) ν V V' I y b d)
    (hm : Margins (sTop - s₀) (sTop - s₁) A₀ l u H H' V V') (hs₂ : s₂ < sTop) :
    ∃ ε W z, Continuation ν s₀ s₁ s₂ l w ε W z ∧ (VacuumRegion ν b d V y → Bare ν ε W z) := by
  obtain ⟨a,O,J,D,G,T,χ,hO,hi,hn,_,_,hc⟩ := h
  have ho : Icc 0 V ⊆ O := Subset.trans (Icc_subset_Icc_right hm.new_extra.le) hO
  obtain ⟨δ,U,E,he,ε,W,hW⟩ := physical_collar hn hl hu hm ho hs₂ hc.negative hc.positive
  obtain ⟨r,hr,Z,hZ,hz,hp⟩ := physical_agreement hl hn hc hw he ho (ho.trans hi) hu hm hs₂
  let Y := (physical E s₀ hl).symm
  have hy : PhysicalCollar Y s₁ s₂ sTop u b d V (min ε r) (W ∩ Z) := by
    have hsub : band (min ε r) (W ∩ Z) ⊆ band ε W :=
      Set.prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
        (Set.prod_mono inter_subset_left Subset.rfl)
    exact ⟨lt_min hW.positive hr,hW.opened.inter hZ,subset_inter hW.contains hz,
      hsub.trans hW.domain,fun _ hq => hW.lands (hsub hq),hW.smooth,hW.smooth_inv,hW.affine⟩
  have hs := hy.solved hc
  have hg : ∀ i, ∀ p : Spacetime, p 1 ∈ Ioo 0 (min ε r) → p 0 ∈ W ∩ Z →
      Germ (pulled Y y) w s₀ l i p := by
    apply every_chart hl hs hw.coherent hw.smooth
    intro i p ht hv hx
    have ht' : p 1 ∈ Ioo (-r) r :=
      ⟨(neg_lt_zero.mpr hr).trans ht.1,ht.2.trans_le (min_le_right _ _)⟩
    have ha := hp i p ht' hv.2 hx
    have hh := active (q := fromChart p) hc hy (by rwa [to_from]) ht hv
      (i := i) (s₀ := s₀) (l := l) (w := w)
    rwa [to_from] at hh
  have hj := jet hl hs hw.smooth hg
  exact ⟨_,_,_,⟨⟨hs,hy.contains,fun s hs i x _ =>
    hj i (toChart (0,s,x)) ⟨le_rfl,hy.positive⟩ (hy.contains hs)⟩,hg,hj⟩,hy.bare hc⟩

end Past
end Graph.Collar

end NullPenrose.Characteristic.Goursat.Crossing.Upper
