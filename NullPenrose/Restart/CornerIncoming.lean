module

public import NullPenrose.Restart.CornerGlobalHorizon
public import NullPenrose.Characteristic.QuasilinearCrossStereo

/-!
# Recovering the reduced equations on the known side from geometric data
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

open Crossing (strip collar KnownSide ConsistentStrip TwoSided)
open scoped Matrix.Norms.Operator

variable {a b d : ℝ} {S : Sources}
    {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {W : Bool → Set Slice} {f g : Bool → Slice → Value} {p : Spacetime}

/-- Agreement with the transverse extension uses the optical gauge readings.
The remaining transverse derivatives need not be prescribed at all. -/
structure ShortMatch (a : ℝ) (D : Set Plane) (G H : MetricFamily)
    (A T : PotentialFamily) : Prop where
  metric : ∀ i, EqOn (H i) (G i) (LegStrip 0 1 (Icc a 0) D)
  potential : ∀ i, EqOn (T i) (A i) (LegStrip 0 1 (Icc a 0) D)
  gauges : ∀ i, EqOn (assigned (H i) (T i)) (assigned (G i) (A i)) (LegStrip 0 1 (Icc a 0) D)

/-- Physical data on the known collar, including an extension of its
contracted gauge functions. No wave equations for the extension are assumed. -/
structure Incoming (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (ν a V : ℝ) (S : Sources) : Prop where
  negative : a < 0
  positive : 0 < V
  long : Icc 0 V ⊆ O
  short : Icc a 0 ⊆ P
  fields : ShortMatch a D G H A T
  geometric : ∀ i, ∀ q ∈ strip a 0 V (closure (cover.angle i).target),
    Global.Physical ν (L.fields i) q
  overlap : ConsistentStrip cover L.fields action a 0 V
  assigned : ∀ i, ∀ p : Spacetime, p 1 ∈ Icc a 0 → p 0 ∈ O → (fromChart p).2.2 ∈ D →
    (S.h i p,S.ψ i p) = Stereo.assigned (G i) (A i) p

namespace Incoming

variable (h : Incoming L R ν a V S)
include h

theorem closed (i : Bool) :
    closure (interior (strip a 0 V (closure (cover.angle i).target))) =
      strip a 0 V (closure (cover.angle i).target) := by
  rw [strip,interior_prod_eq,interior_prod_eq,closure_prod_eq,closure_prod_eq,
    closure_interior_Icc h.negative.ne,closure_interior_Icc h.positive.ne,
    cover_target,closure_ball _ (by norm_num : (2:ℝ) ≠ 0),
    interior_closedBall _ (by norm_num : (2:ℝ) ≠ 0),closure_ball _ (by norm_num)]

theorem zero (i : Bool) (q : Slice) (hq : q ∈ strip a 0 V (closure (cover.angle i).target)) :
    errors (S.data i) (L.fields i) q = 0 := by
  have he := h.assigned i (toChart q) hq.1 (h.long hq.2.1) (by rw [from_to];exact L.covers _ hq.2.2)
  have hh := (assigned_iff (B := S.data i) rfl).mp he
  rw [errors,LegPatch.fields,metric_encode,potential_encode]
  exact Prod.ext hh.1 hh.2

theorem equation (i : Bool) (q : Slice)
    (hq : q ∈ strip a 0 V (closure (cover.angle i).target)) :
    (q,L.fields i q) ∈ (formula (S.data i) ν).domain ∧
      (formula (S.data i) ν).op (L.fields i) q = 0 := by
  have hp := (h.geometric i q hq).equations
  have hh := L.fields_smooth i
  have hv := hp.nonsingular
  refine ⟨(metric_unit _ _).mpr hv,(system_iff _ _ hh _ hv).mp ?_⟩
  have hd : ContDiffAt ℝ ∞ (GaugeWave.state ((S.data i).C (metric (L.fields i)))
      ((S.data i).Υ (metric (L.fields i)) (potential (L.fields i)))) (toChart q) := by
    rw [state_eq _ hh]
    exact (values_smooth _).contDiffAt.comp _ (evaluation_smooth hh hv)
  have hr := Gauge.regular_at (metric_smooth_at hh.contDiffAt)
    (Eventually.of_forall (fun _ => metric_symm _)) hv
  refine (GaugeWave.reduced_iff hr (congrArg Prod.fst (h.zero i q hq)) ?_ ?_).mpr
    ⟨hp.electric,hp.einstein⟩
  · intro r s
    exact GaugeWave.pd_zero (h.closed i) (contDiffAt_pi.mp hd.fst s)
      (fun z hz => congrFun (congrArg Prod.fst (h.zero i z hz)) s) hq r
  exact GaugeWave.pd_zero (h.closed i) hd.snd
    (fun z hz => congrArg Prod.snd (h.zero i z hz)) hq

theorem canonical (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (i : Bool) (q : Slice) (hq : q ∈ strip a 0 V (closure (cover.angle i).target))
    (ha : q ∈ axes) :
    Canonical (symbol (q,L.fields i q)) := by
  have hh : (fromChart (toChart q)).2.2 ∈ D := by rw [from_to]; exact L.covers i hq.2.2
  rcases ha with hu|hv
  · have hp : toChart q ∈ LegStrip 1 0 O D := ⟨hu,h.long hq.2.1,hh⟩
    simpa only [from_to] using L.canonical hp (pL i _ hp)
  have hp : toChart q ∈ LegStrip 0 1 P D := ⟨hv,h.short hq.1,hh⟩
  have he : L.fields i q = R.fields i q := by
    apply transfer_values <;> rw [LegPatch.fields,LegPatch.fields]
    · rw [metric_encode,metric_encode]
      exact (h.fields.metric i ⟨hv,hq.1,hh⟩).symm
    rw [potential_encode,potential_encode]
    exact (h.fields.potential i ⟨hv,hq.1,hh⟩).symm
  rw [he]
  simpa only [from_to] using R.canonical hp (pR i _ hp)

theorem actual (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (i : Bool) (q : Slice) (hq : q ∈ strip a 0 V (closure (cover.angle i).target))
    (ht : Robust 1 (symbol (q,L.fields i q))) :
    Actual (S.data i) ν (L.fields i) q := by
  have hp := h.geometric i q hq
  have he := h.equation i q hq
  have hh := h.zero i q hq
  refine ⟨Einstein.physical _ (L.fields_smooth i) he.1 he.2
    (fun ha => ⟨h.canonical pL pR i q hq ha,hh⟩),hp.signature,?_,
    congrArg Prod.fst hh,congrArg Prod.snd hh,hp.equations⟩
  rwa [← symbol_eq] at ht

end Incoming

theorem left_tube {K : Set Plane} {Q : Slice → Prop} (hk : IsCompact K)
    (hh : ∀ q ∈ longLeg V K, ∀ᶠ z in 𝓝 q, Q z) :
    ∀ᶠ b in 𝓝[<] (0:ℝ), ∀ q ∈ strip b 0 V K, Q q := by
  have hs : longLeg V K ⊆ interior {q | Q q} :=
    fun q hq => mem_interior_iff_mem_nhds.mpr (hh q hq)
  obtain ⟨I,A,hI,_,hi,ha,he⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod hk) isOpen_interior hs
  obtain ⟨l,r,hr,hh'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hI.mem_nhds (hi (mem_singleton _)))
  filter_upwards [Ioo_mem_nhdsLT hr.1] with t ht q hq
  exact interior_subset (he ⟨hh' (Icc_subset_Ioo ht.1 hr.2 hq.1),ha hq.2⟩)

namespace Incoming

variable (h : Incoming L R ν a V S)
include h

theorem temporal (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (i : Bool) :
    ∀ᶠ b in 𝓝[<] (0:ℝ), ∀ q ∈ strip b 0 V (closure (cover.angle i).target),
      Robust 1 (symbol (q,L.fields i q)) := by
  apply left_tube (Q := fun q => Robust 1 (symbol (q,L.fields i q))) (target_compact i)
  intro q hq
  have hu : q.1 = 0 := hq.1
  have hh : q ∈ strip a 0 V (closure (cover.angle i).target) :=
    ⟨by rw [hu];exact right_mem_Icc.mpr h.negative.le,hq.2⟩
  have hd := (h.equation i q hh).1
  have hr := (h.canonical pL pR i q hh (Or.inl hu)).robust (L := 1) one_pos
  have hc : ContinuousAt (fun z : Slice => (z,L.fields i z)) q :=
    (continuous_id.prodMk (L.fields_smooth i).continuous).continuousAt
  exact hc.eventually ((symbol_smooth _ hd).continuousAt.eventually
    ((robust_open _).eventually_mem hr))

theorem actual_strip (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H) :
    ∀ᶠ b in 𝓝[<] (0:ℝ), ∀ i, ∀ q ∈ strip b 0 V (cover.common i i),
      Actual (S.data i) ν (L.fields i) q := by
  filter_upwards [Ioo_mem_nhdsLT h.negative,eventually_all.mpr (h.temporal pL pR)]
    with t ht hh i q hq
  have hx := subset_closure (cover.common_subset i i hq.2.2).1
  exact h.actual pL pR i q ⟨Icc_subset_Icc_left ht.1.le hq.1,hq.2.1,hx⟩
    (hh i q ⟨hq.1,hq.2.1,hx⟩)

theorem known {S' : Sources} (hU : 0 ≤ U) (hr : Prepared L R ν U V S' f W) :
    ∀ᶠ b in 𝓝[<] (0:ℝ), ∀ i, KnownSide (formula (S.data i) ν)
      (L.fields i) (f i) b V (cover.angle i).target := by
  have ht (i) : ∀ᶠ b in 𝓝[<] (0:ℝ),
      ∀ q ∈ strip b 0 V (cover.angle i).target, q ∈ W i := by
    apply left_tube (Q := fun q => q ∈ W i) (K := closure (cover.angle i).target)
        (target_compact i) _ |>.mono
    · exact fun _ he _ hq => he _ ⟨hq.1,hq.2.1,subset_closure hq.2.2⟩
    intro q hq
    have hu : q.1 = 0 := hq.1
    exact (hr.opened i).eventually_mem (hr.contains i
      ⟨by rw [hu];exact left_mem_Icc.mpr hU,hq.2⟩)
  filter_upwards [Ioo_mem_nhdsLT h.negative,eventually_all.mpr ht] with t ht' hw i
  refine ⟨⟨univ,isOpen_univ,subset_univ _,(L.fields_smooth i).contDiffOn⟩,
    fun q hq => h.equation i q ⟨Icc_subset_Icc_left ht'.1.le hq.1,hq.2.1,
      subset_closure hq.2.2⟩,?_⟩
  intro q hq ha
  rcases ha with hu|hv
  · exact ((hr.solved i).axis .u q (hw i _ hq) hu).value.symm
  have hp : toChart q ∈ LegStrip 0 1 (Icc a 0) D :=
    ⟨hv,Icc_subset_Icc_left ht'.1.le hq.1,by rw [from_to];exact L.covers i (subset_closure hq.2.2)⟩
  refine Eq.trans ?_ ((hr.solved i).axis .v q (hw i _ hq) hv).value.symm
  change L.fields i q = R.fields i q
  apply transfer_values <;> rw [LegPatch.fields,LegPatch.fields]
  · rw [metric_encode,metric_encode]
    exact (h.fields.metric i hp).symm
  rw [potential_encode,potential_encode]
  exact (h.fields.potential i hp).symm

end Incoming

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
