module

public import NullPenrose.Characteristic.QuasilinearCrossJoin
public import NullPenrose.Restart.CornerPrepared

/-!
# Matching transverse jets of the two characteristic developments
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Reduction Chart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Formula F} {f g : Slice → F} {K Ω : Set Plane}
  {a b V : ℝ} {q : Slice} {z : ℝ × Plane}

/-- A common smooth extension of the local operator near one compact
part of the long leg. The metric need only be defined in the physical
open set of field values. -/
theorem leg_extension [FiniteDimensional ℝ F]
    (hf : ContDiff ℝ ∞ f) (hk : IsCompact K)
    (hd : ∀ q ∈ longLeg V K, (q,f q) ∈ P.domain ∧ Canonical (P.metric (q,f q))) :
    ∃ Q : Principal F, ∀ q ∈ longLeg V K,
      Canonical (Q.metric (q,f q)) ∧
      ∀ w : Slice → F, ContinuousAt w q → w q = f q → Q.op w =ᶠ[𝓝 q] P.op w := by
  have hc := (longLeg_compact hk V).image (graph_smooth hf).continuous
  have he : graph f '' longLeg V K ⊆ P.active 1 univ := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨(hd _ hp).1,mem_univ _,(hd _ hp).2.robust zero_lt_one⟩
  have ho := P.active_open 1 isOpen_univ
  obtain ⟨S,hS,h₁,h₂⟩ := exists_compact_between hc ho he
  obtain ⟨T,hT,h₃,h₄⟩ := exists_compact_between hS ho h₂
  obtain ⟨χ,hχ,hb,hs,hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hS.isClosed h₃
  have ht : P.Transition 1 univ χ := by
    refine ⟨hχ,fun z => hb ⟨z,rfl⟩,?_⟩
    unfold tsupport
    rw [hs]
    exact (closure_minimal interior_subset hT.isClosed).trans h₄
  refine ⟨Formula.continuation hf ht,?_⟩
  intro p hp
  have hi : (p,f p) ∈ interior S := h₁ ⟨p,hp,rfl⟩
  constructor
  · simpa [Formula.continuation,Formula.continuedMetric,
      (hone _).mp (interior_subset hi),interpolate_one] using (hd _ hp).2
  intro w hw hwe
  have h' : graph w p ∈ interior S := by simpa only [graph,hwe] using hi
  have hs' : ContinuousAt (graph w) p := continuousAt_id.prodMk hw
  filter_upwards [hs' (isOpen_interior.mem_nhds h')] with y hy
  exact (Formula.continuation_eq hf ht (p := y) (u := w)
    ((hone _).mp (interior_subset hy))).2

theorem residual_zero {Q : Principal F} (hf : ContDiff ℝ ∞ f) (hab : a < b)
    (hz : (0 : ℝ) ∈ Icc a b) (h : Q.op f =ᶠ[𝓝 (0,z)] P.op f)
    (he : ∀ s ∈ Icc a b, P.op f (s,z) = 0) (k : ℕ) :
    jetU k (Q.reduced.wave.op f) z = 0 := by
  rw [Q.reduced.wave_op hf,Q.op_eq hf]
  have hs : ContDiff ℝ ∞ (fun t => Q.op f (t,z)) :=
    (Q.op_smooth hf).comp (contDiff_id.prodMk contDiff_const)
  have hh : (fun t => Q.op f (t,z)) =ᶠ[𝓝 (0:ℝ)] fun t => P.op f (t,z) :=
    (show ContinuousAt (fun t : ℝ => (t,z)) 0 by fun_prop).eventually h
  have hn : (𝓝[Ioo a b] (0:ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  apply tendsto_nhds_unique
    ((hs.continuous_iteratedDeriv k (by simp)).continuousWithinAt (x := 0) (s := Ioo a b))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,hh.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds]
    with t ht hh'
  have hh'' : (fun t => P.op f (t,z)) =ᶠ[𝓝 t] fun _ => 0 :=
    (isOpen_Ioo.eventually_mem ht).mono fun _ hy => he _ (Ioo_subset_Icc_self hy)
  rw [(hh'.trans hh'').iteratedDeriv_eq,iteratedDeriv_const]
  simp

def strip (a b V : ℝ) (Ω : Set Plane) : Set Slice :=
  Icc a b ×ˢ (Icc 0 V ×ˢ Ω)

/-- Both developments use one smooth transverse trace at the corner.
Its derivatives in the transverse direction are not additional input. -/
structure Matching (P : Formula F) (f g : Slice → F)
    (a b V : ℝ) (Ω : Set Plane) : Prop where
  negative : a < 0
  positive : 0 < b
  time : 0 < V
  open_angles : IsOpen Ω
  left_smooth : ContDiff ℝ ∞ f
  right_smooth : ContDiff ℝ ∞ g
  left : ∀ p ∈ strip a 0 V Ω, (p,f p) ∈ P.domain ∧ P.op f p = 0
  right : ∀ p ∈ strip 0 b V Ω, (p,g p) ∈ P.domain ∧ P.op g p = 0
  leg : ∀ p ∈ longLeg V Ω, f p = g p ∧ Canonical (P.metric (p,f p))
  corner : ∀ x ∈ Ω, ∃ r : ℝ → F, ContDiff ℝ ∞ r ∧
    (∀ t ∈ Icc a 0, f (t,0,x) = r t) ∧ (∀ t ∈ Icc 0 b, g (t,0,x) = r t)

theorem Matching.initial_jets (h : Matching P f g a b V Ω) (k : ℕ)
    (x : Plane) (hx : x ∈ Ω) : jetU k f (0,x) = jetU k g (0,x) := by
  obtain ⟨r,hr,hl,hu⟩ := h.corner x hx
  exact corner_jet h.negative h.positive h.left_smooth h.right_smooth
    (r := fun p => r p.1) (hr.comp contDiff_fst) hl hu k

variable [FiniteDimensional ℝ F]

theorem Matching.transverse_jets (h : Matching P f g a b V Ω) :
    ∀ k, ∀ x ∈ Ω, ∀ t ∈ Icc 0 V, jetU k f (t,x) = jetU k g (t,x) := by
  intro k x hx
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.open_angles.mem_nhds hx)
  have hleg (p) (hp : p ∈ longLeg V (closedBall x r)) : p ∈ longLeg V Ω :=
    ⟨hp.1,hp.2.1,hs hp.2.2⟩
  have hd (p) (hp : p ∈ longLeg V (closedBall x r)) :
      (p,f p) ∈ P.domain ∧ Canonical (P.metric (p,f p)) := by
    have hl : p.1 ∈ Icc a 0 := by
      rw [show p.1 = 0 from hp.1]
      exact right_mem_Icc.mpr h.negative.le
    exact ⟨(h.left p ⟨hl,(hleg p hp).2⟩).1,(h.leg p (hleg p hp)).2⟩
  obtain ⟨Q,hQ⟩ := leg_extension h.left_smooth (isCompact_closedBall _ _) hd
  have hm {y : Plane} {t : ℝ} (hy : y ∈ ball x r) (ht : t ∈ Icc 0 V) :
      ((0:ℝ),t,y) ∈ longLeg V (closedBall x r) := ⟨rfl,ht,ball_subset_closedBall hy⟩
  have hc (t : ℝ) (ht : t ∈ Ioo 0 V) (y) (hy : y ∈ ball x r) :
      NullAt Q.reduced.wave f (t,y) := by
    have hc := (hQ _ (hm hy (Ioo_subset_Icc_self ht))).1
    exact ⟨hc.uu,Prod.ext hc.uv hc.xu⟩
  refine transport_jets isOpen_ball h.left_smooth h.right_smooth h.time hc
    ?_ ?_ (fun i y hy => h.initial_jets i y (hs (ball_subset_closedBall hy)))
    k x (mem_ball_self hr)
  · intro i t ht y hy
    have hh := hm hy (Ioo_subset_Icc_self ht)
    have he := (hQ _ hh).2
    have hv := hleg _ hh
    have hl := residual_zero h.left_smooth h.negative (right_mem_Icc.mpr h.negative.le)
      (he f h.left_smooth.continuous.continuousAt rfl)
      (fun s hs => (h.left (s,t,y) ⟨hs,hv.2⟩).2) i
    have hu := residual_zero h.right_smooth h.positive (left_mem_Icc.mpr h.positive.le)
      (he g h.right_smooth.continuous.continuousAt (h.leg _ hv).1.symm)
      (fun s hs => (h.right (s,t,y) ⟨hs,hv.2⟩).2) i
    exact hl.trans hu.symm
  exact fun _ ht _ hy => (h.leg _ (hleg _ (hm hy ht))).1

end NullPenrose.Characteristic.Goursat.Crossing
