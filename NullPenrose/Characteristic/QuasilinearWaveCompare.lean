module

public import NullPenrose.Characteristic.QuasilinearWaveGlobal
public import NullPenrose.Restart.CornerPrepared

/-!
# A common hyperbolic continuation for comparing two local solutions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Transverse Reduction

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Formula F} {u v : Slice → F} {D E : Set Slice} {K : Set Plane}
  {U V L : ℝ}

/-- A smooth solution in one angular chart. Agreement on the null
faces is imposed separately, on the actual intersection of two charts. -/
structure LocalSolution (P : Formula F) (D : Set Slice) (u : Slice → F) : Prop where
  smooth : ∀ q ∈ D, ContDiffAt ℝ ∞ u q
  domain : ∀ q ∈ D, (q,u q) ∈ P.domain
  equation : ∀ q ∈ D, P.op u q = 0

theorem LocalSolution.restrict (h : LocalSolution P D u) (he : E ⊆ D) :
    LocalSolution P E u :=
  ⟨fun q hq => h.smooth q (he hq),fun q hq => h.domain q (he hq),
    fun q hq => h.equation q (he hq)⟩

theorem LocalSolution.graph_compact (h : LocalSolution P D u) (hd : IsCompact D) :
    IsCompact (graph u '' D) :=
  hd.image_of_continuousOn (continuousOn_id.prodMk (fun q hq =>
    (h.smooth q hq).continuousAt.continuousWithinAt))

theorem slab_small {S : Set Slice} (hk : IsCompact K)
    (hs : ∀ q ∈ longLeg V K, S ∈ 𝓝 q) :
    ∃ δ : ℝ, 0 < δ ∧ slab δ V K ⊆ S := by
  have hi : longLeg V K ⊆ interior S := fun q hq => mem_interior_iff_mem_nhds.mpr (hs q hq)
  obtain ⟨A,B,hA,_,ha,hb,he⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc.prod hk) isOpen_interior hi
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hA.mem_nhds (ha rfl))
  refine ⟨δ,hδ,?_⟩
  intro q hq
  have hx : q.1 ∈ A := hd (mem_closedBall_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_nonneg hq.1.1]; exact hq.1.2))
  exact interior_subset (he ⟨hx,hb hq.2⟩)

theorem LocalSolution.active_near (h : LocalSolution P D u) (hL : 0 < L)
    {q : Slice} (hq : q ∈ D) (hc : Canonical (P.metric (q,u q))) :
    ∀ᶠ y in 𝓝 q, graph u y ∈ P.active L univ :=
  (continuousAt_id.prodMk (h.smooth q hq).continuousAt)
    ((P.active_open L isOpen_univ).mem_nhds ⟨h.domain q hq,mem_univ _,hc.robust hL⟩)

theorem common_robust_region (hk : IsCompact K) (hU : 0 < U)
    (hu : LocalSolution P (slab U V K) u) (hv : LocalSolution P (slab U V K) v)
    (hL : 0 < L)
    (hc : ∀ q ∈ longLeg V K, Canonical (P.metric (q,u q)))
    (he : EqOn u v (longLeg V K)) :
    ∃ δ ∈ Ioc 0 U, graph u '' slab δ V K ∪ graph v '' slab δ V K ⊆ P.active L univ := by
  let S := graph u ⁻¹' P.active L univ ∩ graph v ⁻¹' P.active L univ
  have hs (q : Slice) (hq : q ∈ longLeg V K) : S ∈ 𝓝 q := by
    have hq' : q ∈ slab U V K := ⟨by rw [show q.1 = 0 from hq.1]; exact left_mem_Icc.mpr hU.le,hq.2⟩
    exact inter_mem (hu.active_near hL hq' (hc q hq))
      (hv.active_near hL hq' (by rw [← he hq]; exact hc q hq))
  obtain ⟨δ,hδ,hd⟩ := slab_small hk hs
  have hsub : slab (min δ U) V K ⊆ slab δ V K :=
    prod_mono (Icc_subset_Icc_right (min_le_left _ _)) (Subset.rfl)
  refine ⟨min δ U,⟨lt_min hδ hU,min_le_right _ _⟩,union_subset ?_ ?_⟩
  · exact image_subset_iff.mpr (fun _ hq => (hd (hsub hq)).1)
  exact image_subset_iff.mpr (fun _ hq => (hd (hsub hq)).2)

variable [FiniteDimensional ℝ F]

theorem common_operator (hL : 0 < L) (hd : IsCompact D)
    (hu : LocalSolution P D u) (hv : LocalSolution P D v)
    (ha : graph u '' D ∪ graph v '' D ⊆ P.active L univ) :
    ∃ Q : Principal F, Q.Global L ∧ ∀ q ∈ D,
      Q.metric (q,u q) = P.metric (q,u q) ∧ Q.op u q = 0 ∧ Q.op v q = 0 := by
  have hk := (hu.graph_compact hd).union (hv.graph_compact hd)
  obtain ⟨S,hs,h₁,h₂⟩ := exists_compact_between hk (P.active_open L isOpen_univ) ha
  obtain ⟨χ,hχ,hb,hS,hK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hk.isClosed h₁
  have ht : P.Transition L univ χ := by
    refine ⟨hχ,fun z => hb ⟨z,rfl⟩,?_⟩
    unfold tsupport
    rw [hS]
    exact (closure_minimal interior_subset hs.isClosed).trans h₂
  have hf : ContDiff ℝ ∞ (0 : Slice → F) := contDiff_const
  refine ⟨Formula.continuation hf ht,Formula.universal hf ht hL,?_⟩
  intro q hq
  have h₃ : χ (q,u q) = 1 := (hK _).mp (.inl ⟨q,hq,rfl⟩)
  have h₄ : χ (q,v q) = 1 := (hK _).mp (.inr ⟨q,hq,rfl⟩)
  refine ⟨?_,(Formula.continuation_eq hf ht h₃).2.trans (hu.equation _ hq),
    (Formula.continuation_eq hf ht h₄).2.trans (hv.equation _ hq)⟩
  simp [Formula.continuation,Formula.continuedMetric,h₃,interpolate_one]

end NullPenrose.Characteristic.Quasilinear.Wave
