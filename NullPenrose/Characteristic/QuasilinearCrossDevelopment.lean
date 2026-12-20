module

public import NullPenrose.Characteristic.QuasilinearCrossSolution
public import NullPenrose.Characteristic.QuasilinearWaveUnique

/-!
# Continuing a local solution across a characteristic leg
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

open NullPenrose.Characteristic.Quasilinear

variable {r : Slice → F} {W : ℝ}

/-- The old solution is smooth on an open neighborhood of the closed
incoming strip. Its two restrictions are specified only by values. -/
structure KnownSide (P : Formula F) (f r : Slice → F) (a V : ℝ) (Ω : Set Plane) : Prop where
  smooth : ∃ D, IsOpen D ∧ strip a 0 V Ω ⊆ D ∧ ContDiffOn ℝ ∞ f D
  equation : ∀ q ∈ strip a 0 V Ω, (q,f q) ∈ P.domain ∧ P.op f q = 0
  trace : ∀ q ∈ strip a 0 V Ω, q ∈ axes → f q = r q

theorem KnownSide.restrict (h : KnownSide P f r a V Ω) (hW : W ≤ V) (hK : K ⊆ Ω) :
    KnownSide P f r a W K := by
  have hs : strip a 0 W K ⊆ strip a 0 V Ω :=
    prod_mono Subset.rfl (prod_mono (Icc_subset_Icc_right hW) hK)
  obtain ⟨D,ho,hm,hf⟩ := h.smooth
  exact ⟨⟨D,ho,hs.trans hm,hf⟩,fun q hq => h.equation q (hs hq),
    fun q hq => h.trace q (hs hq)⟩

theorem KnownSide.smooth_at (h : KnownSide P f r a V Ω) (hq : q ∈ strip a 0 V Ω) :
    ContDiffAt ℝ ∞ f q := by
  obtain ⟨D,ho,hm,hf⟩ := h.smooth
  exact hf.contDiffAt (ho.mem_nhds (hm hq))

/-- A true two-sided solution with the old and new jets reproduced on
the corresponding closed sides, including all mixed angular derivatives. -/
structure Pasting (P : Formula F) (f g : Slice → F) (a b V : ℝ) (Ω : Set Plane) : Prop where
  solves : Wave.LocalSolution P (collar a b V Ω) (join f g)
  long : ∀ q ∈ longLeg V Ω, ∀ n, iteratedFDeriv ℝ n f q = iteratedFDeriv ℝ n g q
  left : ∀ q ∈ collar a b V Ω, q.1 ≤ 0 → ∀ n,
    iteratedFDeriv ℝ n (join f g) q = iteratedFDeriv ℝ n f q
  right : ∀ q ∈ collar a b V Ω, 0 ≤ q.1 → ∀ n,
    iteratedFDeriv ℝ n (join f g) q = iteratedFDeriv ℝ n g q

theorem KnownSide.local_match (h : KnownSide P f r a V Ω)
    (ha : a < 0) (hb : 0 < b) (hv : 0 < V) (hΩ : IsOpen Ω)
    (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g)
    (he : Wave.LocalSolution P (slab b V Ω) g)
    (hc : ∀ q ∈ longLeg V Ω, Canonical (P.metric (q,g q)))
    (ht : ∀ q ∈ slab b V Ω, q ∈ axes → g q = r q)
    {x : Plane} (hx : x ∈ Ω) :
    ∃ L : Set Plane, x ∈ L ∧ ∃ u, Matching P u g a b V L ∧
      ∀ p ∈ strip a 0 V L, u =ᶠ[𝓝 p] f := by
  obtain ⟨d,hd,hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx)
  have hsub : ball x d ⊆ Ω := ball_subset_closedBall.trans hd'
  obtain ⟨D,ho,hm,hf⟩ := h.smooth
  have hs : strip a 0 V (closedBall x d) ⊆ D :=
    (prod_mono Subset.rfl (prod_mono Subset.rfl hd')).trans hm
  obtain ⟨u,hu,heq⟩ := extend_near
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))) ho hs hf
  have hh (p) (hp : p ∈ strip a 0 V (ball x d)) :=
    heq p ⟨hp.1,hp.2.1,ball_subset_closedBall hp.2.2⟩
  have hk := h.restrict le_rfl hsub
  have hm' (p) (hp : p ∈ strip a 0 V (ball x d)) (hz : p ∈ axes) :
      u p = r p := (hh p hp).eq_of_nhds.trans (hk.trace p hp hz)
  refine ⟨ball x d,mem_ball_self hd,u,
    ⟨ha,hb,hv,isOpen_ball,hu,hg,?_,?_,?_,?_⟩,hh⟩
  · intro p hp
    rw [(hh p hp).eq_of_nhds,P.op_congr (hh p hp)]
    exact hk.equation p hp
  · intro p hp
    have hh' : p ∈ slab b V Ω := ⟨hp.1,hp.2.1,hsub hp.2.2⟩
    exact ⟨he.domain p hh',he.equation p hh'⟩
  · rintro ⟨s,t,y⟩ ⟨(rfl : s = 0),ht',hy⟩
    have hi : (0,t,y) ∈ strip a 0 V (ball x d) :=
      ⟨right_mem_Icc.mpr ha.le,ht',hy⟩
    have hj : (0,t,y) ∈ slab b V Ω := ⟨left_mem_Icc.mpr hb.le,ht',hsub hy⟩
    have hz : (0,t,y) ∈ axes := Or.inl rfl
    have h₀ := (hm' _ hi hz).trans (ht _ hj hz).symm
    exact ⟨h₀,by rw [h₀]; exact hc _ ⟨rfl,ht',hsub hy⟩⟩
  intro y hy
  refine ⟨fun s => r (s,0,y),hr.comp (contDiff_id.prodMk contDiff_const),?_,?_⟩
  · exact fun s hs' => hm' _ ⟨hs',left_mem_Icc.mpr hv.le,hy⟩ (Or.inr rfl)
  exact fun s hs' => ht _ ⟨hs',left_mem_Icc.mpr hv.le,hsub hy⟩ (Or.inr rfl)

omit [NormedSpace ℝ F] in
theorem join_congr {u : Slice → F} (g : Slice → F)
    (he : q.1 ≤ 0 → u =ᶠ[𝓝 q] f) : join u g =ᶠ[𝓝 q] join f g := by
  rcases le_or_gt q.1 0 with h | h
  · filter_upwards [he h] with p hp
    rcases lt_or_ge p.1 0 with hy | hy
    · rw [join_left hy,join_left hy,hp]
    rw [join_right hy,join_right hy]
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with p hp
  rw [join_right (le_of_lt hp),join_right (le_of_lt hp)]

variable [FiniteDimensional ℝ F]

theorem KnownSide.paste (h : KnownSide P f r a V Ω)
    (ha : a < 0) (hb : 0 < b) (hv : 0 < V) (hΩ : IsOpen Ω)
    (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g)
    (he : Wave.LocalSolution P (slab b V Ω) g)
    (hc : ∀ q ∈ longLeg V Ω, Canonical (P.metric (q,g q)))
    (ht : ∀ q ∈ slab b V Ω, q ∈ axes → g q = r q) :
    Pasting P f g a b V Ω := by
  have hm := fun {x} (hx : x ∈ Ω) => h.local_match ha hb hv hΩ hr hg he hc ht hx
  have hh (p) (hp : p ∈ collar a b V Ω) :
      ContDiffAt ℝ ∞ (join f g) p ∧ (p,join f g p) ∈ P.domain ∧ P.op (join f g) p = 0 ∧
        (p.1 ≤ 0 → ∀ n, iteratedFDeriv ℝ n (join f g) p = iteratedFDeriv ℝ n f p) ∧
        (0 ≤ p.1 → ∀ n, iteratedFDeriv ℝ n (join f g) p = iteratedFDeriv ℝ n g p) := by
    obtain ⟨L,hL,u,hu,hu'⟩ := hm hp.2.2
    have hs : p ∈ collar a b V L := ⟨hp.1,hp.2.1,hL⟩
    have hx (ht' : p.1 ≤ 0) :=
      hu' p ⟨⟨hp.1.1.le,ht'⟩,Ioo_subset_Icc_self hp.2.1,hL⟩
    have hj := join_congr g hx
    have hi := smooth_join hu
    obtain ⟨hs',hl,hr'⟩ := hu.pasted_jets hs
    refine ⟨hs'.congr_of_eventuallyEq hj.symm,?_,?_,?_,?_⟩
    · rw [← hj.eq_of_nhds]
      exact hi.domain p hs
    · rw [← P.op_congr hj]
      exact hi.equation p hs
    · intro hy n
      rw [← (hj.iteratedFDeriv ℝ n).eq_of_nhds,hl hy,((hx hy).iteratedFDeriv ℝ n).eq_of_nhds]
    intro hy n
    rw [← (hj.iteratedFDeriv ℝ n).eq_of_nhds,hr' hy]
  refine ⟨⟨fun p hp => (hh p hp).1,fun p hp => (hh p hp).2.1,
    fun p hp => (hh p hp).2.2.1⟩,?_,fun p hp => (hh p hp).2.2.2.1,
    fun p hp => (hh p hp).2.2.2.2⟩
  intro p hp n
  obtain ⟨L,hL,u,hu,hu'⟩ := hm hp.2.2
  have hi : p.1 ∈ Icc a 0 := by
    rw [show p.1 = 0 from hp.1]
    exact right_mem_Icc.mpr ha.le
  have hs := hu' p ⟨hi,hp.2.1,hL⟩
  rw [← (hs.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hu.full_leg_jets ⟨hp.1,hp.2.1,hL⟩ n

/-- Existence of a continuation in one chart. The solution on the
outgoing side also retains the prescribed full first jet on both axes. -/
theorem KnownSide.develop {Z : Set Slice} (h : KnownSide P f r a V Ω)
    (ha : a < 0) (hV : 0 < V) (hΩ : IsOpen Ω) (hk : IsCompact K) (hsub : Ω ⊆ K)
    (hr : ContDiff ℝ ∞ r) (ho : IsOpen Z) (hi : P.Initial r Z)
    (hl : longLeg V K ⊆ Z) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ g, Pasting P f g a b V Ω ∧ ContDiff ℝ ∞ g ∧
      ∀ q ∈ slab b V Ω, q ∈ axes → g q = r q ∧ fderiv ℝ g q = fderiv ℝ r q := by
  filter_upwards [P.goursat hr hV ho hi hk hl,self_mem_nhdsWithin] with b hb hb'
  obtain ⟨g,hg,hg'⟩ := hb
  have hh (q) (hq : q ∈ slab b V Ω) := hg' q ⟨hq.1,hq.2.1,hsub hq.2.2⟩
  refine ⟨g,h.paste ha hb' hV hΩ hr hg
    ⟨fun _ _ => hg.contDiffAt,fun q hq => (hh q hq).1,fun q hq => (hh q hq).2.1⟩
    ?_ (fun q hq hx => ((hh q hq).2.2 hx).1),hg,fun q hq => (hh q hq).2.2⟩
  intro p hp
  have h₀ : p.1 = 0 := hp.1
  have hs : p ∈ slab b V Ω := ⟨by rw [h₀]; exact left_mem_Icc.mpr (le_of_lt hb'),hp.2⟩
  rw [((hh p hs).2.2 (Or.inl h₀)).1]
  exact (hi _ (hl ⟨hp.1,hp.2.1,hsub hp.2.2⟩) (Or.inl h₀)).2.1

end NullPenrose.Characteristic.Goursat.Crossing
