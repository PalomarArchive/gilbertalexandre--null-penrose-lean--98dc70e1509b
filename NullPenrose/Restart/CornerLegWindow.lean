module

public import NullPenrose.Restart.CornerLegPair

/-!
# A common open strip for the two characteristic transport systems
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

namespace Einstein

open scoped Matrix.Norms.Operator

open Leg (Parameters)
open Stereo (axisSection)
open Mixed (center)

variable {Z W : Set Slice} {U V : ℝ} {K : Set Plane}

structure Window (W Z : Set Slice) (U V : ℝ) (K : Set Plane) : Prop where
  opened : IsOpen W
  subset : W ⊆ Z
  cover : slab U V K ⊆ W
  star : ∀ (s : Face) z, s.includeLeg z ∈ W → ∀ t ∈ uIcc 0 z.1,
    s.includeLeg (t,z.2) ∈ W
  compact : ∀ s : Face, ∃ L, IsCompact L ∧ MapsTo s.includeLeg L Z ∧
    ∀ z, s.includeLeg z ∈ W → z ∈ L

theorem larger_interval {T : ℝ} (ht : 0 ≤ T) {I : Set ℝ} (hi : IsOpen I)
    (hs : Icc 0 T ⊆ I) :
    ∃ a b, Icc 0 T ⊆ Ioo a b ∧ Icc a b ⊆ I := by
  obtain ⟨l,r,hr,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hi.mem_nhds (hs (left_mem_Icc.mpr ht)))
  obtain ⟨l',r',hr',he'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hi.mem_nhds (hs (right_mem_Icc.mpr ht)))
  obtain ⟨a,ha,h₁⟩ := exists_between hr.1
  obtain ⟨b,hb,h₂⟩ := exists_between hr'.2
  refine ⟨a,b,Icc_subset_Ioo h₁ hb,?_⟩
  intro t ht'
  rcases lt_or_ge t 0 with h|h
  · exact he ⟨ha.trans_le ht'.1,h.trans hr.2⟩
  rcases le_or_gt t T with h'|h'
  · exact hs ⟨h,h'⟩
  exact he' ⟨hr'.1.trans h',ht'.2.trans_lt h₂⟩

theorem window (hu : 0 ≤ U) (hv : 0 ≤ V) (hk : IsCompact K)
    (ho : IsOpen Z) (hs : slab U V K ⊆ Z) : ∃ W, Window W Z U V K := by
  obtain ⟨I,N,hI,hN,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_Icc
    (isCompact_Icc.prod hk) ho hs
  obtain ⟨J,A,hJ,hA,h₄,h₅,h₆⟩ := generalized_tube_lemma isCompact_Icc hk hN h₂
  obtain ⟨a,b,hl,hb⟩ := larger_interval hu hI h₁
  obtain ⟨c,d,hr,hd⟩ := larger_interval hv hJ h₄
  obtain ⟨D,hD,hk',hD'⟩ := exists_compact_between hk hA h₅
  have h₀ := hl (left_mem_Icc.mpr hu)
  have h₀' := hr (left_mem_Icc.mpr hv)
  refine ⟨Ioo a b ×ˢ Ioo c d ×ˢ interior D,
    isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_interior),?_,
    Set.prod_mono hl (Set.prod_mono hr hk'),?_,?_⟩
  · exact fun _ hp => h₃ ⟨hb (Ioo_subset_Icc_self hp.1),
      h₆ ⟨hd (Ioo_subset_Icc_self hp.2.1),hD' (interior_subset hp.2.2)⟩⟩
  · rintro s ⟨t,x⟩ hq v hv'
    cases s
    · exact ⟨h₀,ordConnected_Ioo.uIcc_subset h₀' hq.2.1 hv',hq.2.2⟩
    exact ⟨ordConnected_Ioo.uIcc_subset h₀ hq.1 hv',h₀',hq.2.2⟩
  intro s
  cases s
  · exact ⟨Icc c d ×ˢ D,isCompact_Icc.prod hD,
      fun _ hp => h₃ ⟨hb (Ioo_subset_Icc_self h₀),h₆ ⟨hd hp.1,hD' hp.2⟩⟩,
      fun _ hp => ⟨Ioo_subset_Icc_self hp.2.1,interior_subset hp.2.2⟩⟩
  exact ⟨Icc a b ×ˢ D,isCompact_Icc.prod hD,
    fun _ hp => h₃ ⟨hb hp.1,h₆ ⟨hd (Ioo_subset_Icc_self h₀'),hD' hp.2⟩⟩,
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1,interior_subset hp.2.2⟩⟩

variable {s : Face} {z : Parameters} {q : Coord} {p : Slice}

theorem face_point (hs : toChart p s.n = 0) : s.includeLeg (s.forget p) = p := by
  rcases p with ⟨u,v,x⟩
  cases s
  · change u = 0 at hs
    rw [hs];rfl
  change v = 0 at hs
  rw [hs];rfl

theorem axis_point (hs : q s.n = 0) :
    ∃ z : Parameters, toChart (s.includeLeg z) = q := by
  refine ⟨s.forget (fromChart q),?_⟩
  rw [face_point (by rw [to_from];exact hs),to_from]

theorem axis_update (s : Face) (z : Parameters) (t : ℝ) :
    update (toChart (s.includeLeg z)) s.t t = toChart (s.includeLeg (t,z.2)) := by
  funext i
  by_cases hi : i = s.t
  · rw [hi,update_self]
    cases s <;> rfl
  rw [update_of_ne hi]
  cases s <;> fin_cases i <;> first | rfl | exact (hi rfl).elim

theorem along_axis (s : Face) (z : Parameters) :
    toChart (s.includeLeg z) s.t = z.1 := by cases s <;> rfl

theorem axis_intro (s : Face) (hz : s.includeLeg z ∈ W) :
    toChart (s.includeLeg z) ∈ axisSection s.n W :=
  ⟨at_face _ _,by rw [from_to];exact hz⟩

theorem Window.update (h : Window W Z U V K) (s : Face)
    (hq : q ∈ axisSection s.n W) (t : ℝ) (ht : t ∈ uIcc 0 (q s.t)) :
    Function.update q s.t t ∈ axisSection s.n W := by
  obtain ⟨z,rfl⟩ := axis_point hq.1
  rw [axis_update]
  rw [along_axis] at ht
  have hz := hq.2
  rw [from_to] at hz
  exact axis_intro s (h.star s z hz t ht)

theorem Window.center (h : Window W Z U V K) (s : Face) (hz : s.includeLeg z ∈ W) :
    Mixed.center z.2 ∈ W := by
  rw [← at_center s]
  exact h.star s z hz _ left_mem_uIcc

variable {B : GaugeData} {ν : ℝ} {F₀ : Face → Slice → Value} {g : Slice → Value}

structure SolvedPair (B : GaugeData) (ν : ℝ) (F₀ : Face → Slice → Value)
    (g : Slice → Value) (W : Set Slice) : Prop where
  smooth : ContDiff ℝ ∞ g
  axis : ∀ (s : Face) p, p ∈ W → toChart p s.n = 0 → SolvedJet B ν s (F₀ s) g p

theorem Targets.solved (h : Targets B ν F₀ Z) (hw : Window W Z U V K) :
    ∃ g, SolvedPair B ν F₀ g W := by
  choose L hc hi hl using hw.compact
  obtain ⟨g,hg,hg'⟩ := h.solve_both hc hi hw.opened hw.subset hl
    (fun s _ hz => hw.center s hz)
  refine ⟨g,hg,?_⟩
  intro s p hp he
  have hh := face_point he
  have ht := hg' s (s.forget p) (hh.symm ▸ hp)
  rwa [hh] at ht

theorem SolvedPair.point (h : SolvedPair B ν F₀ g W) (s : Face)
    (hq : q ∈ axisSection s.n W) : Fixed s (F₀ s) g (fromChart q) :=
  (h.axis s _ hq.2 (by rw [to_from]; exact hq.1)).fixed

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
