module

public import NullPenrose.Restart.CornerLegGauge
public import NullPenrose.Restart.CornerStereoPair

/-!
# Two covariant optical targets determine a common reduced initial jet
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



/-- A compatible reduced initial jet on both charts and both optical strips. -/
structure Prepared (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (ν U V : ℝ) (S : Sources) (f : Bool → Slice → Value) (W : Bool → Set Slice) :
    Prop where
  opened : ∀ i, IsOpen (W i)
  contains : ∀ i, slab U V (closure (Stereo.cover.angle i).target) ⊆ W i
  solved : ∀ i, SolvedPair (S.data i) ν (paired L R i) (f i) (W i)
  initial : ∀ i, Initial (S.data i) ν (f i) (W i)
  changes : ∀ i j, ∀ q ∈ slab U V (Stereo.cover.overlap i j), q ∈ axes →
    f i q = transfer (Stereo.cover.change i j) (action i j) (f j) q

theorem prepare (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T) (hm : Compatible D G H A T)
    (eL : DataEquations 1 0 ν O D G A) (eR : DataEquations 0 1 ν P D H T)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hV : 0 ≤ V) (hO : Icc 0 V ⊆ O) (hU : 0 ≤ U) (hP : Icc 0 U ⊆ P) :
    ∃ S f W, Prepared L R ν U V S f W := by
  obtain ⟨S,Z,ho,_,hc,ht⟩ := stereo_pair L R pL pR hL hR hm eL eR hV hO hU hP
  choose W f hw hf he using fun i =>
    (ht i).prepare hU hV (target_compact i) ho (hc i)

  refine ⟨S,f,W,fun i => (hw i).opened,fun i => (hw i).cover,hf,he,?_⟩
  apply axis_transfer L R hL hR hO hP
  intro i q hq
  have hi := (hw i).cover (shrink_slab le_rfl le_rfl subset_closure hq)
  exact ⟨fun hu => ((hf i).axis .u q hi hu).value,
    fun hv => ((hf i).axis .v q hi hv).value⟩

/-- Components on overlapping stereographic neighborhoods. The physical
field equations hold on every core including both closed initial faces.
The opposite face fixes the entire first derivative at the corner. -/
structure Realized (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (ν d V : ℝ) (S : Sources) (f w : Bool → Slice → Value) : Prop where
  physical : Development cover S.data ν f w action d V
  fixed : ∀ i, ∀ q ∈ slab d V (cover.common i i), ∀ (s : Face), toChart q s.n = 0 →
    SolvedJet (S.data i) ν s (paired L R i s) (w i) q

variable {L : LegPatch 1 0 O D G A} {R : LegPatch 0 1 P D H T}
    {f w : Bool → Slice → Value} {S : Sources} {W : Bool → Set Slice} {d : ℝ}

theorem Prepared.realized (h : Prepared L R ν U V S f W) (hd : d ≤ U) (hv : V' ≤ V)
    (he : Development cover S.data ν f w action d V') :
    Realized L R ν d V' S f w := by
  refine ⟨he,?_⟩
  intro i q hq s hs
  have ht : q.2.2 ∈ (cover.angle i).target := (cover.common_subset i i hq.2.2).1
  have hc : q ∈ W i := h.contains i (shrink_slab hd hv
    (show cover.common i i ⊆ closure (cover.angle i).target from
      fun _ hy => subset_closure (cover.common_subset i i hy).1) hq)
  have ha : q ∈ axes := by
    cases s
    · exact .inl hs
    exact .inr hs
  have hg := (h.solved i).axis s _ hc hs
  obtain ⟨hh,hf⟩ := (he.physical i q hq).2 ha
  have hj : first (w i) q = first (f i) q := by
    funext r
    rw [first,first,Transverse.D,Transverse.D,hf]
  exact ⟨hh.trans hg.value,
    hg.fixed.transfer (h.solved i).smooth (he.reduced.smooth i) hh hj,
    (he.reduced.solves i).equation q ⟨hq.1,hq.2.1,ht⟩⟩

theorem Prepared.solve (h : Prepared L R ν U V S f W) (hU : 0 < U)
    (hV : 0 < V') (ht : V' < V) :
    ∃ d ∈ Ioo 0 U, ∃ w, Realized L R ν d V' S f w := by
  have hk (i) : longLeg V (closure (cover.angle i).target) ⊆ W i := by
    apply Set.Subset.trans _ (h.contains i)
    exact Set.prod_mono (singleton_subset_iff.mpr (left_mem_Icc.mpr hU.le)) Subset.rfl
  obtain ⟨d,hd,w,hw⟩ := atlas hU hV ht (fun i => (h.solved i).smooth) h.opened h.initial
    target_compact hk (S.equation_covariant ν U V) h.changes
  exact ⟨d,hd,w,h.realized hd.2.le ht.le hw⟩

/-- Einstein–Maxwell development of two regular intersecting characteristic
legs. All input equations are unreduced optical and Maxwell constraints. -/
theorem was_realized (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T) (hm : Compatible D G H A T)
    (eL : DataEquations 1 0 ν O D G A) (eR : DataEquations 0 1 ν P D H T)
    (pL : ScreenPositive 1 0 O D G) (pR : ScreenPositive 0 1 P D H)
    (hV : 0 < V') (ht : V' < V) (hO : Icc 0 V ⊆ O)
    (hU : 0 < U) (hP : Icc 0 U ⊆ P) :
    ∃ d ∈ Ioo 0 U, ∃ S f w, Realized L R ν d V' S f w := by
  obtain ⟨S,f,W,h⟩ := prepare L R hL hR hm eL eR pL pR (hV.trans ht).le hO hU.le hP
  obtain ⟨d,hd,w,hw⟩ := h.solve hU hV ht
  exact ⟨d,hd,S,f,w,hw⟩

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
