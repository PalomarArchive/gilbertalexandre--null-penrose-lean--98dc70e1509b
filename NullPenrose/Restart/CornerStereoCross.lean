module

public import NullPenrose.Restart.CornerStereoStrip

/-!
# A pair of gauge sources on a common neighborhood

Two independent target jets determine (E3) simultaneously in both
stereographic charts. Only tangential overlap identities and the transverse
targets are needed. The gauge sources work on an open set containing
the prescribed compact null intervals and the angular chart closures.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


open GaugeData.Leg
open Finset

variable {u v : Index} {g g' : Spacetime → Mat} {a a' : Spacetime → Spacetime}

variable {O P K J : Set ℝ} {D W : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}

def Compatible (D : Set Plane) (G H : MetricFamily) (A T : PotentialFamily) : Prop :=
  ∀ i (p : Spacetime), p 0 = 0 → p 1 = 0 → (fromChart p).2.2 ∈ D →
    CornerData 1 0 (G i) (H i) (A i) (T i) p

theorem corner_project (p : Spacetime) : (fromChart (corner p)).2.2 = (fromChart p).2.2 := by
  funext k
  fin_cases k <;> rfl

theorem compatible_assignments (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hO : 0 ∈ O) (hP : 0 ∈ P) (hm : Compatible D G H A T) (i : Bool)
    (hp : (fromChart p).2.2 ∈ D) :
    assigned (G i) (A i) (corner p) = assigned (H i) (T i) (corner p) := by
  have hw : (fromChart (corner p)).2.2 ∈ D := by rwa [corner_project]
  have hl : corner p ∈ LegStrip 1 0 O D := ⟨rfl,hO,hw⟩
  have hr : corner p ∈ LegStrip 0 1 P D := ⟨rfl,hP,hw⟩
  exact ((hm i (corner p) rfl rfl hw).toMatch rfl rfl).assigned_eq L.axes
    (L.jet i hl) (R.jet i hr) (L.affine i _ hl) (R.affine i _ hr)

/-- One pair of gauge sources with the prescribed values on both legs.
The uniformly chosen angular window need only contain the two targets. -/
theorem prescribe_cross (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T)
    (hm : Compatible D G H A T)
    (hk : IsClosed K) (hko : K ⊆ O) (hk₀ : 0 ∈ K)
    (hj : IsClosed J) (hjp : J ⊆ P) (hj₀ : 0 ∈ J)
    (hw : IsClosed W) (hwd : W ⊆ D) (ht : ∀ i, (cover.angle i).target ⊆ W) :
    ∃ S : Stereo.Sources,
      (∀ i, ∀ p ∈ LegStrip 1 0 K W, Prescription 1 0 (S.data i) (G i) (A i) p) ∧
      (∀ i, ∀ p ∈ LegStrip 0 1 J W, Prescription 0 1 (S.data i) (H i) (T i) p) := by
  obtain ⟨S,hS⟩ := L.extension hL hk hko hw hwd ht
  obtain ⟨U,hU⟩ := R.extension hR hj hjp hw hwd ht
  refine ⟨Stereo.Sources.from_legs S U,?_,?_⟩
  · intro i p hp
    apply L.prescribe (strip_mono 1 0 hko hwd hp)
    have hc : (fromChart (corner p)).2.2 ∈ W := by rw [corner_project]; exact hp.2.2
    have he : (S.h i (corner p),S.ψ i (corner p)) = (U.h i (corner p),U.ψ i (corner p)) := by
      rw [hS i _ ⟨rfl,hk₀,hc⟩,hU i _ ⟨rfl,hj₀,hc⟩]
      exact compatible_assignments L R (hko hk₀) (hjp hj₀) hm i (hwd hp.2.2)
    exact (Prod.ext (extend_long (congrArg Prod.fst he) hp.1)
      (extend_long (congrArg Prod.snd he) hp.1)).trans (hS i p hp)
  · intro i p hp
    apply R.prescribe (strip_mono 0 1 hjp hwd hp)
    exact (Prod.ext (extend_short _ _ hp.1) (extend_short _ _ hp.1)).trans (hU i p hp)

/-- A common open neighborhood of the angular closures and both prescribed
compact null intervals. The two target fields may differ away from the corner. -/
theorem prescribe_around (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D H T)
    (hL : Traces 1 0 O G A) (hR : Traces 0 1 P H T)
    (hm : Compatible D G H A T)
    (hk : IsClosed K) (hko : K ⊆ O) (hk₀ : 0 ∈ K)
    (hj : IsClosed J) (hjp : J ⊆ P) (hj₀ : 0 ∈ J) :
    ∃ (S : Stereo.Sources) (Z : Set Slice), IsOpen Z ∧ Z ⊆ P ×ˢ O ×ˢ D ∧
      (∀ i, J ×ˢ K ×ˢ closure (cover.angle i).target ⊆ Z) ∧
      (∀ i, ∀ q ∈ Z, q.1 = 0 → Prescription 1 0 (S.data i) (G i) (A i) (toChart q)) ∧
      (∀ i, ∀ q ∈ Z, q.2.1 = 0 → Prescription 0 1 (S.data i) (H i) (T i) (toChart q)) := by
  obtain ⟨M,hM,hkm,hmo⟩ := normal_exists_closure_subset hk L.opened hko
  obtain ⟨N,hN,hjn,hnp⟩ := normal_exists_closure_subset hj R.opened hjp
  obtain ⟨W,hW,htw,hwd⟩ := normal_exists_closure_subset isClosed_closure L.window (L.covers true)
  have htw' (i : Bool) : closure (cover.angle i).target ⊆ W := htw
  obtain ⟨S,hS,hT⟩ := prescribe_cross L R hL hR hm
    isClosed_closure hmo (subset_closure (hkm hk₀))
    isClosed_closure hnp (subset_closure (hjn hj₀))
    isClosed_closure hwd (fun i => subset_closure.trans ((htw' i).trans subset_closure))
  refine ⟨S,N ×ˢ M ×ˢ W,hN.prod (hM.prod hW),?_,?_,?_,?_⟩
  · exact Set.prod_mono (subset_closure.trans hnp)
      (Set.prod_mono (subset_closure.trans hmo) (subset_closure.trans hwd))
  · exact fun i => Set.prod_mono hjn (Set.prod_mono hkm (htw' i))
  · intro i q hq hu
    apply hS
    refine ⟨hu,subset_closure hq.2.1,?_⟩
    rw [from_to]
    exact subset_closure hq.2.2
  · intro i q hq hv
    apply hT
    refine ⟨hv,subset_closure hq.1,?_⟩
    rw [from_to]
    exact subset_closure hq.2.2

/-- For a single smooth pair of target fields the two compatibility
conditions on the mixed metric derivatives follow from the two null blocks. -/
theorem compatible_joint (L : LegPatch 1 0 O D G A) (R : LegPatch 0 1 P D G A)
    (hO : 0 ∈ O) (hP : 0 ∈ P) : Compatible D G G A A := by
  intro i p hv hu hD
  have hl : p ∈ LegStrip 1 0 O D := ⟨hu,hv ▸ hO,hD⟩
  have hr : p ∈ LegStrip 0 1 P D := ⟨hv,hu ▸ hP,hD⟩
  refine ⟨Eventually.of_forall (fun _ _ _ => ⟨rfl,rfl⟩),?_,?_,?_,?_,rfl⟩
  · rw [expansion,expansion,trace_swap (1:Index) 0]
  · rw [expansion,expansion,trace_swap (1:Index) 0]
  · intro r _
    exact ⟨(R.jet i hr).along_u _ (by decide) r,(L.jet i hl).along_u _ (by decide) r⟩
  · rw [electric,electric,neg_sub]

end NullPenrose.Characteristic.Goursat.Chart.Stereo
