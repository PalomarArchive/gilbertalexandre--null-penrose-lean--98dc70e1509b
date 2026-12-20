module

public import NullPenrose.Restart.CornerVacuumCross
public import NullPenrose.Restart.ExtensionVacuum

/-!
# The vacuum continuation with no electromagnetic field on either side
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

namespace Vacuum

open Global
open Crossing (patch)

theorem transfer_zero {w : Slice → Value} (i j : Bool) (q : Slice)
    (h : (w (cover.change i j q)).2 = 0) :
    (transfer (cover.change i j) (action i j) w q).2 = 0 := by
  change potentialL (packed _ (w (cover.change i j q))) = 0
  rw [potential_packed,potentialL_apply,h,Matrix.mulVec_zero]

theorem angular_zero (h : cover.Consistent g action U V)
    (hz : ∀ i, ∀ q ∈ slab U V (cover.common i i), (g i q).2 = 0)
    (i : Bool) (hu : q.1 ∈ Icc 0 U) (hv : q.2.1 ∈ Icc 0 V) :
    (globalField g i q).2 = 0 := by
  obtain ⟨j,hj⟩ := core_covers (point i q.2.2)
  rw [globalField_from_core h hu hv (interior_subset hj)]
  exact transfer_zero i j q (hz j _ ⟨hu,hv,change_common (interior_subset hj)⟩)

theorem joined_zero {L : LegPatch 1 0 O D G 0}
    (h : TwoSided cover S.data ν L.fields g action b d V)
    (hz : ∀ i, ∀ q ∈ slab d V (cover.common i i), (g i q).2 = 0)
    (i : Bool) (hq : q ∈ collar b d V univ) :
    (globalField (patch L.fields g) i q).2 = 0 := by
  obtain ⟨j,hj⟩ := core_covers (point i q.2.2)
  rw [globalField_strip h.joined.overlap hq.1 hq.2.1 (interior_subset hj)]
  apply transfer_zero
  rw [patch]
  rcases lt_or_ge q.1 0 with hl|hr
  · rw [Crossing.join_left (q := cover.change i j q) hl]
    rfl
  rw [Crossing.join_right (q := cover.change i j q) hr]
  exact hz j _ ⟨⟨hr,hq.1.2.le⟩,Ioo_subset_Icc_self hq.2.1,
    change_common (interior_subset hj)⟩

theorem cross_geometric (L : LegPatch 1 0 O D G 0)
    (hn : Natural 1 0 O G 0) (hp : ScreenPositive 1 0 O D G)
    (hin : GaugeExtension.Incoming G 0 a O D)
    (hE : ∀ i, ∀ p ∈ GaugeExtension.box (Icc a 0) O D,
      Lorentzian (G i p) ∧ EinsteinMaxwellAt (G i) (exterior 0) ν p)
    {J : Set ℝ} (hU : GaugeExtension.UpperFields ν J D G 0)
    (hv : 0 < V') (hv' : V' < V) (ho : Icc 0 V ⊆ O) :
    ∃ b ∈ Ioo a 0, ∃ d > 0, ∃ w, Collared L ν b d V' w ∧
      ∀ i, ∀ q ∈ collar b d V' univ, (w i q).2 = 0 := by
  obtain ⟨P,K,H,_,hK,hr,he,hm⟩ := Continuation.extend_zero hU
  have L' := restrictLong L hr.patch.window hr.patch.covers hK
  obtain ⟨l,r,h₀,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hr.patch.opened.mem_nhds hr.zero)
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hin.negative h₀.1)
  obtain ⟨d,hd,hd'⟩ := exists_between h₀.2
  have hb₀ := (le_max_left _ _).trans hb.le
  have hP : Icc 0 d ⊆ P := (Icc_subset_Ioo h₀.1 hd').trans hi
  have hb₁ : Icc b 0 ⊆ P := (Icc_subset_Ioo ((le_max_right _ _).trans_lt hb) h₀.2).trans hi

  obtain ⟨S,hs⟩ := incoming_geometric L' hr hin hK hE hm hb₀ hb' hb₁ (hv.trans hv') ho
  have hc := agreed_corner L' (ho (left_mem_Icc.mpr (hv.trans hv').le)) hr hm
  have eL : DataEquations 1 0 ν O K G 0 := fun i p hq =>
    incoming_equations hin hE (fun _ _ _ => rfl) i p (strip_mono 1 0 Subset.rfl hK hq)
  have pL : ScreenPositive 1 0 O K G := fun i p hq =>
    hp i p (strip_mono 1 0 Subset.rfl hK hq)
  obtain ⟨c,hh,e,he',B,w,hw,hz⟩ := cross hs (L'.traces hn)
    (hr.patch.traces hr.natural) hc eL he pL hr.positive hd hP hv hv'
  have ha := hb₀.trans_lt hh.1
  exact ⟨c,⟨ha,hh.2⟩,e,he'.1,_,collared (L := L) hw hin ha.le hh.2 he'.1
    ((Icc_subset_Icc_right hv'.le).trans ho),fun i _ hq => joined_zero (L := L) hw hz i hq⟩


end Vacuum

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff
open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open scoped Matrix.Norms.Operator

variable {ν W H a b d V V' : ℝ} {O J I : Set ℝ} {D : Set Plane}
    {G : MetricFamily} {A : PotentialFamily} {χ : Bool → Spacetime → Spacetime}
    {w : Bool → Slice → Value} {L : Bool → LegJet Spacetime}

theorem Normalized.cross_zero (h : Normalized w L ν a O J D G 0 χ)
    (hv : 0 < V') (hv' : V' < V) (ho : Icc 0 V ⊆ O) :
    ∃ b ∈ Ioo a 0, ∃ d > 0, ∃ y, Collared h.long ν b d V' y ∧
      ∀ i, ∀ q ∈ collar b d V' univ, (y i q).2 = 0 :=
  Vacuum.cross_geometric h.long h.natural h.positive h.incoming h.equations h.upper
    hv hv' ho

end

end NullPenrose.Characteristic.Goursat.Crossing.Upper
