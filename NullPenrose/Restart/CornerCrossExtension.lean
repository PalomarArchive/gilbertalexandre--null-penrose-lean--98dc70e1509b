module

public import NullPenrose.Restart.CornerRevised
public import NullPenrose.Restart.ExtensionPastEquations
public import NullPenrose.Characteristic.QuasilinearStereoAssigned

/-!
# Incoming characteristic data from smooth geometric fields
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

open GaugeData.Leg (Constraints EinsteinResidual)

theorem constraints_of_physical {g : Spacetime → Mat} {α : Spacetime → Spacetime}
    (h : Gauge.Regular g p) (hp : EinsteinMaxwellAt g (exterior α) ν p) (u v : Index) :
    Constraints u v g α ν p := by
  have he := (GaugeWave.einstein_iff h).mp hp.einstein
  have hz (r s : Index) : EinsteinResidual g α ν p r s = 0 := by
    rw [EinsteinResidual,he,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  exact ⟨hz _ _,fun _ _ => hz _ _,GaugeData.Leg.trace_zero (fun _ _ _ _ => hz _ _),
    congrFun hp.electric v⟩

theorem incoming_consistent {K : Set Plane} (hin : GaugeExtension.Incoming G A a O D)
    (L : LegPatch 1 0 O K G A) (ho : Icc 0 V ⊆ O) :
    ConsistentStrip cover L.fields action a 0 V := by
  intro i j q hq
  let c := fun t : ℝ => (t,q.2.1,q.2.2)
  have hc : Continuous c := by fun_prop
  let w := transfer (cover.change i j) (action i j) (L.fields j)
  have hx := cover.common_subset i j hq.2.2
  have hw : Continuous (w ∘ c) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (transferred_smooth (q := c t) hx
      (L.fields_smooth j).contDiffAt).continuousAt.comp hc.continuousAt
  have he : Icc a 0 ⊆ {t | L.fields i (c t) = w (c t)} := by
    rw [← closure_Ioo hin.negative.ne]
    refine closure_minimal (fun t ht => ?_)
      (isClosed_eq ((L.fields_smooth i).continuous.comp hc) hw)

    have hp : toChart (c t) ∈ GaugeExtension.box (Ioo a 0) O D :=
      ⟨ht,ho hq.2.1,by rw [from_to];exact hin.covers i (subset_closure hx.1)⟩
    have hm := hin.natural i j _ hp (by rw [GaugeExtension.angleAt,from_to];exact hx.2)
    apply transfer_values
    · rw [show w = transfer _ _ _ from rfl,metric_transfer,LegPatch.fields,LegPatch.fields,
        metric_encode,metric_encode]
      exact hm.1
    rw [show w = transfer _ _ _ from rfl,potential_transfer,LegPatch.fields,LegPatch.fields,
      potential_encode,potential_encode]
    exact hm.2
  exact he hq.1

theorem incoming_equations (hin : GaugeExtension.Incoming G A a O D)
    (hE : ∀ i, ∀ p ∈ GaugeExtension.box (Icc a 0) O D,
      Lorentzian (G i p) ∧ EinsteinMaxwellAt (G i) (exterior (A i)) ν p)
    (ht : ∀ i, ∀ p ∈ LegStrip 1 0 O D, A i p 0 = 0) :
    DataEquations 1 0 ν O D G A := by
  intro i p hp
  have hh : p ∈ GaugeExtension.box (Icc a 0) O D :=
    ⟨by rw [hp.1];exact right_mem_Icc.mpr hin.negative.le,hp.2⟩
  exact ⟨constraints_of_physical (hin.regular i hh) (hE i p hh).2 _ _,ht i _ hp⟩

variable {K : Set Plane}

theorem restrictLong (L : LegPatch 1 0 O D G A) (hK : IsOpen K)
    (hc : ∀ i, closure (cover.angle i).target ⊆ K) (hk : K ⊆ D) :
    LegPatch 1 0 O K G A :=
  ⟨L.axes,L.opened,hK,hc,L.metric,L.symmetric,L.potential,
    fun i _ hp => L.block i _ (strip_mono _ _ Subset.rfl hk hp),
    fun i _ hp => L.affine i _ (strip_mono _ _ Subset.rfl hk hp)⟩

theorem agreed_short (L : LegPatch 1 0 O K G A) (hr : Continuation.Strip ν P K H T)
    (hm : Continuation.Agrees P K G A H T)
    (hb : Icc b 0 ⊆ P) : ShortMatch b K G H A T := by
  have hx : LegStrip 0 1 (Icc b 0) K ⊆ Continuation.strip (P ∩ Iic 0) K :=
    fun _ hp => ⟨hp.1,⟨hb hp.2.1,hp.2.1.2⟩,hp.2.2⟩
  have hh := fun i p hp => hm.first hr.window L.metric hr.patch.metric L.potential
    hr.patch.potential i (p := p) (hx hp)
  exact ⟨fun i p hp => (hh i p hp).1.symm,fun i p hp => (hh i p hp).2.2.1.symm,
    fun i _ hp => (hm.gauge hr.window L.metric hr.patch.metric L.potential
      hr.patch.potential i (hx hp)).symm⟩

theorem agreed_corner (L : LegPatch 1 0 O K G A) (ho : 0 ∈ O)
    (hr : Continuation.Strip ν P K H T) (hm : Continuation.Agrees P K G A H T) :
    Compatible K G H A T := by
  have hc (p : Spacetime) (hv : p 0 = 0) (hu : p 1 = 0)
      (hx : (fromChart p).2.2 ∈ K) : p ∈ Continuation.strip (P ∩ Iic 0) K :=
    ⟨hv,by rw [hu];exact ⟨hr.zero,le_rfl⟩,hx⟩
  have hh := fun i p hv hu hx => hm.first hr.window L.metric hr.patch.metric L.potential
    hr.patch.potential i (hc p hv hu hx)
  intro i p hv hu hx
  obtain ⟨eg,em,_,ea⟩ := hh i p hv hu hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [fromChart.continuous.snd.snd.continuousAt.eventually
      (L.window.eventually_mem hx)] with q hq
    intro h₁ h₀
    exact ⟨(hh i q h₀ h₁ hq).1,(hh i q h₀ h₁ hq).2.2.1⟩
  · rw [GaugeData.Leg.expansion,GaugeData.Leg.expansion,eg,em,trace_swap]
  · rw [GaugeData.Leg.expansion,GaugeData.Leg.expansion,eg,em,trace_swap]
  · intro k _
    constructor
    · rw [em]
      exact (hr.patch.jet i (Continuation.past_subset (hc p hv hu hx))).along_u _ (by decide) k
    rw [← em]
    exact (L.jet i ⟨hu,by rw [hv];exact ho,hx⟩).along_u _ (by decide) k
  · rw [GaugeData.Leg.electric,GaugeData.Leg.electric,ea,neg_sub]
  rw [GaugeData.Leg.electric,ea]

theorem incoming_geometric (L : LegPatch 1 0 O K G A) (hr : Continuation.Strip ν P K H T)
    (hin : GaugeExtension.Incoming G A a O D) (hK : K ⊆ D)
    (hE : ∀ i, ∀ p ∈ GaugeExtension.box (Icc a 0) O D,
      Lorentzian (G i p) ∧ EinsteinMaxwellAt (G i) (exterior (A i)) ν p)
    (hm : Continuation.Agrees P K G A H T) (hab : a ≤ b) (hb : b < 0)
    (hb' : Icc b 0 ⊆ P) (hv : 0 < V) (ho : Icc 0 V ⊆ O) :
    ∃ S, Incoming L hr.patch ν b V S := by
  obtain ⟨S,hs⟩ := hin.assignment
  have hsub : Icc b 0 ⊆ Icc a 0 := Icc_subset_Icc_left hab
  refine ⟨S,hb,hv,ho,hb',agreed_short L hr hm hb',?_,?_,
    fun i p hp ht hx => hs i p ⟨hsub hp,ht,hK hx⟩⟩
  · intro i q hq
    have hh := hE i (toChart q)
      ⟨hsub hq.1,ho hq.2.1,by rw [from_to]; exact hin.covers i hq.2.2⟩
    constructor
    · rw [LegPatch.fields,metric_encode];exact hh.1
    rw [LegPatch.fields,metric_encode,potential_encode]; exact hh.2
  exact fun i j => (incoming_consistent hin L ho i j).mono (prod_mono hsub Subset.rfl)

/-- Crossing from a transverse characteristic extension. In particular
the gauge assignment and the transport systems require no extra data
from the old solution beyond its geometric smooth fields. -/
theorem cross_extension (L : LegPatch 1 0 O D G A)
    (hn : Natural 1 0 O G A) (hp : ScreenPositive 1 0 O D G)
    (ht : ∀ i, ∀ p ∈ LegStrip 1 0 O D, A i p 0 = 0)
    (hin : GaugeExtension.Incoming G A a O D)
    (hE : ∀ i, ∀ p ∈ GaugeExtension.box (Icc a 0) O D,
      Lorentzian (G i p) ∧ EinsteinMaxwellAt (G i) (exterior (A i)) ν p)
    (hK : K ⊆ D) (hr : Continuation.Strip ν P K H T)
    (he : DataEquations 0 1 ν P K H T) (hm : Continuation.Agrees P K G A H T)
    (hv : 0 < V') (hv' : V' < V) (ho : Icc 0 V ⊆ O) :
    ∃ b ∈ Ioo a 0, ∃ d > 0, ∃ S : Sources, ∃ w,
      TwoSided cover S.data ν L.fields w action b d V' := by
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
  have eL : DataEquations 1 0 ν O K G A := fun i p hq =>
    incoming_equations hin hE ht i p (strip_mono 1 0 Subset.rfl hK hq)
  have pL : ScreenPositive 1 0 O K G := fun i p hq =>
    hp i p (strip_mono 1 0 Subset.rfl hK hq)
  obtain ⟨c,hh,e,he',B,f,w,_,hw⟩ := hs.cross (L'.traces hn)
    (hr.patch.traces hr.natural) hc eL he pL hr.positive hd hP hv hv'
  exact ⟨c,⟨hb₀.trans_lt hh.1,hh.2⟩,e,he'.1,S.revise_short B,w,hw⟩

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
