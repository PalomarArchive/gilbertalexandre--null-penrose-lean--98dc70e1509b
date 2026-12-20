module

public import NullPenrose.Restart.CornerCrossExtension

/-!
# Two-sided developments in the unrestricted stereographic coordinates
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

namespace Global

open Crossing (patch)
open NullPenrose.Curvature

variable {w : Bool → Slice → Value}

theorem term_strip (hc : ConsistentStrip cover w action b d V)
    (hu : q.1 ∈ Ioo b d) (hv : q.2.1 ∈ Ioo 0 V)
    (hi : point i q.2.2 ∈ core i) (j : Bool) :
    term w i j q = weight j (point i q.2.2) • w i q := by
  unfold term
  by_cases hj : point i q.2.2 ∈ tsupport (weight j)
  · have hh : q.2.2 ∈ cover.common i j :=
      ⟨point i q.2.2,⟨hi,interior_subset (weight_support j hj)⟩,angular_point i q.2.2⟩
    rw [hc i j (show q ∈ strip b d V (cover.common i j) from ⟨Ioo_subset_Icc_self hu,Ioo_subset_Icc_self hv,hh⟩)]
  rw [image_eq_zero_of_notMem_tsupport hj,zero_smul,zero_smul]

theorem globalField_strip_core (hc : ConsistentStrip cover w action b d V)
    (hu : q.1 ∈ Ioo b d) (hv : q.2.1 ∈ Ioo 0 V)
    (hi : point i q.2.2 ∈ core i) :
    globalField w i q = w i q := by
  rw [globalField,Pi.add_apply,term_strip hc hu hv hi,term_strip hc hu hv hi,
    ← add_smul,weight_sum,one_smul]

theorem globalField_strip (hc : ConsistentStrip cover w action b d V)
    (hu : q.1 ∈ Ioo b d) (hv : q.2.1 ∈ Ioo 0 V)
    (hi : point i q.2.2 ∈ core j) :
    globalField w i q = transfer (cover.change i j) (action i j) (w j) q := by
  have hx : q.2.2 ∈ overlap i j := (core_inside j hi).1
  have hy : point j (cover.change i j q).2.2 ∈ core j := by rwa [same hx]
  rw [globalField_change w hx,transfer,transfer,globalField_strip_core (q := cover.change i j q) hc hu hv hy]


theorem globalField_germ (hc : ConsistentStrip cover w action b d V)
    (hu : q.1 ∈ Ioo b d) (hv : q.2.1 ∈ Ioo 0 V)
    (hi : point i q.2.2 ∈ interior (core j)) :
    globalField w i =ᶠ[𝓝 q] transfer (cover.change i j) (action i j) (w j) := by
  have hq : q ∈ collar b d V (region i j) := ⟨hu,hv,hi⟩
  filter_upwards [(Crossing.collar_open (region_open i j)).eventually_mem hq] with p hp
  exact globalField_strip hc hp.1 hp.2.1 (interior_subset hp.2.2)

theorem geometric_pull {u v : Slice → Value} (hp : q.2.2 ∈ overlap i j)
    (he : u =ᶠ[𝓝 q] transfer (cover.change i j) (action i j) v)
    (hv : ContDiffAt ℝ ∞ v (cover.change i j q)) (h : Physical ν v (cover.change i j q)) :
    ContDiffAt ℝ ∞ u q ∧ Physical ν u q := by
  have hu := (transferred_smooth hp hv).congr_of_eventuallyEq he
  have hy : ∀ᶠ p in 𝓝 (toChart q),
      u (fromChart p) = transfer (cover.change i j) (action i j) v (fromChart p) := by
    exact fromChart.continuous.continuousAt.eventually (by rw [from_to];exact he)
  have hm : metric u =ᶠ[𝓝 (toChart q)] pullMetric (Φ i j) (metric v) := by
    rw [← metric_transfer]
    exact hy.mono fun _ hz => congrArg metricL hz
  have ha : potential u =ᶠ[𝓝 (toChart q)] Rechart.pullOne (Φ i j) (potential v) := by
    rw [← potential_transfer]
    exact hy.mono fun _ hz => congrArg potentialL hz

  have h₁ := h.equations.nonsingular
  have h₂ := transferred_unit hp h₁
  rw [metric_transfer,← hm.eq_of_nhds] at h₂
  have hs (f : Slice → Value) (z : Spacetime) : (metric f z)ᵀ = metric f z := metric_symm _
  have hc : Rechart.Change (Φ i j) (metric u) (metric v) (toChart q) := by
    refine ⟨(smooth ((domain_mk _ _ _).mpr hp)).of_le (by simp),
      Gauge.regular_at (metric_smooth_at hu) (Eventually.of_forall (hs _)) h₂,?_,hm⟩
    rw [change_mk]
    exact Gauge.regular_at (metric_smooth_at hv) (Eventually.of_forall (hs _)) h₁
  refine ⟨hu,hc.lorentzian ?_,hc.physical (potential_smooth_at hu) ?_ ha ?_⟩
  · rw [change_mk]; exact h.signature
  · rw [change_mk]; exact potential_smooth_at hv
  rw [change_mk]; exact h.equations

theorem globalField_twoSided (h : TwoSided cover S.data ν f g action b d V)
    (i : Bool) (hq : q ∈ collar b d V univ) :
    ContDiffAt ℝ ∞ (globalField (patch f g) i) q ∧
      Physical ν (globalField (patch f g) i) q := by
  obtain ⟨j,hj⟩ := core_covers (point i q.2.2)
  have ht : (cover.change i j q).2.2 ∈ cover.common j j :=
    change_common (interior_subset hj)
  have hp := h.physical j (cover.change i j q) ⟨hq.1,hq.2.1,ht⟩
  exact geometric_pull (region_subset hj)
    (globalField_germ h.joined.overlap hq.1 hq.2.1 hj)
    ((h.joined.chart j).solves.smooth (cover.change i j q) ⟨hq.1,hq.2.1,(cover.common_subset j j ht).1⟩)
    ⟨hp.signature,hp.physical⟩

theorem globalField_left (h : TwoSided cover S.data ν L.fields g action b d V')
    (hin : GaugeExtension.Incoming G A a O D)
    (hab : a ≤ b) (hd : 0 < d) (ho : Icc 0 V' ⊆ O)
    (i : Bool) (hq : q ∈ collar b 0 V' D) :
    globalField (patch L.fields g) i q = L.fields i q := by
  obtain ⟨j,hj⟩ := core_covers (point i q.2.2)
  have hx : point i q.2.2 ∈ core j := interior_subset hj
  have ht : q.1 ∈ Ioo b d := ⟨hq.1.1,hq.1.2.trans hd⟩
  rw [globalField_strip h.joined.overlap ht hq.2.1 hx,transfer,patch,
    Crossing.join_left (show (cover.change i j q).1 < 0 from hq.1.2)]
  have hp : toChart q ∈ GaugeExtension.box (Ioo a 0) O D :=
    ⟨⟨hab.trans_lt hq.1.1,hq.1.2⟩,ho (Ioo_subset_Icc_self hq.2.1),by rw [from_to]; exact hq.2.2⟩
  have hm := hin.natural i j _ hp (by rw [GaugeExtension.angleAt,from_to];exact core_inside j hx)
  change transfer (cover.change i j) (action i j) (L.fields j) q = _
  symm
  apply transfer_values
  · rw [metric_transfer,LegPatch.fields,LegPatch.fields,metric_encode,metric_encode]
    exact hm.1
  rw [potential_transfer,LegPatch.fields,LegPatch.fields,potential_encode,potential_encode]
  exact hm.2

end Global

/-- A two-sided electrovacuum neighborhood on the full stereographic atlas.
The solution agrees on the known side and to every order on the null sheet. -/
structure Collared (L : LegPatch 1 0 O D G A)
    (ν b d V : ℝ) (w : Bool → Slice → Value) : Prop where
  negative : b < 0
  positive : 0 < d
  smooth : ∀ i, ∀ q ∈ collar b d V univ, ContDiffAt ℝ ∞ (w i) q
  coherent : Global.Coherent w
  physical : ∀ i, ∀ q ∈ collar b d V univ, Global.Physical ν (w i) q
  agrees : ∀ i, EqOn (w i) (L.fields i) (collar b 0 V D)
  jets : ∀ i, ∀ q ∈ collar b d V D, q.1 = 0 → ∀ n,
    iteratedFDeriv ℝ n (w i) q = iteratedFDeriv ℝ n (L.fields i) q

theorem all_jets {v w : Slice → Value} (ho : IsOpen D)
    (hw : ContDiffAt ℝ ∞ w q) (hv : ContDiffAt ℝ ∞ v q)
    (he : EqOn w v (collar b 0 V D))
    (hq : q ∈ collar b d V D) (hu : q.1 = 0) (n : ℕ) :
    iteratedFDeriv ℝ n w q = iteratedFDeriv ℝ n v q := by
  let c : ℝ → Slice := fun t => (t,q.2)
  have hc : Tendsto c (𝓝[<] (0:ℝ)) (𝓝 q) := by
    have ht := (continuous_id.prodMk (continuous_const (y := q.2))).continuousAt
      (x := (0:ℝ))
    have hh : c 0 = q := by rw [show (0:ℝ) = q.1 from hu.symm]
    exact hh ▸ (show Tendsto c (𝓝[<] (0:ℝ)) (𝓝 (c 0)) from ht.continuousWithinAt)

  apply tendsto_nhds_unique_of_eventuallyEq
    ((hw.continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp hc)
    ((hv.continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp hc)
  have hb : b < 0 := hq.1.1.trans_eq hu
  filter_upwards [Ioo_mem_nhdsLT hb] with t ht
  have hh : w =ᶠ[𝓝 (c t)] v :=
    ((Crossing.collar_open ho).eventually_mem
      (show c t ∈ collar b 0 V D from ⟨ht,hq.2⟩)).mono (fun _ hz => he hz)
  exact (hh.iteratedFDeriv ℝ n).eq_of_nhds

theorem collared (h : TwoSided cover S.data ν L.fields g action b d V')
    (hin : GaugeExtension.Incoming G A a O D) (hab : a ≤ b) (hb : b < 0) (hd : 0 < d)
    (ho : Icc 0 V' ⊆ O) :
    Collared L ν b d V' (Global.globalField (Crossing.patch L.fields g)) := by
  have he (i) : EqOn (Global.globalField (Crossing.patch L.fields g) i)
      (L.fields i) (collar b 0 V' D) := fun _ hq => Global.globalField_left h hin hab hd ho i hq
  refine ⟨hb,hd,fun i _ hq => (Global.globalField_twoSided h i hq).1,
    Global.globalField_coherent _,fun i _ hq => (Global.globalField_twoSided h i hq).2,
    he,?_⟩
  intro i q hq hu
  exact all_jets L.window (Global.globalField_twoSided h i (q := q)
    ⟨hq.1,hq.2.1,mem_univ _⟩).1 (L.fields_smooth i).contDiffAt (he i) hq hu

namespace Collared

variable {w : Bool → Slice → Value} (h : Collared L ν b d V w)
include h

theorem value (i : Bool) (hq : q ∈ collar b d V D) (hu : q.1 = 0) :
    w i q = L.fields i q := by
  rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (m := fun _ => 0) (f := w i) (x := q),
    h.jets i q hq hu,iteratedFDeriv_zero_apply]

theorem first_eq (i : Bool) (hq : q ∈ collar b d V D) (hu : q.1 = 0) :
    first (w i) q = first (L.fields i) q := by
  funext k
  have ht := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := w i) (x := q) (fun _ => axis k)
  rw [h.jets i q hq hu,iteratedFDeriv_one_apply] at ht
  exact ht.symm

theorem match_jet (i : Bool) (hq : q ∈ collar b d V D) (hu : q.1 = 0) :
    Match (G i) (metric (w i)) (A i) (potential (w i)) (toChart q) := by
  have hs := h.smooth i q ⟨hq.1,hq.2.1,mem_univ _⟩
  suffices he : Match (metric (L.fields i)) (metric (w i)) (potential (L.fields i))
      (potential (w i)) (toChart q) by
    rwa [LegPatch.fields,metric_encode,potential_encode] at he
  have hf := L.fields_smooth i
  simp only [Match,metric_first_at hs,metric_first hf,potential_first_at hs,
    potential_first hf,h.first_eq i hq hu,metric,potential,from_to,h.value i hq hu,and_self]

theorem electromagnetic (i : Bool) (hq : q ∈ collar b d V D) (hu : q.1 = 0) :
    exterior (potential (w i)) (toChart q) = exterior (A i) (toChart q) := by
  rw [exterior_eq,exterior_eq,(h.match_jet i hq hu).2.2.2]

end Collared

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
