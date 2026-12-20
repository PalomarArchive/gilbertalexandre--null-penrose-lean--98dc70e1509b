module

public import NullPenrose.Characteristic.QuasilinearUpperLegs

/-!
# Upper normalization of the geometric initial data
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.TransverseFamily Chart.Einstein Chart.Stereo Matrix
open Leg (Parameters)
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat Event)
open scoped Matrix.Norms.Operator

variable {ν W H : ℝ} {I : Set ℝ} {w : Bool → Slice → Value}
    {L R : Bool → LegJet Spacetime} {i j : Bool} {x : Plane} {q : Slice}
    {z : Parameters} {p : Spacetime} {s t : ℝ}

open Quasilinear.Wave
variable {d : ℝ}
variable {K : Set ℝ} {f : Bool → Slice → Value}
variable {c : ℝ}
open GaugeData.Leg
variable {g g' : Spacetime → Mat} {a : Spacetime → Spacetime}
    {O : Set ℝ} {D : Set Plane} {u v : Index}

theorem pull_component (F a : Spacetime → Spacetime) (p : Spacetime) (k : Index) :
    Rechart.pullOne F a p k = (jacMat F p *ᵥ Pi.single k 1) ⬝ᵥ a (F p) := by
  rw [mulVec_single_one,Rechart.pullOne_apply]
  rfl

namespace Collar

variable (h : Collar ν W H d c I K w f L R)
include h

theorem represents (i : Bool) (z : Parameters) (hz : z.1 ∈ interior K)
    (hx : z.2 ∈ angularWindow) : Represents (chart L R i ∘ toChart) .u (L i) z := by
  rw [show chart L R i ∘ toChart = coords L R i from funext (eval_chart _ _ _)]
  exact h.short.long h.old i (h.subset (interior_subset hz)) (window_disk (subset_closure hx))

theorem tangent (i : Bool) (hp : p ∈ LegStrip 1 0 (interior K) angularWindow) :
    adaptedPotential f i p 0 = 0 := by
  have he := hp.1
  rw [adaptedPotential,Axial.tangent _ he _ (by decide)]
  obtain ⟨z,hz,hx,rfl⟩ := long_point hp
  have hz' := h.subset (interior_subset hz)
  have hr := h.short.long h.old (z := z) i hz' (window_disk (subset_closure hx))
  rw [(h.long_ready (z := z) i hz hx).potential.eq_of_nhds,pull_component]
  change (matrix (coords L R i) .u z *ᵥ Pi.single Face.u.t 1) ⬝ᵥ
    potential (w i) (change (coords L R i) (toChart (Face.u.includeLeg z))) = 0
  rw [hr.generator,hr.eval]
  exact h.old.potential _ _ hz'

theorem zero_potential (i : Bool) (hp : p ∈ LegStrip 1 0 (interior K) angularWindow)
    (ha : potential (w i) (chart L R i p) = 0) : adaptedPotential f i p = 0 := by
  ext k
  by_cases hk : k = 1
  · rw [hk,h.ext.normal]; rfl
  rw [adaptedPotential,Axial.tangent _ hp.1 _ hk]
  obtain ⟨z,hz,hx,rfl⟩ := long_point hp
  rw [(h.long_ready (z := z) i hz hx).potential.eq_of_nhds,pull_component,ha,dotProduct_zero]
  rfl

theorem changes (i j : Bool) (hp : p ∈ LegStrip 1 0 (interior K) angularWindow)
    (ha : p ∈ Global.domain i j)
    (hp' : Φ i j p ∈ LegStrip 1 0 (interior K) angularWindow) :
    Φ i j ∘ chart L R i =ᶠ[𝓝 p] chart L R j ∘ Φ i j := by
  obtain ⟨z,hz,hx,rfl⟩ := long_point hp
  have hy := hp'.2.2
  rw [change_mk,from_to] at hy
  have hh := h.subset (interior_subset hz)
  exact h.short.transform_germ h.old ((Global.domain_mk _ _ _).mp ha)
    (h.short.patch_long i hh (window_disk (subset_closure hx)))
    (h.short.patch_long (z := (cover.change i j (0,z)).2) j hh (window_disk (subset_closure hy)))

theorem regular (i : Bool) (hp : p ∈ LegStrip 1 0 (interior K) angularWindow) :
    ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (chart L R i) z := by
  obtain ⟨z,hz,hx,rfl⟩ := long_point hp
  have ht := fromChart.continuous.tendsto (toChart (0,z))
  rw [from_to] at ht
  have hh := h.short.patch_long (z := z) i (h.subset (interior_subset hz))
    (window_disk (subset_closure hx))
  filter_upwards [ht.eventually ((h.short.patch_open h.old i).eventually_mem hh)] with y hy
  have hh' := h.short.chart_smooth h.old hy
  rwa [to_from] at hh'

theorem incoming {a : ℝ} (ha : a < 0) (ha' : Icc a 0 ⊆ Ioo (-c) c) :
    GaugeExtension.Incoming (adaptedMetric f) (adaptedPotential f) a (interior K)
      angularWindow := by
  apply h.ext.incoming ha
  intro i p hp
  have hm : closure (interior K) ⊆ K := closure_minimal interior_subset h.compact.isClosed
  exact (h.incoming_point i (p := p)
    ⟨⟨ha' hp.1,hp.1.2⟩,hm hp.2.1,hp.2.2⟩).2.nonsingular

theorem normalized : ∃ a, Normalized w L ν a (interior K) (Ioo (-c) c) angularWindow
    (adaptedMetric f) (adaptedPotential f) (chart L R) := by
  obtain ⟨a,hc,ha⟩ := exists_between (neg_lt_zero.mpr h.positive)
  have hh : Icc a 0 ⊆ Ioo (-c) c := Icc_subset_Ioo hc h.positive
  refine ⟨a,h.long_patch,h.long_positive,fun i _ hp => h.tangent i hp,
    h.ext.natural _ _ _,h.incoming ha hh,?_,h.upper,hh,h.represents,?_,?_,?_,?_,
    fun i _ hp => h.zero_potential i hp,fun i j _ hp => h.changes i j hp,
    fun i _ hp => h.regular i hp⟩
  · intro i p hp
    exact h.incoming_point i ⟨⟨hh hp.1,hp.1.2⟩,interior_subset hp.2.1,subset_closure hp.2.2⟩
  all_goals
    intro i p hp
    obtain ⟨z,hz,hx,rfl⟩ := long_point hp
    have hr := h.long_ready (z := z) i hz hx
  · exact hr.chart_smooth
  · exact hr.chart_unit
  · exact hr.metric
  · exact hr.maxwell h.old h.ext

end Collar

theorem Window.normalize (h : Window ν W H I w L) {V : ℝ} (hV : 0 < V) (hI : Icc 0 V ⊆ I) :
    ∃ a O J D G A χ, Icc 0 V ⊆ O ∧ O ⊆ I ∧ Normalized w L ν a O J D G A χ := by
  obtain ⟨K,hk,h₀,hK⟩ := exists_compact_between isCompact_Icc h.opened hI
  obtain ⟨R,d,f,c,hc⟩ := h.collar hk hK (h₀ (left_mem_Icc.mpr hV.le))
  obtain ⟨a,ha⟩ := hc.normalized
  exact ⟨a,_,_,_,_,_,_,h₀,interior_subset.trans hK,ha⟩

/-- Project an extension to vacuum while preserving its metric and the
prescribed germ on the long leg. -/
def vacuum (f : Bool → Slice → Value) (i : Bool) (q : Slice) : Value := ((f i q).1,0)

theorem vacuum_packed (J : Mat) (y : Value) :
    ((packed J y).1,(0 : Coord)) = packed J (y.1,0) := by
  apply value_ext
  · intro i j
    change metricL (packed J y) i j = metricL (packed J (y.1,0)) i j
    rw [metric_packed,metric_packed]
    rfl
  intro i
  change (0:Coord) i = (potentialL (packed J (y.1,0))) i
  rw [potential_packed,potentialL_apply,mulVec_zero]

theorem Extension.vacuum (hf : Extension w f L R K) (hz : ∀ i q, (w i q).2 = 0) :
    Extension w (Upper.vacuum f) L R K := by
  refine ⟨fun i => (hf.smooth i).fst.prodMk contDiff_const,?_,?_⟩
  · intro i j q ha
    rw [Upper.vacuum,hf.coherent i j q ha,transfer,action,vacuum_packed]
    rfl
  intro i q hq
  filter_upwards [hf.agrees i q hq] with z h
  rw [Upper.vacuum,h,raw,vacuum_packed,← hz i (fromChart (coords L R i z))]

theorem adapted_vacuum (f : Bool → Slice → Value) : adaptedPotential (vacuum f) = 0 := by
  have he (i : Bool) : potential (vacuum f i) = 0 := rfl
  funext i p k
  simp [adaptedPotential,Axial.potential,Axial.scalar,Axial.integrand,he,RadialChart.pd]

theorem Window.normalize_zero (h : Window ν W H I w L) {V : ℝ} (hV : 0 < V)
    (hI : Icc 0 V ⊆ I) (hz : ∀ i q, (w i q).2 = 0) :
    ∃ a O J D G χ, Icc 0 V ⊆ O ∧ O ⊆ I ∧ Normalized w L ν a O J D G 0 χ := by
  obtain ⟨K,hk,h₀,hK⟩ := exists_compact_between isCompact_Icc h.opened hI
  obtain ⟨R,d,hs⟩ := h.short
  obtain ⟨f,hf⟩ := hs.extension h hK hk
  obtain ⟨c,hc,hcd,hr⟩ := (hf.vacuum hz).collar hs h hK hk
  have hh : Collar ν W H d c I K w (vacuum f) L R :=
    ⟨h,hs,hf.vacuum hz,hk,hK,h₀ (left_mem_Icc.mpr hV.le),hc,hcd,hr⟩
  obtain ⟨a,ha⟩ := hh.normalized
  rw [adapted_vacuum] at ha
  exact ⟨a,_,_,_,_,_,h₀,interior_subset.trans hK,ha⟩

end NullPenrose.Characteristic.Goursat.Crossing.Upper
