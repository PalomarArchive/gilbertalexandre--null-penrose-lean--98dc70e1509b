module

public import NullPenrose.Restart.CornerStereoTangential

/-!
# Covariant source extension on finite strips

The given target fields need be nonsingular only on the chosen leg.
Extend each local source pair smoothly, then use a common cutoff in the
fixed null parameter. This retains all overlap identities on that leg.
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

abbrev MetricFamily := Bool → Spacetime → Mat
abbrev PotentialFamily := Bool → Spacetime → Spacetime

def LegStrip (u v : Index) (O : Set ℝ) (D : Set Plane) : Set Spacetime :=
  {p | p u = 0 ∧ p v ∈ O ∧ (fromChart p).2.2 ∈ D}

variable {O K : Set ℝ} {D W : Set Plane} {G : MetricFamily} {A : PotentialFamily}

theorem strip_closed (u v : Index) (hO : IsClosed O) (hD : IsClosed D) :
    IsClosed (LegStrip u v O D) :=
  (isClosed_eq (continuous_apply u) continuous_const).inter
    ((hO.preimage (continuous_apply v)).inter
      (hD.preimage fromChart.continuous.snd.snd))

theorem strip_mono (u v : Index) (h : K ⊆ O) (hw : W ⊆ D) :
    LegStrip u v K W ⊆ LegStrip u v O D :=
  fun _ hp => ⟨hp.1,h hp.2.1,hw hp.2.2⟩

theorem Axes.strip_change (hx : Axes u v) (h : p ∈ domain i j) (hu : p u = 0)
    (ht : p v ∈ O) (hD : (cover.angle j).target ⊆ D) : Φ i j p ∈ LegStrip u v O D :=
  ⟨(hx.param _ _ _).trans hu, by rwa [hx.flip.param],hD (maps_domain h).1⟩

/-- Smooth target fields representing the prescribed first jet on one
leg. The null block and affine conditions are restricted to the strip. -/
structure LegPatch (u v : Index) (O : Set ℝ) (D : Set Plane) (G : MetricFamily) (A : PotentialFamily) : Prop where
  axes : Axes u v
  opened : IsOpen O
  window : IsOpen D
  covers : ∀ i, closure (cover.angle i).target ⊆ D
  metric : ∀ i, matrixSmooth (G i)
  symmetric : ∀ i p, (G i p).IsSymm
  potential : ∀ i, ContDiff ℝ ∞ (A i)
  block : ∀ i, ∀ p ∈ LegStrip u v O D, NullBlock u v (G i p)
  affine : ∀ i, ∀ p ∈ LegStrip u v O D, pdM (G i) p u v v = 0

def Natural (u v : Index) (O : Set ℝ) (G : MetricFamily) (A : PotentialFamily) : Prop :=
  ∀ i j, ∀ p ∈ domain i j, p u = 0 → p v ∈ O →
    G i =ᶠ[𝓝 p] pullMetric (Φ i j) (G j) ∧
    A i =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) (A j)

/-- On the initial hypersurface only the fields and the usual transverse
targets have to transform. -/
def Traces (u v : Index) (O : Set ℝ) (G : MetricFamily) (A : PotentialFamily) : Prop :=
  ∀ i j, ∀ p ∈ domain i j, p u = 0 → p v ∈ O →
    G i p = pullMetric (Φ i j) (G j) p ∧
    A i p = Rechart.pullOne (Φ i j) (A j) p ∧
    TransverseData u v i j (G i) (G j) (A i) (A j) p

namespace LegPatch

variable (L : LegPatch u v O D G A)
include L

theorem regular (hp : p ∈ LegStrip u v O D) : Gauge.Regular (G i) p :=
  Gauge.regular_at (fun r s => (L.metric i r s).contDiffAt)
    (Eventually.of_forall (L.symmetric i)) (L.block i p hp).unit

theorem change_at (hn : Natural u v O G A) (h : p ∈ domain i j) (hu : p u = 0)
    (ht : p v ∈ O) :
    (assigned (G i) (A i) p).1 =
      Rechart.pullOne (Φ i j) (fun q => (assigned (G j) (A j) q).1) p ∧
    (assigned (G i) (A i) p).2 = (assigned (G j) (A j) (Φ i j p)).2 := by
  have he := hn i j p h hu ht
  exact assigned_change h
    ⟨(smooth h).of_le (by simp),L.regular ⟨hu,ht,L.covers i (subset_closure h.1)⟩,
      L.regular (L.axes.strip_change h hu ht (subset_closure.trans (L.covers j))),he.1⟩
    (L.potential i).contDiffAt (L.potential j).contDiffAt he.2

theorem through (hp : p ∈ LegStrip u v O D) : Through u (LegStrip u v O D) p := by
  intro r hr
  apply uniqueDiffWithinAt_of_mem_nhds
  have hc := (hasDerivAt_update p r (p r)).continuousAt.tendsto
  rw [Function.update_eq_self] at hc
  have hv := ((continuous_apply v).continuousAt.tendsto.comp hc).eventually
    (L.opened.eventually_mem hp.2.1)
  have hw := (fromChart.continuous.snd.snd.continuousAt.tendsto.comp hc).eventually
    (L.window.eventually_mem hp.2.2)
  filter_upwards [hv,hw] with t ht hz
  exact ⟨by rw [Function.update_of_ne hr.symm,hp.1],ht,hz⟩

theorem jet (i : Bool) (hp : p ∈ LegStrip u v O D) :
    BlockJet u v (G i p) (pdM (G i) p) :=
  blockJet (L.metric i) (L.symmetric i) (L.block i) hp (L.through hp)

theorem prescribe {S : Stereo.Sources} (hp : p ∈ LegStrip u v O D)
    (he : (S.h i p,S.ψ i p) = assigned (G i) (A i) p) :
    Prescription u v (S.data i) (G i) (A i) p :=
  (L.axes.prescription rfl (L.jet i hp) (L.affine i p hp)).mpr he

theorem traces (hn : Natural u v O G A) : Traces u v O G A := by
  intro i j p h hu ht
  have he := hn i j p h hu ht
  have hp : p ∈ LegStrip u v O D := ⟨hu,ht,L.covers i (subset_closure h.1)⟩
  have hp' := L.axes.strip_change h hu ht (subset_closure.trans (L.covers j))
  exact ⟨he.1.self_of_nhds,he.2.self_of_nhds,
    TransverseData.of_germ L.axes h (L.metric i) (L.metric j)
      (L.block i _ hp) (L.block j _ hp') he.1 he.2⟩

theorem change_trace (hn : Traces u v O G A) (h : p ∈ domain i j) (hu : p u = 0)
    (ht : p v ∈ O) :
    (assigned (G i) (A i) p).1 =
      Rechart.pullOne (Φ i j) (fun q => (assigned (G j) (A j) q).1) p ∧
    (assigned (G i) (A i) p).2 = (assigned (G j) (A j) (Φ i j p)).2 := by
  have hp : p ∈ LegStrip u v O D := ⟨hu,ht,L.covers i (subset_closure h.1)⟩
  have hp' := L.axes.strip_change h hu ht (subset_closure.trans (L.covers j))
  have he : OnPlane u i j (G i) (G j) (A i) (A j) p := by
    filter_upwards [(domain_open i j).eventually_mem h,
      (continuous_apply v).continuousAt.eventually (L.opened.eventually_mem ht)] with q hq ht'
    intro hu'
    have h' := hn i j q hq hu' ht'
    exact ⟨h'.1,h'.2.1⟩
  exact (hn i j p h hu ht).2.2.assigned_change he L.axes h hu
    (L.metric i) (L.metric j) (L.potential i) (L.potential j)
    (L.jet i hp) (L.jet j hp') (L.affine i p hp) (L.affine j _ hp')

theorem extension (hn : Traces u v O G A) (hk : IsClosed K) (hko : K ⊆ O)
    (hw : IsClosed W) (hwd : W ⊆ D) (ht : ∀ i, (cover.angle i).target ⊆ W) :
    ∃ S : LegSources u, ∀ i, ∀ p ∈ LegStrip u v K W,
      (S.h i p,S.ψ i p) = assigned (G i) (A i) p := by
  obtain ⟨U,hU,hku,huo⟩ := normal_exists_closure_subset hk L.opened hko
  obtain ⟨χ,hχ,_,hc,h₁⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hk hku
  choose f hf he using fun i : Bool =>
    source_extension bare (L.metric i) (L.potential i) (strip_closed u v isClosed_closure hw)
      (fun z hz => (L.block i z (strip_mono u v huo hwd hz)).unit)
  have hval (i) (z) (hz : z ∈ LegStrip u v (closure U) W) :
      f i z = assigned (G i) (A i) z := by
    rw [assigned_values]
    exact he i hz
  let H := fun (i : Bool) (z : Spacetime) => χ (z v) • (f i z).1
  let Ψ := fun (i : Bool) (z : Spacetime) => χ (z v) * (f i z).2
  have hχ' : ContDiff ℝ ∞ (fun z : Spacetime => χ (z v)) :=
    hχ.comp (contDiff_apply ℝ (fun _ => ℝ) v)
  have change₁ (i j : Bool) (z : Spacetime) (hz : z ∈ domain i j) (hu : z u = 0) :
      H i z = Rechart.pullOne (Φ i j) (H j) z ∧ Ψ i z = Ψ j (Φ i j z) := by
    simp only [H,Ψ,Rechart.pullOne,Matrix.mulVec_smul,L.axes.flip.param]
    by_cases hc' : χ (z v) = 0
    · simp [hc']
    have hzv : z v ∈ closure U :=
      subset_closure (hc ▸ (show z v ∈ Function.support χ from hc'))
    rw [hval i z ⟨hu,hzv,ht i hz.1⟩,hval j _ (L.axes.strip_change hz hu hzv (ht j))]
    have hr := L.change_trace hn hz hu (huo hzv)
    exact ⟨congrArg (χ (z v) • ·) hr.1,congrArg (χ (z v) * ·) hr.2⟩
  refine ⟨⟨H,Ψ,fun i => hχ'.smul (hf i).fst,fun i => hχ'.mul (hf i).snd,
    fun i j z hz hu => (change₁ i j z hz hu).1,
    fun i j z hz hu => (change₁ i j z hz hu).2⟩,?_⟩
  intro i z hz
  change (H i z, Ψ i z) = _
  have hz' : z ∈ LegStrip u v (closure U) W :=
    ⟨hz.1,subset_closure (hku hz.2.1),hz.2.2⟩
  simp only [H,Ψ,(h₁ _).mp hz.2.1,one_smul,one_mul,hval i z hz']

end LegPatch

end NullPenrose.Characteristic.Goursat.Chart.Stereo
