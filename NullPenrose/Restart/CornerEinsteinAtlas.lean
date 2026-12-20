module

public import NullPenrose.Restart.CornerDevelopment

/-!
# A common electrovacuum development on a finite angular atlas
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

variable {X ι : Type} [TopologicalSpace X] [T2Space X] [Finite ι]
  {C : AngularCover X ι} {B : ι → GaugeData} {ν U V V' : ℝ}
  {f u : ι → Slice → Value} {A : ι → ι → Slice → Value →L[ℝ] Value}
  {Z : ι → Set Slice}

/-- The coordinate solutions on all compact cores obey the geometric
equations and agree on their intersections. -/
structure Development (C : AngularCover X ι) (B : ι → GaugeData) (ν : ℝ)
    (f u : ι → Slice → Value) (A : ι → ι → Slice → Value →L[ℝ] Value)
    (U V : ℝ) : Prop where
  reduced : C.Patches (fun i => formula (B i) ν) f u U V
  overlap : C.Consistent u A U V
  physical : ∀ i, ∀ p ∈ slab U V (C.common i i), Solved (B i) ν (f i) (u i) p

omit [Finite ι] in
theorem electrovacuum_on_core (hU : 0 < U) (hV : 0 < V') (ht : V' < V)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ho : ∀ i, IsOpen (Z i)) (hi : ∀ i, Initial (B i) ν (f i) (Z i))
    (hk : ∀ i, IsCompact (closure (C.angle i).target))
    (ha : ∀ i, longLeg V (closure (C.angle i).target) ⊆ Z i)
    (h : C.Patches (fun i => formula (B i) ν) f u U V)
    (i : ι) : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ p ∈ slab d V' (C.common i i),
      Solved (B i) ν (f i) (u i) p := by
  have hc : C.common i i ⊆ (C.angle i).target :=
    fun _ hp => (C.common_subset i i hp).1
  obtain ⟨a,ha₀,ha₁⟩ := longLeg_tube (Q := fun p => p ∈ Z i) (hk i)
    (fun p hp => (ho i).mem_nhds (ha i hp))
  have hr (p) (hp : p ∈ slab (min U a) V (C.angle i).target) :
      GaugeWave.ReducedField (metric (u i)) (exterior (potential (u i))) ν
        ((B i).C (metric (u i))) ((B i).Υ (metric (u i)) (potential (u i))) p := by
    have hz := ha₁ p (shrink_slab (min_le_right _ _) le_rfl subset_closure hp)
    have hx := shrink_slab (min_le_left _ _) le_rfl Subset.rfl hp
    exact reduced (hf i) (hi i) (h.smooth i) hz
      ((h.solves i).domain p hx) ((h.solves i).equation p hx) (h.initial i p hx)
  filter_upwards [GaugeWave.compact (lt_min hU ha₀) hV ht (C.common_compact i i)
    (C.angle i).open_target hc hr,Ioo_mem_nhdsGT hU] with d hd hh
  exact fun p hp => ⟨hd p hp,h.initial i p (shrink_slab hh.2.le ht.le hc hp)⟩

theorem atlas (hU : 0 < U) (hV : 0 < V') (ht : V' < V)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ho : ∀ i, IsOpen (Z i)) (hi : ∀ i, Initial (B i) ν (f i) (Z i))
    (hk : ∀ i, IsCompact (closure (C.angle i).target))
    (ha : ∀ i, longLeg V (closure (C.angle i).target) ⊆ Z i)
    (hc : C.Covariant (fun i => formula (B i) ν) A U V)
    (hax : ∀ i j, ∀ q ∈ slab U V (C.overlap i j), q ∈ axes →
      f i q = transfer (C.change i j) (A i j) (f j) q) :
    ∃ d ∈ Ioo 0 U, ∃ u, Development C B ν f u A d V' := by
  obtain ⟨W,hw,hw'⟩ := exists_between ht
  obtain ⟨ε,hε,u,h,he⟩ := C.goursat hU (hV.trans hw) hw' hf ho (fun i => (hi i).1) hk ha hc hax
  have hs := eventually_all.mpr (electrovacuum_on_core hε.1 hV hw hf ho hi hk
    (fun i => (Set.prod_mono Subset.rfl (Set.prod_mono (Icc_subset_Icc_right hw'.le)
      Subset.rfl)).trans (ha i)) h)
  obtain ⟨d,hd,hd'⟩ := (hs.and (Ioo_mem_nhdsGT hε.1)).exists
  refine ⟨d,⟨hd'.1,hd'.2.trans hε.2⟩,u,h.restrict hd'.2.le hw.le,?_,hd⟩
  exact fun i j => (he i j).mono (shrink_slab hd'.2.le hw.le Subset.rfl)

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
