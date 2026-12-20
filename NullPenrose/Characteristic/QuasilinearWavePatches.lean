module

public import NullPenrose.Characteristic.QuasilinearWaveCover
public import NullPenrose.Restart.CornerGoursat

/-!
# A common width for local characteristic developments on angular patches
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Transverse

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X ι : Type} [TopologicalSpace X]
  {U V V' : ℝ} {P : ι → Formula F} {f u : ι → Slice → F}
  {A : ι → ι → Slice → F →L[ℝ] F}

theorem shrink_slab {K K' : Set Plane} {U' : ℝ}
    (hu : U' ≤ U) (hv : V' ≤ V) (hk : K' ⊆ K) :
    slab U' V' K' ⊆ slab U V K :=
  prod_mono (Icc_subset_Icc_right hu) (prod_mono (Icc_subset_Icc_right hv) hk)

namespace AngularCover

variable (C : AngularCover X ι)

structure Patches (P : ι → Formula F) (f u : ι → Slice → F) (U V : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  solves : ∀ i, LocalSolution (P i) (slab U V (C.angle i).target) (u i)
  canonical : ∀ i, ∀ q ∈ slab U V (C.angle i).target, q ∈ axes →
    Canonical ((P i).metric (q,u i q))
  initial : ∀ i, ∀ q ∈ slab U V (C.angle i).target, q ∈ axes →
    u i q = f i q ∧ fderiv ℝ (u i) q = fderiv ℝ (f i) q

variable {C}

theorem Patches.restrict {U' : ℝ} (h : C.Patches P f u U V)
    (hu : U' ≤ U) (hv : V' ≤ V) : C.Patches P f u U' V' :=
  ⟨h.smooth,fun i => (h.solves i).restrict (shrink_slab hu hv Subset.rfl),
    fun i q hq => h.canonical i q (shrink_slab hu hv Subset.rfl hq),
    fun i q hq => h.initial i q (shrink_slab hu hv Subset.rfl hq)⟩

variable (C)

theorem patches [Finite ι] [FiniteDimensional ℝ F] {Z : ι → Set Slice}
    (hV : 0 < V) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ho : ∀ i, IsOpen (Z i)) (hi : ∀ i, (P i).Initial (f i) (Z i))
    (hk : ∀ i, IsCompact (closure (C.angle i).target))
    (ha : ∀ i, longLeg V (closure (C.angle i).target) ⊆ Z i) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ u, C.Patches P f u ε V := by
  have he := eventually_all.mpr fun i => (P i).goursat (hf i) hV (ho i) (hi i) (hk i) (ha i)
  have hz : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, slab ε V (C.angle i).target ⊆ Z i := by
    rw [eventually_all]
    intro i
    obtain ⟨d,hd,hs⟩ := slab_small (hk i) (fun q hq => (ho i).mem_nhds (ha i hq))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with ε hε
    exact (shrink_slab (le_of_lt hε) le_rfl subset_closure).trans hs
  filter_upwards [he,hz] with ε h hε
  choose u hu hs using h
  have hr (i) (q) (hq : q ∈ slab ε V (C.angle i).target) :=
    hs i q (shrink_slab le_rfl le_rfl subset_closure hq)
  refine ⟨u,hu,fun i => ⟨fun _ _ => (hu i).contDiffAt,fun q hq => (hr i q hq).1,
    fun q hq => (hr i q hq).2.1⟩,?_,fun i q hq => (hr i q hq).2.2⟩
  intro i q hq hx
  rw [((hr i q hq).2.2 hx).1]
  exact (hi i q (hε i hq) hx).2.1

end AngularCover

end NullPenrose.Characteristic.Quasilinear.Wave
