module

public import NullPenrose.Characteristic.QuasilinearCrossDevelopment

/-!
# Pasting finite angular families on both sides of the null hypersurface
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Reduction Chart
open NullPenrose.Characteristic.Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X ι : Type} [TopologicalSpace X]
  {C : AngularCover X ι} {P : ι → Formula F}
  {r f g : ι → Slice → F} {A : ι → ι → Slice → F →L[ℝ] F}
  {a b U V W : ℝ}

def ConsistentStrip (C : AngularCover X ι) (u : ι → Slice → F)
    (A : ι → ι → Slice → F →L[ℝ] F) (a b V : ℝ) : Prop :=
  ∀ i j, EqOn (u i) (transfer (C.change i j) (A i j) (u j)) (strip a b V (C.common i j))

def patch (f g : ι → Slice → F) (i : ι) := join (f i) (g i)

theorem ConsistentStrip.restrict (h : ConsistentStrip C f A a b V) (hW : W ≤ V) :
    ConsistentStrip C f A a b W :=
  fun i j => (h i j).mono (prod_mono Subset.rfl
    (prod_mono (Icc_subset_Icc_right hW) Subset.rfl))

theorem ConsistentStrip.patch (h : ConsistentStrip C f A a 0 V)
    (hg : C.Consistent g A b V) : ConsistentStrip C (patch f g) A a b V := by
  intro i j q hq
  rcases lt_or_ge q.1 0 with hh|hh
  · have hh' : (C.change i j q).1 < 0 := hh
    rw [Crossing.patch,join_left hh,transfer,Crossing.patch,join_left hh']
    exact h i j ⟨⟨hq.1.1,hh.le⟩,hq.2⟩
  have hh' : 0 ≤ (C.change i j q).1 := hh
  rw [Crossing.patch,join_right hh,transfer,Crossing.patch,join_right hh']
  exact hg i j ⟨⟨hh,hq.1.2⟩,hq.2⟩

structure Joined (C : AngularCover X ι) (P : ι → Formula F) (f g : ι → Slice → F)
    (A : ι → ι → Slice → F →L[ℝ] F) (a b V : ℝ) : Prop where
  chart : ∀ i, Pasting (P i) (f i) (g i) a b V (C.angle i).target
  overlap : ConsistentStrip C (patch f g) A a b V

theorem paste [FiniteDimensional ℝ F]
    (ha : a < 0) (hb : 0 < b) (hw : 0 < W) (hv : W ≤ V)
    (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hf : ∀ i, KnownSide (P i) (f i) (r i) a V (C.angle i).target)
    (he : ConsistentStrip C f A a 0 V)
    (hg : C.Patches P r g b W) (hg' : C.Consistent g A b W) :
    Joined C P f g A a b W := by
  refine ⟨fun i => ((hf i).restrict hv Subset.rfl).paste ha hb hw (C.angle i).open_target
    (hr i) (hg.smooth i) (hg.solves i) ?_ (fun q hq hz => (hg.initial i q hq hz).1),
      (he.restrict hv).patch hg'⟩
  intro q hq
  have hh : q.1 = 0 := hq.1
  exact hg.canonical i q ⟨by rw [hh]; exact left_mem_Icc.mpr hb.le,hq.2⟩ (Or.inl hh)

theorem develop [FiniteDimensional ℝ F] [T2Space X] [Finite ι] {Z : ι → Set Slice}
    (ha : a < 0) (hu : 0 < U) (hw : 0 < W) (hv : W < V)
    (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (ho : ∀ i, IsOpen (Z i)) (hi : ∀ i, (P i).Initial (r i) (Z i))
    (hk : ∀ i, IsCompact (closure (C.angle i).target))
    (hz : ∀ i, longLeg V (closure (C.angle i).target) ⊆ Z i)
    (hc : C.Covariant P A U V)
    (hax : ∀ i j, ∀ q ∈ slab U V (C.overlap i j), q ∈ axes →
      r i q = transfer (C.change i j) (A i j) (r j) q)
    (hf : ∀ i, KnownSide (P i) (f i) (r i) a V (C.angle i).target)
    (he : ConsistentStrip C f A a 0 V) :
    ∃ b ∈ Ioo 0 U, ∃ g, C.Patches P r g b W ∧ Joined C P f g A a b W := by
  obtain ⟨d,hd,u,hg,hg'⟩ := C.goursat hu hw hv hr ho hi hk hz hc hax
  exact ⟨d,hd,u,hg,paste ha hd.1 hw hv.le hr hf he hg hg'⟩

variable {G : Type}

/-- Recover a single global field whenever a chart-independent decoding
of the local components is specified. -/
theorem ConsistentStrip.descend (h : ConsistentStrip C f A a b V)
    (read : ι → Slice → F → G)
    (hr : ∀ i j, ∀ q ∈ strip a b V (C.common i j), ∀ y,
      read i q (A i j q y) = read j (C.change i j q) y) :
    ∃ w : ℝ × ℝ × X → G, ∀ i, ∀ y ∈ C.core i, ∀ s ∈ Icc a b, ∀ t ∈ Icc 0 V,
      w (s,t,y) = read i (C.label i s t y) (f i (C.label i s t y)) := by
  choose k hk using C.covers
  let w := fun z : ℝ × ℝ × X =>
    let i := k z.2.2
    let q := C.label i z.1 z.2.1 z.2.2
    read i q (f i q)
  refine ⟨w,?_⟩
  intro i y hy s hs t ht
  have hq : C.label i s t y ∈ strip a b V (C.common i (k y)) :=
    ⟨hs,ht,⟨y,⟨hy,interior_subset (hk y)⟩,rfl⟩⟩
  rw [h i (k y) hq,transfer,hr i (k y) _ hq,C.change_label i (k y) s t hy]

theorem Joined.descend (h : Joined C P f g A a b V)
    (read : ι → Slice → F → G)
    (hr : ∀ i j, ∀ q ∈ strip a b V (C.common i j), ∀ y,
      read i q (A i j q y) = read j (C.change i j q) y) :
    ∃ w : ℝ × ℝ × X → G, ∀ i, ∀ y ∈ interior (C.core i),
      ∀ s ∈ Ioo a b, ∀ t ∈ Ioo 0 V,
        ∀ᶠ q in 𝓝 (C.label i s t y), w (q.1,q.2.1,(C.angle i).symm q.2.2) =
          read i q (patch f g i q) := by
  obtain ⟨w,hw⟩ := h.overlap.descend read hr
  refine ⟨w,?_⟩
  intro i y hy s hs t ht
  let L := (C.angle i).target ∩ (C.angle i).symm ⁻¹' interior (C.core i)
  have hL : IsOpen L := (C.angle i).isOpen_inter_preimage_symm isOpen_interior
  have hy' := C.inside i (interior_subset hy)
  have hx : C.angle i y ∈ L := ⟨(C.angle i).map_source hy',by
    rw [mem_preimage,(C.angle i).left_inv hy']; exact hy⟩
  filter_upwards [(collar_open hL).eventually_mem
    (show C.label i s t y ∈ collar a b V L from ⟨hs,ht,hx⟩)] with q hq
  have he := hw i _ (interior_subset hq.2.2.2) q.1 (Ioo_subset_Icc_self hq.1) q.2.1
    (Ioo_subset_Icc_self hq.2.1)
  simpa only [AngularCover.label,(C.angle i).right_inv hq.2.2.1] using he

end NullPenrose.Characteristic.Goursat.Crossing
