module

public import NullPenrose.Characteristic.QuasilinearWaveTransfer
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Compact angular overlaps and the descent of local fields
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
  {X ι G : Type} [TopologicalSpace X] {U V : ℝ}

/-- Each open angular chart has a compact core, and the interiors of
the cores cover the sphere. Shrinking the transverse width can thus be
done uniformly over every pairwise overlap. -/
structure AngularCover (X ι : Type) [TopologicalSpace X] where
  angle : ι → OpenPartialHomeomorph X Plane
  core : ι → Set X
  compact : ∀ i, IsCompact (core i)
  inside : ∀ i, core i ⊆ (angle i).source
  covers : ∀ y, ∃ i, y ∈ interior (core i)

namespace AngularCover

variable (C : AngularCover X ι)

def overlap (i j : ι) : Set Plane :=
  (C.angle i).target ∩ (C.angle i).symm ⁻¹' (C.angle j).source

def common (i j : ι) : Set Plane := C.angle i '' (C.core i ∩ C.core j)

def change (i j : ι) (q : Slice) : Slice :=
  (q.1,q.2.1,C.angle j ((C.angle i).symm q.2.2))

def label (i : ι) (s t : ℝ) (y : X) : Slice := (s,t,C.angle i y)

theorem overlap_open (i j : ι) : IsOpen (C.overlap i j) :=
  (C.angle i).isOpen_inter_preimage_symm (C.angle j).open_source

theorem common_compact [T2Space X] (i j : ι) : IsCompact (C.common i j) :=
  ((C.compact i).inter (C.compact j)).image_of_continuousOn
    ((C.angle i).continuousOn.mono (fun _ hy => C.inside i hy.1))

theorem common_subset (i j : ι) : C.common i j ⊆ C.overlap i j := by
  rintro _ ⟨y,hy,rfl⟩
  have hi := C.inside i hy.1
  exact ⟨(C.angle i).map_source hi,by
    rw [mem_preimage,(C.angle i).left_inv hi]
    exact C.inside j hy.2⟩

theorem change_slab (i j : ι) :
    MapsTo (C.change i j) (slab U V (C.overlap i j)) (slab U V (C.angle j).target) :=
  fun _ hp => ⟨hp.1,hp.2.1,(C.angle j).map_source hp.2.2.2⟩

theorem change_label (i j : ι) (s t : ℝ) {y : X} (hy : y ∈ C.core i) :
    C.change i j (C.label i s t y) = C.label j s t y := by
  simp only [change,label,(C.angle i).left_inv (C.inside i hy)]

theorem uniform_width {K : Set Plane} (hk : IsCompact K)
    {R : ℝ → Plane → Prop}
    (h : ∀ x ∈ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc 0 d, R s y) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, ∀ s ∈ Icc 0 d, R s x := by
  let S := {z : ℝ × Plane | 0 ≤ z.1 → R z.1 z.2}
  have hi : ({0} : Set ℝ) ×ˢ K ⊆ interior S := by
    rintro ⟨_,x⟩ ⟨rfl,hx⟩
    obtain ⟨d,hd,he⟩ := h x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [continuous_fst.continuousAt (gt_mem_nhds hd),
      continuous_snd.continuousAt he] with q hq hh
    exact fun h₀ => hh _ ⟨h₀,le_of_lt hq⟩
  obtain ⟨A,B,hA,_,ha,hb,hs⟩ := generalized_tube_lemma isCompact_singleton hk
    isOpen_interior hi
  obtain ⟨d,hd,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hA.mem_nhds (ha rfl))
  refine ⟨d,hd,fun x hx s ht => ?_⟩
  have h₁ : s ∈ A := hs' (mem_closedBall_zero_iff.mpr
    (by rw [Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2))
  exact (show (s,x) ∈ S from interior_subset (hs ⟨h₁,hb hx⟩)) ht.1

def Consistent (u : ι → Slice → F) (A : ι → ι → Slice → F →L[ℝ] F)
    (U V : ℝ) : Prop :=
  ∀ i j, EqOn (u i) (transfer (C.change i j) (A i j) (u j)) (slab U V (C.common i j))

theorem descend {u : ι → Slice → F} {A : ι → ι → Slice → F →L[ℝ] F}
    (hc : C.Consistent u A U V) (read : ι → Slice → F → G)
    (hr : ∀ i j, ∀ q ∈ slab U V (C.common i j), ∀ y,
      read i q (A i j q y) = read j (C.change i j q) y) :
    ∃ g : ℝ × ℝ × X → G, ∀ i, ∀ y ∈ C.core i, ∀ s ∈ Icc 0 U, ∀ t ∈ Icc 0 V,
      g (s,t,y) = read i (C.label i s t y) (u i (C.label i s t y)) := by
  choose k hk using C.covers
  let g := fun z : ℝ × ℝ × X =>
    let i := k z.2.2
    let q := C.label i z.1 z.2.1 z.2.2
    read i q (u i q)
  refine ⟨g,?_⟩
  intro i y hy s hs t ht
  have hq : C.label i s t y ∈ slab U V (C.common i (k y)) :=
    ⟨hs,ht,⟨y,⟨hy,interior_subset (hk y)⟩,rfl⟩⟩
  rw [hc i (k y) hq,transfer,hr i (k y) _ hq,C.change_label i (k y) s t hy]

end AngularCover

end NullPenrose.Characteristic.Quasilinear.Wave
