module

public import NullPenrose.Uniformization.SkyDiffeomorphism
public import NullPenrose.Uniformization.SkyVolume
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Coverings of the two-sphere

Every local homeomorphism of the sky is a covering since the sky
is compact. Remove a value different from the point being tested.
Its finite fiber leaves a connected domain. A lift of the inverse
stereographic chart on the target plane then gives injectivity by
uniqueness on that domain.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter Topology Function Set
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Sky

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder CK

namespace Spherical

local instance : Fact (Module.finrank ℝ Fit.E3 = 2 + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]⟩

lemma punctures {A : Set Sph} (hA : A.Countable) {z : Sph} (hz : z ∈ A) :
    IsConnected Aᶜ := by
  let e := stereographic' 2 z
  have hs : e.source = {z}ᶜ := stereographic'_source z
  have ht : e.target = univ := stereographic'_target z
  have hi : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  have hc := ((hA.mono (inter_subset_left (s := A) (t := e.source))).image e)
    |>.isConnected_compl_of_one_lt_rank hr
  have he : e.symm '' (e '' (A ∩ e.source))ᶜ = Aᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩ hx
      have hyt : y ∈ e.target := ht.symm ▸ mem_univ _
      exact hy ⟨e.symm y,⟨hx,e.map_target hyt⟩,e.right_inv hyt⟩
    intro hx
    have hxs : x ∈ e.source := by
      rw [hs]
      exact fun he => hx ((show x = z from he).symm ▸ hz)
    refine ⟨e x,?_,e.left_inv hxs⟩
    rintro ⟨w,⟨hw,hws⟩,he⟩
    exact hx ((e.injOn hws hxs he) ▸ hw)
  rw [← he]
  exact hc.image _ hi.continuousOn

lemma different (x : Sph) : ∃ p : Sph, p ≠ x := by
  have hu : -pt x ⬝ᵥ -pt x = 1 := by rw [neg_dotProduct,dotProduct_neg,neg_neg,pt_dot_self]
  obtain ⟨p,hp⟩ := point_of_unit hu
  refine ⟨p,fun he => ?_⟩
  rw [he] at hp
  have ht := congrArg (fun v => v ⬝ᵥ pt x) hp
  simp only [neg_dotProduct,pt_dot_self] at ht
  norm_num at ht

variable {f : Sph → Sph} (hf : IsCoveringMap f)
include hf

lemma surjective : Surjective f := by
  have hr : 1 < Module.rank ℝ Fit.E3 := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
    norm_num
  let : ConnectedSpace Sph := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hr (0 : Fit.E3) zero_le_one)
  have hc : IsClopen (range f) :=
    ⟨(isCompact_range hf.continuous).isClosed,hf.isOpenMap.isOpen_range⟩
  exact range_eq_univ.mp (hc.eq_univ (range_nonempty f))

lemma finite_fiber (p : Sph) : (f ⁻¹' {p}).Finite := by
  have hc := (isClosed_singleton (x := p)).preimage hf.continuous
  refine hc.isCompact.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl ?_)
  intro z _
  obtain ⟨φ,hz,he⟩ := hf.isLocalHomeomorph z
  exact ⟨φ,hz,he.symm⟩

theorem injective : Injective f := by
  intro x y he
  obtain ⟨p,hp⟩ := different (f x)
  obtain ⟨z,hz⟩ := surjective hf p
  let U : Set Sph := (f ⁻¹' {p})ᶜ
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp
    (punctures (finite_fiber hf p).countable (z := z) hz).isPreconnected
  let e := stereographic' 2 p
  have hs : e.source = {p}ᶜ := stereographic'_source p
  have ht : e.target = univ := stereographic'_target p
  have hi : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  have hu (q : U) : f q ∈ e.source := by rw [hs]; exact q.property
  have hx : x ∈ U := Ne.symm hp
  have hy : y ∈ U := (he.symm.trans_ne hp.symm)
  let X : U := ⟨x,hx⟩
  let Y : U := ⟨y,hy⟩
  let invChart : C(EuclideanSpace ℝ (Fin 2),Sph) := ⟨e.symm,hi⟩
  obtain ⟨g,⟨hg,hl⟩,_⟩ := hf.existsUnique_continuousMap_lifts invChart (e (f X)) x
    (e.left_inv (hu X)).symm
  have hd : Continuous (fun q : U => e (f q)) :=
    e.continuousOn.comp_continuous (hf.continuous.comp continuous_subtype_val) hu
  have hi' : (fun q : U => g (e (f q))) = Subtype.val := by
    refine hf.eq_of_comp_eq (g.continuous.comp hd) continuous_subtype_val ?_ X hg
    funext q
    exact (congrFun hl (e (f q))).trans (e.left_inv (hu q))
  have hv : g (e (f y)) = y := congrFun hi' Y
  rw [← he] at hv
  exact hg.symm.trans hv

omit hf in
theorem bijective {f : Sph → Sph} (hf : IsLocalHomeomorph f) : Bijective f :=
  let hc := isLocalHomeomorph_iff_isCoveringMap.mp hf
  ⟨injective hc,surjective hc⟩

end Spherical

end NullPenrose.Uniformization.Sky
