module

public import NullPenrose.Restart.CornerSubsidiary

/-!
# Extension of subsidiary equations to the closed characteristic legs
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

open Metric

variable {ε V r : ℝ} {x : Plane}

theorem slab_closedInterior (hε : 0 < ε) (hv : 0 < V) (hr : 0 < r) :
    closure (interior (slab ε V (closedBall x r))) = slab ε V (closedBall x r) := by
  rw [slab,interior_prod_eq,interior_prod_eq,closure_prod_eq,closure_prod_eq,
    closure_interior_Icc hε.ne,closure_interior_Icc hv.ne,
    interior_closedBall _ hr.ne',closure_ball _ hr.ne']

omit [NormedSpace ℝ F] in
theorem closed_eq {S : Set Slice} {p : Slice} {f g : Slice → F}
    (hc : closure (interior S) = S) (hp : p ∈ S)
    (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (he : ∀ y ∈ interior S, f y = g y) : f p = g p := by
  have : (𝓝[interior S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by rwa [hc])
  have hm : f =ᶠ[𝓝[interior S] p] g := by
    filter_upwards [self_mem_nhdsWithin] with y hy using he y hy
  exact tendsto_nhds_unique (hf.continuousWithinAt (s := interior S))
    ((hg.continuousWithinAt (s := interior S)).congr' hm.symm)

theorem smoothD {f : Slice → F} {p : Slice} (h : ContDiffAt ℝ ∞ f p) (v : Slice) :
    ContDiffAt ℝ ∞ (D v f) p :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem first_smooth {f : Slice → F} {p : Slice} (h : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (first f) p :=
  contDiffAt_pi.mpr fun _ => smoothD h _

theorem second_smooth {f : Slice → F} {p : Slice} (h : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (second f) p :=
  contDiffAt_pi.mpr fun _ => contDiffAt_pi.mpr fun _ => smoothD (smoothD h _) _

theorem contraction_smooth {f : Slice → F} {p : Slice} {A : Slice → Symbol}
    (hA : ContDiffAt ℝ ∞ A p) (h : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun q => contract (A q) (second f q)) p := by
  have hs := second_smooth h
  unfold contract
  fun_prop

namespace Subsidiary

variable {A : Slice → Symbol} {T : Slice → Jet F →L[ℝ] F} {u : Slice → F}

theorem closed_system {S : Set Slice} (hc : closure (interior S) = S)
    (h : ∀ p ∈ S, ContDiffAt ℝ ∞ u p ∧ ContDiffAt ℝ ∞ A p ∧
      (∀ i j, A p i j = A p j i) ∧ ContinuousAt T p ∧
      (p ∈ axes → Canonical (A p) ∧ u p = 0))
    (he : ∀ p ∈ interior S, contract (A p) (second u p) = T p (u p,first u p)) :
    ∀ p ∈ S, Patch A T u p := by
  intro p hp
  obtain ⟨hu,ha,hs,ht,hi⟩ := h p hp
  refine ⟨hu,ha,hs,ht,?_,hi⟩
  exact closed_eq (f := fun q => contract (A q) (second u q))
    (g := fun q => T q (u q,first u q)) hc hp (contraction_smooth ha hu).continuousAt
    (ht.clm_apply (hu.continuousAt.prodMk (first_smooth hu).continuousAt)) he

end Subsidiary

end Chart

end

end NullPenrose.Characteristic.Goursat
