module

public import NullPenrose.Characteristic.QuasilinearWaveLocalize
public import NullPenrose.Characteristic.QuasilinearWavePatches
public import NullPenrose.Characteristic.QuasilinearLocalWave

/-!
# Local uniqueness and a common strip of angular agreement
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Transverse

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {U V V' : ℝ} {P : Formula F} {u v : Slice → F} {K Ω : Set Plane}

theorem ball_agreement (hU : 0 < U) (hV : 0 < V') (hv' : V' < V)
    {x : Plane} {r : ℝ} (hr : 0 < r)
    (hu : LocalSolution P (slab U V (closedBall x r)) u)
    (hv : LocalSolution P (slab U V (closedBall x r)) v)
    (hc : ∀ q ∈ slab U V (closedBall x r), q ∈ axes → Canonical (P.metric (q,u q)))
    (ha : ∀ q ∈ slab U V (closedBall x r), q ∈ axes → u q = v q) :
    ∃ d ∈ Ioo 0 U, EqOn u v (slab d V' (closedBall x (r/2))) := by
  obtain ⟨δ,hδ,_,_,h⟩ := comparison_problem hU hr hu hv hc ha
  obtain ⟨d,hd,he⟩ := h.unique hV hv'
  refine ⟨d,⟨hd.1,hd.2.trans_le hδ.2⟩,fun q hq => ?_⟩
  have hv' := he q hq
  rw [Function.comp_apply,decode_encode zero_lt_one,Pi.sub_apply] at hv'
  exact (sub_eq_zero.mp hv').symm

/-- Angular agreement holds on the entire compact subset for one
choice of the smaller transverse width. -/
theorem compact_agreement (hU : 0 < U) (hV : 0 < V') (hv' : V' < V)
    (hk : IsCompact K) (ho : IsOpen Ω) (hsub : K ⊆ Ω)
    (hu : LocalSolution P (slab U V Ω) u) (hv : LocalSolution P (slab U V Ω) v)
    (hc : ∀ q ∈ slab U V Ω, q ∈ axes → Canonical (P.metric (q,u q)))
    (ha : ∀ q ∈ slab U V Ω, q ∈ axes → u q = v q) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), EqOn u v (slab d V' K) := by
  let R (s : ℝ) (x : Plane) := ∀ t ∈ Icc 0 V', u (s,t,x) = v (s,t,x)
  have hs (x) (hx : x ∈ K) : ∃ d : ℝ, 0 < d ∧ ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc 0 d, R s y := by
    obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hsub hx))
    have h' := shrink_slab (U := U) (V := V) le_rfl le_rfl hh
    obtain ⟨d,hd,he⟩ := ball_agreement hU hV hv' hr (hu.restrict h') (hv.restrict h')
      (fun q hq => hc q (h' hq)) (fun q hq => ha q (h' hq))
    exact ⟨d,hd.1,mem_of_superset (closedBall_mem_nhds x (half_pos hr))
      (fun y hy s h₁ t h₂ => he (show (s,t,y) ∈ _ from ⟨h₁,h₂,hy⟩))⟩
  obtain ⟨d,hd,hh⟩ := AngularCover.uniform_width hk hs
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with e he
  intro q hq
  exact hh q.2.2 hq.2.2 q.1 ⟨hq.1.1,hq.1.2.trans (le_of_lt he)⟩ q.2.1 hq.2.1

namespace AngularCover

variable {X ι : Type} [TopologicalSpace X] [T2Space X] [Finite ι]
  {C : AngularCover X ι}
  {P : ι → Formula F} {f u : ι → Slice → F} {A : ι → ι → Slice → F →L[ℝ] F}

/-- The transported field solves the same chart equation pointwise.
One can verify this by tensorial naturality or by checking the explicit
change of coefficients in `Compatible`. -/
def Covariant (C : AngularCover X ι) (P : ι → Formula F)
    (A : ι → ι → Slice → F →L[ℝ] F) (U V : ℝ) : Prop :=
  ∀ i j, ∀ q ∈ slab U V (C.overlap i j), ∀ w : Slice → F,
    ContDiffAt ℝ ∞ w (C.change i j q) →
    (C.change i j q,w (C.change i j q)) ∈ (P j).domain →
    (P j).op w (C.change i j q) = 0 →
    ContDiffAt ℝ ∞ (transfer (C.change i j) (A i j) w) q ∧
      (q,transfer (C.change i j) (A i j) w q) ∈ (P i).domain ∧
      (P i).op (transfer (C.change i j) (A i j) w) q = 0

omit [T2Space X] [Finite ι] [FiniteDimensional ℝ F] in
theorem covariant_of_compatible
    (h : ∀ i j, ∀ q ∈ slab U V (C.overlap i j), Compatible (P i) (P j)
      (C.change i j) (A i j) q) : C.Covariant P A U V := by
  intro i j q hq w hw hd he
  have hm := h i j q hq
  exact ⟨hm.frame.clm_apply (hw.comp _ hm.base),hm.domain _ hd,
    by rw [hm.op hw hd,he,map_zero]⟩

theorem Patches.agree (h : C.Patches P f u U V)
    (hU : 0 < U) (hV : 0 < V') (ht : V' < V)
    (hc : C.Covariant P A U V)
    (hax : ∀ i j, ∀ q ∈ slab U V (C.overlap i j), q ∈ axes →
      f i q = transfer (C.change i j) (A i j) (f j) q) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), C.Consistent u A d V' := by
  unfold Consistent
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  have hi : slab U V (C.overlap i j) ⊆ slab U V (C.angle i).target :=
    shrink_slab le_rfl le_rfl inter_subset_left
  have hj (q) (hq : q ∈ slab U V (C.overlap i j)) := C.change_slab i j hq
  have hh (q) (hq : q ∈ slab U V (C.overlap i j)) := hc i j q hq (u j)
    ((h.solves j).smooth _ (hj q hq)) ((h.solves j).domain _ (hj q hq))
    ((h.solves j).equation _ (hj q hq))
  refine compact_agreement hU hV ht (C.common_compact i j) (C.overlap_open i j)
    (C.common_subset i j) ((h.solves i).restrict hi)
    ⟨fun q hq => (hh q hq).1,fun q hq => (hh q hq).2.1,fun q hq => (hh q hq).2.2⟩
    (fun q hq => h.canonical i q (hi hq)) ?_
  intro q hq hz
  rw [(h.initial i q (hi hq) hz).1,hax i j q hq hz,transfer,transfer,
    (h.initial j _ (hj q hq) hz).1]

/-- A finite angular atlas admits compatible smooth developments on
a single one-sided neighborhood of the given compact interval. -/
theorem goursat {Z : ι → Set Slice} (hU : 0 < U) (hV : 0 < V') (ht : V' < V)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ho : ∀ i, IsOpen (Z i)) (hi : ∀ i, (P i).Initial (f i) (Z i))
    (hk : ∀ i, IsCompact (closure (C.angle i).target))
    (ha : ∀ i, longLeg V (closure (C.angle i).target) ⊆ Z i)
    (hc : C.Covariant P A U V)
    (hax : ∀ i j, ∀ q ∈ slab U V (C.overlap i j), q ∈ axes →
      f i q = transfer (C.change i j) (A i j) (f j) q) :
    ∃ d ∈ Ioo 0 U, ∃ u, C.Patches P f u d V' ∧ C.Consistent u A d V' := by
  have hsmall {a : ℝ} (ha : 0 < a) : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo 0 a :=
    Ioo_mem_nhdsGT ha
  obtain ⟨ε,⟨u,h⟩,hε,he⟩ := ((C.patches (hV.trans ht) hf ho hi hk ha).and (hsmall hU)).exists
  have hh := h.agree (A := A) hε hV ht
    (fun i j q hq => hc i j q (shrink_slab he.le le_rfl Subset.rfl hq))
    (fun i j q hq => hax i j q (shrink_slab he.le le_rfl Subset.rfl hq))
  obtain ⟨d,hd,hd',hd''⟩ := (hh.and (hsmall hε)).exists
  exact ⟨d,⟨hd',lt_trans hd'' he⟩,u,h.restrict (le_of_lt hd'') ht.le,hd⟩

end AngularCover

end NullPenrose.Characteristic.Quasilinear.Wave
