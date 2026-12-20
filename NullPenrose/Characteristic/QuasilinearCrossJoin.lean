module

public import NullPenrose.Characteristic.QuasilinearCrossTransport
public import NullPenrose.Restart.CornerSlab

/-!
# Smooth pasting across a matched characteristic leg
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Reduction

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Tube E → F} {z : ℝ × E} {n : ℕ} {W : Reduction.Wave E F}

variable {Ω : Set E} {V : ℝ} {q : Tube E}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem normal_eq {a b : ℝ} (hab : a < b) (hz : (0:ℝ) ∈ Icc a b)
    (hf : ContDiff ℝ ∞ (fun t => f (t,z)))
    (hg : ContDiff ℝ ∞ (fun t => g (t,z)))
    (he : ∀ t ∈ Icc a b, f (t,z) = g (t,z)) (k : ℕ) :
    jetU k f z = jetU k g z := by
  let S := {t : ℝ | iteratedDeriv k (fun t => f (t,z)) t =
    iteratedDeriv k (fun t => g (t,z)) t}
  have hs : IsClosed S := isClosed_eq (hf.continuous_iteratedDeriv _ (by simp))
    (hg.continuous_iteratedDeriv _ (by simp))
  have hsub : Ioo a b ⊆ S := by
    intro t ht
    have h : (fun s => f (s,z)) =ᶠ[𝓝 t] fun s => g (s,z) :=
      (isOpen_Ioo.eventually_mem ht).mono fun s hx => he s (Ioo_subset_Icc_self hx)
    exact h.iteratedDeriv_eq k
  exact closure_minimal hsub hs (by rwa [closure_Ioo hab.ne])

theorem corner_jet {a b : ℝ} (ha : a < 0) (hb : 0 < b) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {r : Tube E → F} (hr : ContDiff ℝ ∞ r)
    (hl : ∀ t ∈ Icc a 0, f (t,z) = r (t,z))
    (hu : ∀ t ∈ Icc 0 b, g (t,z) = r (t,z)) (k : ℕ) :
    jetU k f z = jetU k g z := by
  have hz : ContDiff ℝ ∞ (fun t : ℝ => (t,z)) := contDiff_id.prodMk contDiff_const
  exact (normal_eq ha (right_mem_Icc.mpr ha.le) (hf.comp hz) (hr.comp hz) hl k).trans
    (normal_eq hb (left_mem_Icc.mpr hb.le) (hg.comp hz) (hr.comp hz) hu k).symm

def side (E : Type) := {p : Tube E | 0 ≤ p.1}

def join (f g : Tube E → F) := f + (side E).indicator (g-f)

omit [NormedSpace ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ F] in
theorem join_right (h : 0 ≤ q.1) : join f g q = g q := by
  rw [join,Pi.add_apply,indicator_of_mem (show q ∈ side E from h),Pi.sub_apply]
  abel

omit [NormedSpace ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ F] in
theorem join_left (h : q.1 < 0) : join f g q = f q := by
  rw [join,Pi.add_apply,indicator_of_notMem (show q ∉ side E from not_le.mpr h),add_zero]

theorem flat_of_jets (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {S : Set (Tube E)} (ho : IsOpen S)
    (he : ∀ k, ∀ y, (0,y) ∈ S → jetU k f y = jetU k g y) :
    Flat (g - f) {q | q ∈ S ∧ q.1 = 0} := by
  let L := ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
  have hz : NormalZero (g-f) L (eU E) S := by
    rintro k ⟨t,y⟩ ht he'
    change t = 0 at he'
    subst t
    change (D (eU E))^[k] (fun p => g p - f p) (0,y) = 0
    rw [← jetU_eq (hg.sub hf),jetU_sub hg hf,he k y ht,sub_self]
  exact hz.flat (hg.sub hf) rfl ho

variable [FiniteDimensional ℝ E] {S : Set (Tube E)}

theorem local_indicator (hf : ContDiff ℝ ∞ f) (ho : IsOpen S) (hq : q ∈ S)
    (h : Flat f {p | p ∈ S ∧ p.1 = 0}) :
    ContDiffAt ℝ ∞ ((side E).indicator f) q ∧
      ∀ k, iteratedFDeriv ℝ k ((side E).indicator f) q =
        (side E).indicator (iteratedFDeriv ℝ k f) q := by
  have hs : IsClosed (side E) := isClosed_le continuous_const continuous_fst
  have hh : Flat f (frontier (side E) ∩ S) := by
    intro k p hp
    have hz : 0 = p.1 := frontier_le_subset_eq continuous_const continuous_fst hp.1
    exact h k p ⟨hp.2,hz.symm⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hq)
  obtain ⟨w,hw,_,he,hflat⟩ := localize_flat (isCompact_closedBall _ _) ho hd hf.contDiffOn hh
  have heq : f =ᶠ[𝓝 q] w :=
    mem_of_superset (closedBall_mem_nhds q hδ) fun _ hp => (he hp).symm
  have hi : (side E).indicator f =ᶠ[𝓝 q] (side E).indicator w := by
    filter_upwards [heq] with p hp
    simp only [indicator,hp]
  refine ⟨(hflat.smooth_indicator hw hs).contDiffAt.congr_of_eventuallyEq hi,fun k => ?_⟩
  rw [(hi.iteratedFDeriv ℝ k).eq_of_nhds,hflat.iterated_indicator hw hs]
  simp only [indicator,(heq.iteratedFDeriv ℝ k).eq_of_nhds]

theorem join_jets (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ho : IsOpen S) (hq : q ∈ S) (h : Flat (g-f) {p | p ∈ S ∧ p.1 = 0}) :
    ContDiffAt ℝ ∞ (join f g) q ∧
      (q.1 ≤ 0 → ∀ k, iteratedFDeriv ℝ k (join f g) q = iteratedFDeriv ℝ k f q) ∧
      (0 ≤ q.1 → ∀ k, iteratedFDeriv ℝ k (join f g) q = iteratedFDeriv ℝ k g q) := by
  obtain ⟨hi,he⟩ := local_indicator (f := g-f) (hg.sub hf) ho hq h
  have hd (k : ℕ) : iteratedFDeriv ℝ k (join f g) q = iteratedFDeriv ℝ k f q +
      (side E).indicator (iteratedFDeriv ℝ k (g-f)) q := by
    rw [join,iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp))
      (hi.of_le (by simp)),he]
  refine ⟨hf.contDiffAt.add hi,fun hx k => ?_,fun hx k => ?_⟩
  · rw [hd]
    rcases hx.eq_or_lt with hz | hz
    · rw [indicator_of_mem (show q ∈ side E from hz.ge),h k q ⟨hq,hz⟩,add_zero]
    rw [indicator_of_notMem (show q ∉ side E from not_le.mpr hz),add_zero]
  rw [hd,indicator_of_mem (show q ∈ side E from hx),
    iteratedFDeriv_sub_apply (hg.contDiffAt.of_le (by simp)) (hf.contDiffAt.of_le (by simp))]
  abel

end NullPenrose.Characteristic.Goursat.Crossing
