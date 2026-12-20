module

public import NullPenrose.Characteristic.QuasilinearWaveCompare
public import NullPenrose.Characteristic.QuasilinearLocalData

/-!
# The difference of two solutions in an angular overlap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.Characteristic.Goursat
open Chart Transverse Reduction

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : Formula F} {Q : Principal F} {u v : Slice → F} {D : Set Slice}
  {U V L : ℝ} {x : Plane} {r : ℝ}

theorem smooth_decoded (hL : 0 < L) {q : Slice} (h : ContDiffAt ℝ ∞ u q) :
    ContDiffAt ℝ ∞ (u ∘ decode L) (encode L q) := by
  have h' : ContDiffAt ℝ ∞ u (decode L (encode L q)) := by rwa [decode_encode hL]
  exact h'.comp _ (decode L).contDiff.contDiffAt

theorem decoded_zero (hL : 0 < L) (hQ : Q.Global L) {q : Slice}
    (hu : ContDiffAt ℝ ∞ u q) (he : Q.op u q = 0) :
    (Q.normalized L).op (u ∘ decode L) (encode L q) = 0 := by
  have hh : (u ∘ decode L) ∘ encode L = u := by
    funext q
    simp only [Function.comp_apply,decode_encode hL]
  rw [Q.normalized_op hL (smooth_decoded hL hu)
    (Ioo_subset_Icc_self (hQ _).1.1),hh,decode_encode hL,he,smul_zero,neg_zero]

variable [FiniteDimensional ℝ F]

theorem decoded_bound (hL : 0 < L) (hQ : Q.Global L) (hD : IsCompact D)
    (hu : ∀ q ∈ D, ContDiffAt ℝ ∞ u q) (hv : ∀ q ∈ D, ContDiffAt ℝ ∞ v q)
    (he : ∀ q ∈ D, Q.op u q = 0 ∧ Q.op v q = 0) :
    ∃ M : ℝ, ∀ q ∈ D,
      ‖(Q.normalized L).frozenWave (u ∘ decode L) ((v-u) ∘ decode L) (encode L q)‖ ≤
        M * ‖firstJet ((v-u) ∘ decode L) (encode L q)‖ := by
  have hu' : ∀ p ∈ encode L '' D, ContDiffAt ℝ ∞ (u ∘ decode L) p := by
    rintro _ ⟨q,hq,rfl⟩
    exact smooth_decoded hL (hu _ hq)
  have hw : ∀ p ∈ encode L '' D, ContDiffAt ℝ ∞ ((v-u) ∘ decode L) p := by
    rintro _ ⟨q,hq,rfl⟩
    exact smooth_decoded hL ((hv _ hq).sub (hu _ hq))
  obtain ⟨M,_,hm⟩ := (Q.normalized_regular L).frozen_bound
    (hD.image (encode L).continuous) hu' hw
  refine ⟨M,fun q hq => hm _ ⟨q,hq,rfl⟩ ?_⟩
  have hh : u ∘ decode L + (v-u) ∘ decode L = v ∘ decode L := by
    funext p
    simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,add_sub_cancel]
  rw [hh,decoded_zero hL hQ (hu _ hq) (he _ hq).1,decoded_zero hL hQ (hv _ hq) (he _ hq).2]

theorem decoded_local_problem (hU : 0 < U) (hr : 0 < r) (hQ : Q.Global 1)
    (hu : ∀ q ∈ slab U V (closedBall x r), ContDiffAt ℝ ∞ u q)
    (hv : ∀ q ∈ slab U V (closedBall x r), ContDiffAt ℝ ∞ v q)
    (he : ∀ q ∈ slab U V (closedBall x r), Q.op u q = 0 ∧ Q.op v q = 0)
    (hc : ∀ q ∈ slab U V (closedBall x r), q ∈ axes → Canonical (Q.metric (q,u q)))
    (ha : ∀ q ∈ slab U V (closedBall x r), q ∈ axes → u q = v q) :
    LocalProblem (fun p => (Q.normalized 1).B (p,u (decode 1 p)))
      (fun p => (Q.normalized 1).C (p,u (decode 1 p))) ((v-u) ∘ decode 1) U V x r := by
  have hn (q) (hq : q ∈ slab U V (closedBall x r)) (hz : q ∈ axes) :=
    Q.normalized_axis (L := 1) (p := encode 1 q) (u := u (decode 1 (encode 1 q)))
      (by simpa only [Principal.table,decode_encode zero_lt_one] using hc q hq hz)
  have hd : IsCompact (slab U V (closedBall x r)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  refine ⟨hU,hr,?_,fun q hq =>
    smooth_decoded zero_lt_one ((hv q hq).sub (hu q hq)),
    fun _ _ => normalized_coefficients hQ _,?_,?_,?_,decoded_bound zero_lt_one hQ hd hu hv he⟩
  · intro q hq
    have hs := contDiffAt_id.prodMk (smooth_decoded zero_lt_one (hu q hq))
    exact ⟨((Q.normalized_regular 1).B.contDiffAt.comp _ hs).of_le (by simp),
      ((Q.normalized_regular 1).C.contDiffAt.comp _ hs).of_le (by simp)⟩
  · intro q hq hz
    simp [decode_encode zero_lt_one,ha q hq hz]
  · intro q hq hz
    obtain ⟨hh,hh',hh''⟩ := hn q hq (.inl hz)
    simp [NullCovector,hh,hh',hh'']
  intro q hq hz
  obtain ⟨hh,hh',_⟩ := hn q hq (.inr hz)
  simp [NullCovector,hh,hh']

theorem comparison_problem (hU : 0 < U) (hr : 0 < r)
    (hu : LocalSolution P (slab U V (closedBall x r)) u)
    (hv : LocalSolution P (slab U V (closedBall x r)) v)
    (hc : ∀ q ∈ slab U V (closedBall x r), q ∈ axes → Canonical (P.metric (q,u q)))
    (ha : ∀ q ∈ slab U V (closedBall x r), q ∈ axes → u q = v q) :
    ∃ δ ∈ Ioc 0 U, ∃ B C, LocalProblem B C ((v-u) ∘ decode 1) δ V x r := by
  have hl (q) (hq : q ∈ longLeg V (closedBall x r)) :
      q ∈ slab U V (closedBall x r) :=
    ⟨by rw [show q.1 = 0 from hq.1]; exact left_mem_Icc.mpr hU.le,hq.2⟩
  obtain ⟨δ,hδ,hd⟩ := common_robust_region (isCompact_closedBall _ _) hU hu hv zero_lt_one
    (fun q hq => hc q (hl q hq) (.inl hq.1))
    (fun q hq => ha q (hl q hq) (.inl hq.1))
  have hsub : slab δ V (closedBall x r) ⊆ slab U V (closedBall x r) :=
    prod_mono (Icc_subset_Icc_right hδ.2) Subset.rfl
  obtain ⟨Q,hQ,he⟩ := common_operator zero_lt_one
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)))
    (hu.restrict hsub) (hv.restrict hsub) hd
  refine ⟨δ,hδ,_,_,decoded_local_problem hδ.1 hr hQ (hu.restrict hsub).smooth
    (hv.restrict hsub).smooth (fun q hq => (he q hq).2) ?_
      (fun _ hq => ha _ (hsub hq))⟩
  intro q hq hz
  rw [(he q hq).1]
  exact hc _ (hsub hq) hz

end NullPenrose.Characteristic.Quasilinear.Wave
