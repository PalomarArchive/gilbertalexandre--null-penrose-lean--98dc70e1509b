module

public import NullPenrose.Restart.CornerGoursat
public import NullPenrose.Characteristic.QuasilinearLocalData

/-!
# Homogeneous subsidiary systems in the characteristic chart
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

namespace Subsidiary

open Metric

variable [FiniteDimensional ℝ F]

abbrev Jet (F : Type) := F × (Slot → F)

/-- Linear change of first jets from unit-scale Cauchy coordinates. -/
def readL : Bundle F →L[ℝ] Jet F :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1,readings 1 z)
      map_add' := by
        intro x y
        refine Prod.ext rfl ?_
        funext i
        simp only [readings,Prod.snd_add,Prod.fst_add,Pi.add_apply,smul_add,Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c x
        refine Prod.ext rfl ?_
        funext i
        change readings 1 (c • x) i = c • readings 1 x i
        simp only [readings,smul_add,Finset.smul_sum,smul_comm c]
        rfl }

def factor (A : Symbol) := reciprocal (lapse 1 A)

def B (A : Slice → Symbol) (p : Point) :=
  factor (A (decode 1 p)) • drift 1 (A (decode 1 p))

def C (A : Slice → Symbol) (p : Point) :=
  factor (A (decode 1 p)) • sectionMatrix 1 (A (decode 1 p))

def R (A : Slice → Symbol) (T : Slice → Jet F →L[ℝ] F) (p : Point) :=
  -(factor (A (decode 1 p)) • (T (decode 1 p)).comp readL)

variable {A : Slice → Symbol} {T : Slice → Jet F →L[ℝ] F}
    {u : Slice → F} {p : Slice}

theorem factor_smooth : ContDiff ℝ ∞ factor :=
  reciprocal_smooth.comp (lapse_smooth 1)

theorem smooth (h : ContDiffAt ℝ ∞ A p) :
    ContDiffAt ℝ ∞ (B A) (encode 1 p) ∧ ContDiffAt ℝ ∞ (C A) (encode 1 p) := by
  have hA : ContDiffAt ℝ ∞ (A ∘ decode 1) (encode 1 p) :=
    (show ContDiffAt ℝ ∞ A (decode 1 (encode 1 p)) by rwa [decode_encode one_pos]).comp _
      (decode 1).contDiff.contDiffAt
  have hs := factor_smooth.contDiffAt.comp _ hA
  exact ⟨hs.smul ((drift_smooth 1).contDiffAt.comp _ hA),
    hs.smul ((sectionMatrix_smooth 1).contDiffAt.comp _ hA)⟩

theorem axis_data (h : Canonical (A p)) :
    NullCovector (B A (encode 1 p)) (C A (encode 1 p)) (-1) ∧
      (∀ i : Fin 2, B A (encode 1 p) i.succ = 2 * C A (encode 1 p) 0 i.succ) ∧
      NullCovector (B A (encode 1 p)) (C A (encode 1 p)) 1 := by
  simp only [NullCovector,B,C,factor,decode_encode one_pos,h.drift_value,
    h.lapse_value,reciprocal_eq (show (2:ℝ) ∈ Icc 1 3 by constructor <;> norm_num),
    Pi.smul_apply,smul_eq_mul,h.section_value,h.section_mixed,Pi.zero_apply]
  norm_num

theorem spatial (h : Robust 1 (A p)) (hs : ∀ i j, A p i j = A p j i) :
    Symmetric (C A (encode 1 p)) ∧ Positive (C A (encode 1 p)) := by
  rw [C,decode_encode one_pos]
  constructor
  · intro i j
    simp only [Pi.smul_apply,section_symmetric 1 hs i j]
  intro w hw
  convert mul_pos (reciprocal_pos (lapse 1 (A p))) (h.2 w hw) using 1
  simp only [Pi.smul_apply,smul_eq_mul,factor,Finset.mul_sum,mul_assoc]

theorem R_continuous (h : ContinuousAt A p) (ht : ContinuousAt T p) :
    ContinuousAt (R A T ∘ encode 1) p := by
  have he : R A T ∘ encode 1 = fun q => -(factor (A q) • (T q).comp readL) := by
    funext q
    rw [Function.comp_apply,R,decode_encode one_pos]
  rw [he]
  exact ((factor_smooth.continuous.continuousAt.comp h).smul
    (ht.clm_comp continuousAt_const)).neg

theorem normalize {w : Point → F} (hw : ContDiffAt ℝ ∞ w (encode 1 p))
    (h : Robust 1 (A p)) (he :
      contract (A p) (second (w ∘ encode 1) p) =
        T p ((w ∘ encode 1) p, first (w ∘ encode 1) p)) :
    homogeneous (B A) (C A) (R A T) w (encode 1 p) := by
  have h₁ : (w (encode 1 p),first (w ∘ encode 1) p) =
      readL (firstJet w (encode 1 p)) := by
    refine Prod.ext rfl ?_
    change first _ _ = readings 1 _
    funext i
    rw [first,first_comp _ (hw.differentiableAt (by simp)),readings_jet]
    rfl
  have h₂ : second (w ∘ encode 1) p =
      fun i j => along (slope 1 i) (along (slope 1 j) w) (encode 1 p) := by
    funext i j
    rw [second,second_comp _ hw]
    rfl
  rw [h₂,transformed 1 _ hw, Function.comp_apply,h₁] at he
  have hi : factor (A p) * lapse 1 (A p) = 1 := by
    rw [factor,reciprocal_eq (Ioo_subset_Icc_self h.1),inv_mul_cancel₀ (by linarith [h.1.1])]
  rw [homogeneous,B,C,R,decode_encode one_pos,neg_apply,
    smul_apply,ContinuousLinearMap.comp_apply,← he,
    Principal.spatial_scaled,smul_add,smul_smul,mul_neg,hi,neg_smul,one_smul]
  rw [neg_add,neg_neg]
  abel

theorem decoded (hu : ContDiffAt ℝ ∞ u p) (h : Robust 1 (A p))
    (he : contract (A p) (second u p) = T p (u p,first u p)) :
    homogeneous (B A) (C A) (R A T) (u ∘ decode 1) (encode 1 p) := by
  have hm : ContDiffAt ℝ ∞ u (decode 1 (encode 1 p)) := by rwa [decode_encode one_pos]
  apply normalize (hm.comp _ (decode 1).contDiff.contDiffAt) h
  rw [show (u ∘ decode 1) ∘ encode 1 = u from funext (fun q => by simp [decode_encode one_pos])]
  exact he

structure Patch (A : Slice → Symbol) (T : Slice → Jet F →L[ℝ] F) (u : Slice → F)
    (p : Slice) : Prop where
  smooth : ContDiffAt ℝ ∞ u p
  smoothSymbol : ContDiffAt ℝ ∞ A p
  symmetric : ∀ i j, A p i j = A p j i
  continuous : ContinuousAt T p
  equation : contract (A p) (second u p) = T p (u p,first u p)
  initial : p ∈ axes → Canonical (A p) ∧ u p = 0

variable {ε V r : ℝ} {x : Plane}

theorem make_local (hε : 0 < ε) (hr : 0 < r)
    (h : ∀ p ∈ slab ε V (closedBall x r), Patch A T u p)
    (hh : ∀ p ∈ slab ε V (closedBall x r), Robust 1 (A p)) :
    LocalProblem (B A) (C A) (u ∘ decode 1) ε V x r := by
  refine ⟨hε,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    have ha := smooth (h p hp).smoothSymbol
    exact ⟨ha.1.of_le (by simp),ha.2.of_le (by simp)⟩
  · intro p hp
    have hu : ContDiffAt ℝ ∞ u (decode 1 (encode 1 p)) := by
      rw [decode_encode one_pos]
      exact (h p hp).smooth
    exact hu.comp _ (decode 1).contDiff.contDiffAt
  · exact fun p hp => spatial (hh p hp) (h p hp).symmetric
  · intro p hp he
    rw [Function.comp_apply,decode_encode one_pos]
    exact ((h p hp).initial he).2
  · intro p hp he
    have hm := axis_data ((h p hp).initial (Or.inl he)).1
    exact ⟨hm.1,hm.2.1⟩
  · intro p hp he
    exact (axis_data ((h p hp).initial (Or.inr he)).1).2.2
  have hc : IsCompact (slab ε V (closedBall x r)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hc' : ContinuousOn (R A T ∘ encode 1) (slab ε V (closedBall x r)) :=
    fun p hp => (R_continuous (h p hp).smoothSymbol.continuousAt (h p hp).continuous).continuousWithinAt
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hc'
  refine ⟨M,fun p hp => ?_⟩
  rw [decoded (h p hp).smooth (hh p hp) (h p hp).equation]
  exact ((R A T (encode 1 p)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hM p hp) (norm_nonneg _))

end Subsidiary

theorem longLeg_tube {K : Set Plane} {V : ℝ} {Q : Slice → Prop}
    (hk : IsCompact K) (h : ∀ p ∈ longLeg V K, ∀ᶠ q in 𝓝 p, Q q) :
    ∃ δ > 0, ∀ p ∈ slab δ V K, Q p := by
  have hc : IsCompact (Icc 0 V ×ˢ K) := isCompact_Icc.prod hk
  let N := interior {z | Q z}
  have hm : ({(0:ℝ)} : Set ℝ) ×ˢ (Icc 0 V ×ˢ K) ⊆ N :=
    fun _ hp => mem_interior_iff_mem_nhds.mpr (h _ hp)
  obtain ⟨U,W,ho,_,h₁,h₂,hs⟩ := generalized_tube_lemma isCompact_singleton hc
    isOpen_interior hm
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (h₁ rfl))
  refine ⟨δ,hδ,fun p hp => interior_subset (hs ⟨hb ?_,h₂ hp.2⟩)⟩
  rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_nonneg hp.1.1]
  exact hp.1.2

namespace Subsidiary

open Metric

variable [FiniteDimensional ℝ F]
variable {A : Slice → Symbol} {T : Slice → Jet F →L[ℝ] F}
    {u : Slice → F} {ε V r : ℝ} {x : Plane}

/-- No positive lower bound on the symmetrizer or global Cauchy
normalization is assumed as part of the homogeneous initial-value data. -/
theorem shrink (hε : 0 < ε) (hr : 0 < r)
    (h : ∀ p ∈ slab ε V (closedBall x r), Patch A T u p) :
    ∃ d ∈ Ioc 0 ε, LocalProblem (B A) (C A) (u ∘ decode 1) d V x r := by
  have ha : ∀ p ∈ longLeg V (closedBall x r), ∀ᶠ q in 𝓝 p, Robust 1 (A q) := by
    intro p hp
    have hz : p.1 = 0 := hp.1
    have hh := h p ⟨by rw [hz];exact left_mem_Icc.mpr hε.le,hp.2⟩
    exact hh.smoothSymbol.continuousAt
      ((robust_open 1).mem_nhds ((hh.initial (.inl hz)).1.robust one_pos))
  obtain ⟨d,hd,hd'⟩ := longLeg_tube (isCompact_closedBall _ _) ha
  have hδ := lt_min hd hε
  exact ⟨min d ε, ⟨hδ,min_le_right _ _⟩, make_local hδ hr
    (fun p hp => h p ⟨⟨hp.1.1,le_trans hp.1.2 (min_le_right _ _)⟩,hp.2⟩)
    (fun p hp => hd' p ⟨⟨hp.1.1,le_trans hp.1.2 (min_le_left _ _)⟩,hp.2⟩)⟩

end Subsidiary

end Chart

end

end NullPenrose.Characteristic.Goursat
