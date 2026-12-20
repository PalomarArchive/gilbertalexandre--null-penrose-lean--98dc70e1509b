module

public import NullPenrose.Characteristic.QuasilinearPerturbation
public import NullPenrose.Characteristic.QuasilinearCurrent

/-!
# Freezing the principal operator at the background
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Quasilinear.Wave

open Real Set Filter Topology Metric
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {u w z : Point → F} {p : Point} {a b : ℝ}
variable {D : Set Point} {P : Operator F}

namespace Operator

def frozen (P : Operator F) (u : Point → F) (j : Axis) (p : Point) : Bundle F →L[ℝ] Bundle F :=
  symbol F (P.B (p,u p)) (P.C (p,u p)) j

def frozenWave (P : Operator F) (u w : Point → F) (p : Point) : F :=
  along time (along time w) p -
    spatialPart (P.B (p,u p)) (P.C (p,u p)) w p

theorem frozen_identity (P : Operator F)
    (hu : ContDiffAt ℝ ∞ u p) (hw : ContDiffAt ℝ ∞ w p) :
    P.op (u+w) p - P.op u p =
      P.frozenWave u w p + P.error (u+w) p (-firstJet w p) := by
  simp only [op,frozenWave,error,second_add hu hw,firstJet_add hu hw,Prod.fst_neg,
    Pi.add_apply,show (firstJet w p).1 = w p from rfl,add_neg_cancel_right,spatialPart_add hu hw]
  abel

private theorem jet_value (hw : ContDiffAt ℝ ∞ w p) (v : Point) :
    value (along v (firstJet w) p) = along v w p :=
  (along_linear ((firstJet_smooth_at hw).differentiableAt (by simp)) value v).symm

private theorem jet_speed (hw : ContDiffAt ℝ ∞ w p) (v : Point) :
    speed (along v (firstJet w) p) = along v (along time w) p :=
  (along_linear ((firstJet_smooth_at hw).differentiableAt (by simp)) speed v).symm

private theorem jet_space (hw : ContDiffAt ℝ ∞ w p) (v : Point) (j : Axis) :
    spatial j (along v (firstJet w) p) = along v (along (step j) w) p :=
  (along_linear ((firstJet_smooth_at hw).differentiableAt (by simp)) (spatial j) v).symm

theorem frozen_residual (P : Operator F) (u : Point → F) (hw : ContDiffAt ℝ ∞ w p) :
    Propagation.residual (P.frozen u) (firstJet w) p =
      (along time w p,P.frozenWave u w p,0) := by
  let res := (along time (firstJet w) p -
      (∑ j, symbol F (P.B (p,u p)) (P.C (p,u p)) j (along (step j) (firstJet w) p)))
  change res = _
  refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_))
  · change value res = along time w p
    unfold res
    rw [map_sub,map_sum,jet_value hw]
    simp [symbol_apply,value]
  · change speed res = P.frozenWave u w p
    unfold res
    rw [map_sub,map_sum,jet_speed hw]
    unfold frozenWave spatialPart
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [symbol_apply]
    change P.B (p,u p) i • speed (along (step i) (firstJet w) p) +
      ∑ j, P.C (p,u p) i j • spatial j (along (step i) (firstJet w) p) = _
    simp only [jet_speed hw,jet_space hw]
  change spatial i res = 0
  unfold res
  rw [map_sub,map_sum,jet_space hw,along_comm hw time]
  have he (j : Axis) :
      spatial i (symbol F (P.B (p,u p)) (P.C (p,u p)) j (along (step j) (firstJet w) p)) =
        if j = i then along (step j) (along time w) p else 0 := by
    rw [symbol_apply]
    change (if j = i then speed (along (step j) (firstJet w) p) else 0) = _
    rw [jet_speed hw]
  simp [he]

variable [FiniteDimensional ℝ F]

set_option maxSynthPendingDepth 6 in
theorem Regular.error_bound (h : P.Regular) (hD : IsCompact D)
    (hu : ∀ p ∈ D, ContDiffAt ℝ ∞ u p) (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ D, ∀ y : Bundle F, ‖y‖ ≤ r →
      ‖P.error u p y‖ ≤ K * ‖y‖ := by
  let Q := Function.uncurry (P.error u)
  let B := closedBall (0 : Bundle F) r
  have hc : ContinuousOn (fderiv ℝ Q) (D ×ˢ B) := fun x hx =>
    ((h.error_smooth_at (x := x) (hu x.1 hx.1)).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨M,hM⟩ := (hD.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hc
  refine ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro p hp y hy
  have h₀ := (norm_nonneg y).trans hy
  have hs : Convex ℝ ({p} ×ˢ B) := (convex_singleton p).prod (convex_closedBall _ _)
  have hd : ∀ x ∈ {p} ×ˢ B, DifferentiableAt ℝ Q x := by
    rintro ⟨q,v⟩ ⟨rfl,hv⟩
    exact (h.error_smooth_at (x := (q,v)) (hu q hp)).differentiableAt (by simp)
  have hb : ∀ x ∈ {p} ×ˢ B, ‖fderiv ℝ Q x‖ ≤ max M 1 := by
    rintro x ⟨hx,hx'⟩
    exact (hM x ⟨(singleton_subset_iff.mpr hp) hx,hx'⟩).trans (le_max_left _ _)
  have hh := hs.norm_image_sub_le_of_norm_fderiv_le hd hb
    (x := (p,0)) ⟨rfl,mem_closedBall_self h₀⟩ (y := (p,y)) ⟨rfl,mem_closedBall_zero_iff.mpr hy⟩
  simpa [Q,Prod.norm_def] using hh

theorem Regular.frozen_bound (h : P.Regular) (hD : IsCompact D)
    (hu : ∀ p ∈ D, ContDiffAt ℝ ∞ u p) (hw : ∀ p ∈ D, ContDiffAt ℝ ∞ w p) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ D, P.op (u+w) p = P.op u p →
      ‖P.frozenWave u w p‖ ≤ K * ‖firstJet w p‖ := by
  obtain ⟨r,hr⟩ := hD.exists_bound_of_continuousOn (f := firstJet w)
    (fun p hp => (firstJet_smooth_at (hw p hp)).continuousAt.continuousWithinAt)
  obtain ⟨K,hK,hb⟩ := h.error_bound hD (u := u+w) (fun p hp => (hu p hp).add (hw p hp)) r
  refine ⟨K,hK,fun p hp he => ?_⟩
  have ha := P.frozen_identity (hu p hp) (hw p hp)
  rw [he,sub_self] at ha
  have hc := hb p hp (-firstJet w p) (by rw [norm_neg]; exact hr p hp)
  rw [eq_neg_of_add_eq_zero_left ha.symm,norm_neg]
  rwa [norm_neg] at hc

theorem Regular.residual_bound (h : P.Regular) (hD : IsCompact D)
    (hu : ∀ p ∈ D, ContDiffAt ℝ ∞ u p) (hw : ∀ p ∈ D, ContDiffAt ℝ ∞ w p) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ D, P.op (u+w) p = P.op u p →
      ‖Propagation.residual (P.frozen u) (firstJet w) p‖ ≤ K * ‖firstJet w p‖ := by
  obtain ⟨M,hM,hb⟩ := h.frozen_bound hD hu hw
  refine ⟨max M 1,hM.trans_le (le_max_left _ _),?_⟩
  intro p hp he
  rw [P.frozen_residual u (hw p hp),Prod.norm_def,Prod.norm_def,norm_zero,
    max_eq_left (norm_nonneg _)]
  apply max_le
  · have ht : ‖along time w p‖ ≤ ‖firstJet w p‖ :=
      (norm_fst_le (firstJet w p).2).trans (norm_snd_le (firstJet w p))
    exact ht.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  exact (hb p hp he).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem Regular.perturbation_bound (h : P.Regular) (hD : IsCompact D)
    (hu : ∀ p ∈ D, ContDiffAt ℝ ∞ u p) (r : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ D, ∀ y : Bundle F, ‖y‖ ≤ r → ∀ z,
      ‖(P.perturbation u).R (p,y,z)‖ ≤ K * ‖y‖ + ‖z‖ := by
  obtain ⟨K,hK,hb⟩ := h.error_bound hD hu r
  exact ⟨K,hK,fun p hp y hy z =>
    (norm_add_le (P.error u p y) z).trans (add_le_add (hb p hp y hy) le_rfl)⟩

def frozenWeight (P : Operator F) (u : Point → F) (p : Point) : Bilinear (Bundle F) :=
  energy (P.C (p,u p))

theorem Regular.frozen_symmetrizes (h : P.Regular) (hu : ContDiffAt ℝ ∞ u p)
    (hc : Symmetric (P.C (p,u p))) (hp : Positive (P.C (p,u p))) :
    Propagation.Symmetrizes (P.frozenWeight u) (P.frozen u) p := by
  have hb := h.B.contDiffAt.comp p (contDiffAt_id.prodMk hu)
  have hd := h.C.contDiffAt.comp p (contDiffAt_id.prodMk hu)
  refine ⟨((energy_smooth (F := F)).contDiffAt.comp p hd).of_le (by simp),?_,
    energy_symm (F := F) hc,fun _ hx => energy_pos hp hx,
    fun j x y => energy_principal (P.B (p,u p)) (P.C (p,u p)) j x y⟩
  intro j
  have hs : ContDiff ℝ ∞ (fun x : Space × Coeff => symbol F x.1 x.2 j) :=
    symbol_smooth F contDiff_fst contDiff_snd j
  exact (hs.contDiffAt.comp p (hb.prodMk hd)).of_le (by simp)

end Operator

end NullPenrose.Characteristic.Quasilinear.Wave
