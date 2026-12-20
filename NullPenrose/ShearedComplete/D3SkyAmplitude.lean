module

public import NullPenrose.ShearedComplete.D3SkyNorm

/-!
# A uniform angular norm for the interpolated coframe

The bound uses the coframe itself, so cancellations between the layers
are retained. The radius of support and the number of layers do not
enter the estimate.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

open D2.Extension Unconditional NullPenrose.Characteristic.Momentum

/-- Difference between the given coframe and the round starting coframe. -/
def deviation (S : SkyInput) (s : ℝ) (x : V3) : Endo :=
  S.atlas.perturbation s x + (S.u x - mean S.u) • ContinuousLinearMap.id ℝ V3

/-- Uniform angular size and Lipschitz bounds on each cut. -/
structure Amplitude (S : SkyInput) (B : ℝ) : Prop where
  pos : 0 < B
  value : ∀ s, 0 ≤ s → ∀ x ∈ S2, ‖S.deviation s x‖ ≤ B
  diff : ∀ s, 0 ≤ s → ∀ x ∈ S2, ∀ y ∈ S2, ‖S.deviation s y - S.deviation s x‖ ≤ B * ‖y-x‖

def TestBound (T : Arg → Endo →ₗ[ℝ] ℝ) (C : ℝ) :=
  (∀ p : Arg × Endo, ‖p‖ ≤ 1 → |T p.1 p.2| ≤ C) ∧
  (∀ p q : Arg × Endo, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 →
    |T q.1 q.2 - T p.1 p.2| ≤ C * ‖q-p‖)

lemma test_bound {T : Arg → Endo →ₗ[ℝ] ℝ}
    (h : ContDiff ℝ 2 (fun p : Arg × Endo => T p.1 p.2)) :
    ∃ C, 0 < C ∧ TestBound T C := by
  let X := Arg × Endo
  have hs := isCompact_closedBall (0:X) 1
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn
    (h.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max (max C D) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_,?_⟩
  · intro p hp
    rw [← Real.norm_eq_abs]
    exact (hC p (by rwa [Metric.mem_closedBall,dist_zero_right])).trans
      ((le_max_left C D).trans (le_max_left _ _))
  intro p q hp hq
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall (0:X) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => h.differentiable (by norm_num) y)
    (fun y hy => (hD y hy).trans ((le_max_right C D).trans (le_max_left _ _)))
    (by rwa [Metric.mem_closedBall,dist_zero_right])
    (by rwa [Metric.mem_closedBall,dist_zero_right])

namespace Amplitude

variable {S : SkyInput} {B C s : ℝ} {p q : Arg}
    (H : Amplitude S B) (hs : 0 ≤ s) (hp : IsUnit p) (hq : IsUnit q)

def arg (S : SkyInput) (B s : ℝ) (p : Arg) : Arg × Endo :=
  (p, B⁻¹ • S.deviation s p.1)

include H hs hp

lemma unit_arg : ‖arg S B s p‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le hp.bound ?_
  change ‖B⁻¹ • S.deviation s p.1‖ ≤ 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr H.pos)]
  exact (inv_mul_le_iff₀ H.pos).mpr (by rw [mul_one]; exact H.value _ hs _ hp.1)

include hq in
lemma diff_arg : ‖arg S B s q - arg S B s p‖ ≤ ‖q-p‖ := by
  rw [Prod.norm_def]
  refine max_le le_rfl ?_
  change ‖B⁻¹ • S.deviation s q.1 - B⁻¹ • S.deviation s p.1‖ ≤ _
  have e : B⁻¹ • S.deviation s q.1 - B⁻¹ • S.deviation s p.1 =
      B⁻¹ • (S.deviation s q.1 - S.deviation s p.1) :=
    (smul_sub B⁻¹ (S.deviation s q.1) (S.deviation s p.1)).symm
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr H.pos)]
  apply (inv_mul_le_iff₀ H.pos).mpr
  refine (H.diff _ hs _ hp.1 _ hq.1).trans (mul_le_mul_of_nonneg_left ?_ H.pos.le)
  exact (le_max_left _ _).trans_eq (Prod.norm_def (q-p)).symm

variable {T : Arg → Endo →ₗ[ℝ] ℝ} (hT : TestBound T C)

include hT

lemma eval_bound : |T p (S.deviation s p.1)| ≤ C * B := by
  have h := hT.1 _ (H.unit_arg hs hp)
  simp only [arg,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr H.pos)] at h
  rw [mul_comm]
  exact (inv_mul_le_iff₀ H.pos).mp h

include hq in
lemma diff_bound (hC : 0 ≤ C) :
    |T q (S.deviation s q.1) - T p (S.deviation s p.1)| ≤ C * B * ‖q-p‖ := by
  have h := (hT.2 _ _ (H.unit_arg hs hp) (H.unit_arg hs hq)).trans
    (mul_le_mul_of_nonneg_left (H.diff_arg hs hp hq) hC)
  simp only [arg,map_smul,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr H.pos)] at h
  rw [mul_comm C B,mul_assoc]
  exact (inv_mul_le_iff₀ H.pos).mp h

end Amplitude

lemma TestBound.mono {T : Arg → Endo →ₗ[ℝ] ℝ} {C D : ℝ}
    (h : TestBound T C) (h' : C ≤ D) : TestBound T D :=
  ⟨fun p hp => (h.1 p hp).trans h',fun p q hp hq =>
    (h.2 p q hp hq).trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))⟩

structure ProbeBound (P : Probe) (C : ℝ) : Prop where
  pos : 0 < C
  first : TestBound P.I C
  second : TestBound P.J C

lemma probe_bound (P : Probe) : ∃ C, ProbeBound P C := by
  obtain ⟨C,hC,hc⟩ := test_bound P.hI
  obtain ⟨D,_,hd⟩ := test_bound P.hJ
  exact ⟨max C D,hC.trans_le (le_max_left _ _),hc.mono (le_max_left _ _),
    hd.mono (le_max_right _ _)⟩

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
