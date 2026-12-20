module

public import NullPenrose.ShearedComplete.D3SkyLipschitz

/-!
# A priori bounds from the physical coframe

The coframe is controlled after subtraction of the linear radial term,
uniformly on all cuts and through the homotopy. Angular differences are
estimated directly in ambient coordinates, allowing a moving break.
-/

@[expose] public section

namespace NullPenrose.ShearedFit.RN.BanachFit

open Filter Topology MeasureTheory Set Matrix
open NullPenrose.Potential NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

noncomputable section

set_option maxHeartbeats 500000

namespace SkyInput

open NullPenrose.Characteristic.Momentum D2.Extension Unconditional

def coframe (S : SkyInput) (t s : ℝ) (x : V3) : Endo :=
  (s + mean S.u) • ContinuousLinearMap.id ℝ V3 + t • S.deviation s x

lemma coframe_initial (S : SkyInput) (s : ℝ) (x : V3) :
    S.coframe 0 s x = (s + mean S.u) • ContinuousLinearMap.id ℝ V3 := by
  rw [coframe,zero_smul,add_zero]

lemma coframe_final (S : SkyInput) (s : ℝ) (x : V3) :
    S.coframe 1 s x = S.atlas.C S.u s x := by
  rw [coframe,one_smul,deviation,Layers.C,Residual.C,Layers.perturbation]
  module

lemma coframe_offset (S : SkyInput) (t s : ℝ) (x : V3) :
    S.coframe t s x - s • ContinuousLinearMap.id ℝ V3 =
      mean S.u • ContinuousLinearMap.id ℝ V3 + t • S.deviation s x := by
  rw [coframe]
  module

lemma coframe_diff (S : SkyInput) (t s : ℝ) (x y : V3) :
    S.coframe t s y - S.coframe t s x = t • (S.deviation s y - S.deviation s x) := by
  rw [coframe,coframe,add_sub_add_left_eq_sub]
  exact (smul_sub ..).symm

/-- A common constant for the fields and their angular Lipschitz bounds. -/
def CoframeBound (S : SkyInput) (C : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ s, 0 ≤ s → ∀ x ∈ S2,
    ‖S.coframe t s x - s • ContinuousLinearMap.id ℝ V3‖ ≤ C ∧
      ∀ y ∈ S2, ‖S.coframe t s y - S.coframe t s x‖ ≤ C * ‖y-x‖

theorem coframe_bound_exists (S : SkyInput) : ∃ C, S.CoframeBound C := by
  obtain ⟨B,H⟩ := amplitude_exists S
  have hu := mean_positive S
  refine ⟨mean S.u + B,fun t ht s hs x hx => ⟨?_,fun y hy => ?_⟩⟩
  · rw [coframe_offset]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hu,ContinuousLinearMap.norm_id,mul_one]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (H.value _ hs _ hx)
  rw [coframe_diff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((H.diff _ hs _ hx _ hy).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu.le) (norm_nonneg _)))

namespace CoframeBound
variable {S : SkyInput} {C : ℝ} (H : S.CoframeBound C)
include H

theorem mean_le : mean S.u ≤ C := by
  have h := (H 0 (left_mem_Icc.mpr zero_le_one) 0 le_rfl _ north_mem_S2).1
  simpa [coframe_initial,norm_smul,Real.norm_eq_abs,abs_of_pos (mean_positive S)] using h

theorem amplitude : S.Amplitude (2*C) := by
  have hc := (mean_positive S).trans_le H.mean_le
  refine ⟨by positivity,fun s hs x hx => ?_,fun s hs x hx y hy => ?_⟩
  · have h₁ := (H 1 (right_mem_Icc.mpr zero_le_one) s hs x hx).1
    have h₀ := (H 0 (left_mem_Icc.mpr zero_le_one) s hs x hx).1
    have hh := norm_sub_le_of_le h₁ h₀
    rw [sub_sub_sub_cancel_right,coframe,coframe,add_sub_add_left_eq_sub,
      one_smul,zero_smul,sub_zero] at hh
    rwa [two_mul]
  have h₁ := (H 1 (right_mem_Icc.mpr zero_le_one) s hs x hx).2 y hy
  rw [coframe_diff,one_smul] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end CoframeBound

/-- A common subcritical gap for all layers, break times and profiles.
Once the amplitude-to-mean ratio is bounded, the gap is independent
of all other parameters. The three linear estimates use one absolute
constant, independent even of that ratio. -/
theorem apriori_uniform :
    ∃ L : ℝ, 0 < L ∧ ∀ R : ℝ, ∃ δ, 0 < δ ∧
      ∀ S : SkyInput, ∀ C : ℝ, S.CoframeBound C → C ≤ R * mean S.u →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ admissible uncharged, hom S t z = z →
        mean S.u ≤ z.1 ∧ z.1 ≤ 2 * mean S.u + L * (t * C) ∧
        ‖z.2‖ ≤ L * (t * C) ∧
        (∀ x, δ ≤ 1 - ‖z.2 x‖^2 / Schwarzschild.dc z.1 ^ 2) ∧
        ‖shift S t z‖ ≤ L * (t * C) / mean S.u := by
  obtain ⟨K,hK,h⟩ := uniform_constants
  refine ⟨2*K,mul_pos two_pos hK,fun R => ?_⟩
  obtain ⟨r,_,hr,h⟩ := h (2*R)
  refine ⟨1-4*r/27,by linarith,?_⟩
  intro S C H hC t ht z hz hf
  have hq : 2*C ≤ 2*R * mean S.u :=
    (mul_le_mul_of_nonneg_left hC two_pos.le).trans_eq (mul_assoc ..).symm
  obtain ⟨ha,hb,hv,hg,hz'⟩ := h S (2*C) H.amplitude hq t ht z hz hf
  rw [show 2 * K * (t * C) = K * (t * (2*C)) by ring]
  refine ⟨ha,hb,hv,fun x => ?_,hz'⟩
  apply sub_le_sub_left
  rw [Schwarzschild.dc_sq]
  have hp := sq_pos_of_pos (hz x).ha
  apply (div_le_iff₀ (by positivity : 0 < 27*z.1^2/4)).mpr
  exact ((pow_le_pow_left₀ (norm_nonneg _) (z.2.norm_coe_le_norm x) 2).trans hg.le).trans_eq
    (by ring)

end SkyInput

end

end NullPenrose.ShearedFit.RN.BanachFit
