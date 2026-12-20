module

public import NullPenrose.Characteristic.QuasilinearBarrier

/-!
# A speed estimate from the characteristic flux on one plane

Project along the longitudinal variable, compare the normal matrices
by their Lipschitz estimate and recover the energy by uniform coercivity.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Point → Bilinear F} {A : Axis → Point → (F →L[ℝ] F)}
  {p : Point} {k d a b : ℝ} {l r : Space}

def phase (k d : ℝ) (p : Point) : ℝ := p.1 + k * p.2 0 - d

theorem regular_phase (k d : ℝ) : ContDiff ℝ 1 (phase k d) := by
  unfold phase
  fun_prop

theorem phase_derivative (k d : ℝ) (p w : Point) :
    fderiv ℝ (phase k d) p w = w.1 + k * w.2 0 := by
  let Z : Point →L[ℝ] ℝ := (ContinuousLinearMap.proj 0).comp
    (ContinuousLinearMap.snd ℝ ℝ Space)
  let L := ContinuousLinearMap.fst ℝ ℝ Space + k • Z
  have h : HasFDerivAt (phase k d) L p := L.hasFDerivAt.sub_const d
  rw [h.fderiv]
  rfl

def normal (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (k : ℝ) (p : Point) : Bilinear F := H p - k • flux H A 0 p

theorem phase_speed (z : F) :
    fderiv ℝ (phase k d) p (ray H A p z) = normal H A k p z z := by
  rw [phase_derivative]
  simp [ray, normal, sub_eq_add_neg]

def AxisCondition (H : Point → Bilinear F) (A : Axis → Point → (F →L[ℝ] F))
    (k d : ℝ) (p : Point) : Prop :=
  phase k d p = 0 → ∀ z, 0 ≤ normal H A k p z z

theorem update_box {p : Point} (hp : p ∈ Icc (a,l) (b,r))
    {i : Axis} {z : ℝ} (hz : z ∈ Icc (l i) (r i)) :
    (p.1,Function.update p.2 i z) ∈ Icc (a,l) (b,r) := by
  refine ⟨⟨hp.1.1,fun j => ?_⟩,⟨hp.2.1,fun j => ?_⟩⟩
  · by_cases h : j = i
    · simpa [h] using hz.1
    · simpa [Function.update_of_ne h] using hp.1.2 j
  · by_cases h : j = i
    · simpa [h] using hz.2
    · simpa [Function.update_of_ne h] using hp.2.2 j

theorem project (hp : p ∈ Icc (a,l) (b,r)) (hk : k ≠ 0)
    (hx : ∃ z ∈ Icc (l 0) (r 0), p.1 + k * z = d) :
    ∃ q ∈ Icc (a,l) (b,r), phase k d q = 0 ∧ dist p q ≤ |phase k d p| / |k| := by
  obtain ⟨z,hz,he⟩ := hx
  refine ⟨_, update_box hp hz, by simp [phase, he], ?_⟩
  have h : 0 ≤ |phase k d p| / |k| := by positivity
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨by simpa using h,(dist_pi_le_iff h).mpr (fun j => ?_)⟩
  by_cases hj : j = 0
  · subst j
    change dist (p.2 0) (Function.update p.2 0 z 0) ≤ _
    rw [Function.update_self, Real.dist_eq, le_div_iff₀ (abs_pos.mpr hk), ← abs_mul]
    exact le_of_eq (congrArg abs (by unfold phase; rw [← he]; ring))
  · simpa [Function.update_of_ne hj] using h

/-- Smoothness of the energy forms upgrades the causal flux on a single
axis to the linear lower speed bound throughout a compact rectangle. -/
theorem axis_speed [FiniteDimensional ℝ F]
    (hs : ∀ p ∈ Icc (a,l) (b,r), Symmetrizes H A p) (hk : k ≠ 0)
    (hx : ∀ t ∈ Icc a b, ∃ z ∈ Icc (l 0) (r 0), t + k * z = d)
    (ha : ∀ p ∈ Icc (a,l) (b,r), AxisCondition H A k d p) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc (a,l) (b,r), LowerSpeed H A (phase k d) C p := by
  have hc : LocallyLipschitzOn (Icc (a,l) (b,r)) (normal H A k) := by
    intro p hp
    have hn : ContDiffAt ℝ 1 (normal H A k) p :=
      (hs p hp).regular.sub ((contDiffAt_const (c := k)).smul ((hs p hp).regular_flux 0))
    obtain ⟨K,D,hD,h⟩ := hn.exists_lipschitzOnWith
    exact ⟨K,D,mem_nhdsWithin_of_mem_nhds hD,h⟩
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨C,hC,hd⟩ := dominates isCompact_Icc hs
    (m := fun _ => (K : ℝ) / |k|) continuousOn_const
  refine ⟨C,hC,fun p hp z => ?_⟩
  obtain ⟨q,hq,he,hpq⟩ := project hp hk (hx p.1 ⟨hp.1.1,hp.2.1⟩)
  have hn := ha q hq he z
  have hb := (hK.dist_le_mul q hq p hp).trans
    (mul_le_mul_of_nonneg_left ((dist_comm q p).le.trans hpq) K.coe_nonneg)
  rw [dist_eq_norm] at hb
  have hh : normal H A k q z z - normal H A k p z z ≤
      |phase k d p| * (C * H p z z) := by
    calc
      _ = (normal H A k q - normal H A k p) z z := rfl
      _ ≤ ‖normal H A k q - normal H A k p‖ * ‖z‖ * ‖z‖ := bilinear_bound _ _ _
      _ ≤ (K * (|phase k d p| / |k|)) * ‖z‖ * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (norm_nonneg _)
      _ = |phase k d p| * (K / |k| * ‖z‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd p hp z) (abs_nonneg _)
  rw [phase_speed]
  linarith only [hn,hh]

end Propagation

end NullPenrose.Characteristic.Quasilinear
