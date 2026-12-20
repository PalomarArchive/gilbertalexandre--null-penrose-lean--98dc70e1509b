module

public import NullPenrose.Characteristic.QuasilinearCylinder

/-!
# The two characteristic domain estimates

Two cutoffs bound the exterior of the future quadrant on one period.
A one-sided shrinking cutoff bounds the region of gauge uniqueness.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Point → Bilinear F} {A : Axis → Point → (F →L[ℝ] F)}
  {u : Point → F} {p : Point} {x : Space}
  {b L t M C D ε : ℝ}

def exterior (L : ℝ) (p : Point) : Prop :=
  p.1 < L * p.2 0 ∧ p.1 < L * (1 - p.2 0)

def exteriorWeight (L C D : ℝ) : Point → ℝ :=
  cutoff C 0 (phase (-L) 0) * cutoff D 0 (phase L L)

theorem exterior_nonneg (L C D : ℝ) (p : Point) : 0 ≤ exteriorWeight L C D p :=
  mul_nonneg (cutoff_nonneg _ _ _ _) (cutoff_nonneg _ _ _ _)

theorem mul_pos_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h => ⟨pos_of_mul_pos_left h hb,pos_of_mul_pos_right h ha⟩,fun h => mul_pos h.1 h.2⟩

theorem exterior_pos : 0 < exteriorWeight L C D p ↔ exterior L p := by
  rw [exteriorWeight, Pi.mul_apply, mul_pos_iff_of_nonneg (cutoff_nonneg _ _ _ _)
    (cutoff_nonneg _ _ _ _), outside_pos, outside_pos]
  unfold phase exterior
  exact and_congr (by constructor <;> intro h <;> linarith)
    (by constructor <;> intro h <;> linarith)

theorem regular_plane_cutoff (k d C ε : ℝ) : ContDiff ℝ 1 (cutoff C ε (phase k d)) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    regular_cutoff (regular_phase k d).contDiffAt C ε

theorem exterior_admissible
    (h₁ : LowerSpeed H A (phase (-L) 0) C p)
    (h₂ : LowerSpeed H A (phase L L) D p)
    (hw : 0 < exteriorWeight L C D p) : Admissible H A (exteriorWeight L C D) 0 p := by
  rw [exteriorWeight, Pi.mul_apply, mul_pos_iff_of_nonneg (cutoff_nonneg _ _ _ _)
    (cutoff_nonneg _ _ _ _), outside_pos, outside_pos] at hw
  exact Admissible.product (regular_plane_cutoff _ _ _ _).contDiffAt
    (regular_plane_cutoff _ _ _ _).contDiffAt (cutoff_nonneg _ _ _ _)
    (cutoff_nonneg _ _ _ _) (h₁.outside (regular_phase _ _).contDiffAt hw.1)
    (h₂.outside (regular_phase _ _).contDiffAt hw.2)

theorem exterior_z (hL : 0 < L) (ht : 0 ≤ p.1) (hp : exterior L p) :
    p.2 0 ∈ Ioo (0 : ℝ) 1 := by
  have h₁ := pos_of_mul_pos_right (ht.trans_lt hp.1) hL.le
  have h₂ := pos_of_mul_pos_right (ht.trans_lt hp.2) hL.le
  exact ⟨h₁, sub_pos.mp h₂⟩

theorem exterior_vanish_ends (hp : p ∈ slab b 0 1) (hb : p.2 0 = 0 ∨ p.2 0 = 1) :
    exteriorWeight L C D p = 0 := by
  have ht := (slab_time hp).1
  apply le_antisymm _ (exterior_nonneg _ _ _ _)
  rw [← not_lt, exterior_pos]
  rintro ⟨h₁,h₂⟩
  rcases hb with hh | hh
  · exact ht.not_gt (by simpa [hh] using h₁)
  exact ht.not_gt (by simpa [hh] using h₂)

/-- On one longitudinal period the complement of the wrapped quadrant
lies between its two null faces. A product of the two cutoffs controls
the exterior without a propagation assumption across the period seam. -/
theorem Cylinder.exterior [FiniteDimensional ℝ F] (h : Cylinder H A u b 0 1)
    (hL : 0 < L) (hb : b ≤ L)
    (hu : ∀ p ∈ slab b 0 1, AxisCondition H A (-L) 0 p)
    (hv : ∀ p ∈ slab b 0 1, AxisCondition H A L L p)
    (hd : ∀ p ∈ slab b 0 1, Propagation.exterior L p → u p ≠ 0 →
      ‖residual A u p‖ ≤ M * ‖u p‖)
    (ht : t ∈ Icc 0 b) (hp : Propagation.exterior L (t,x)) : u (t,x) = 0 := by
  obtain ⟨C,_,hc⟩ := axis_speed h.symmetric (neg_ne_zero.mpr hL.ne') (d := 0) (by
    intro s hs
    simp only [low_zero,high_zero]
    refine ⟨s/L, ⟨div_nonneg hs.1 hL.le, (div_le_one hL).mpr (hs.2.trans hb)⟩, ?_⟩
    rw [neg_mul, mul_div_cancel₀ _ hL.ne', add_neg_cancel]) hu
  obtain ⟨D,_,hd'⟩ := axis_speed h.symmetric hL.ne' (d := L) (by
    intro s hs
    simp only [low_zero,high_zero]
    have hs₁ := div_nonneg hs.1 hL.le
    have hs₂ := (div_le_one hL).mpr (hs.2.trans hb)
    refine ⟨1-s/L, ⟨by linarith, by linarith⟩, ?_⟩
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hL.ne']
    ring) hv
  exact h.vanish (η := exteriorWeight L C D)
    ((regular_plane_cutoff _ _ _ _).mul (regular_plane_cutoff _ _ _ _))
    (exterior_nonneg _ _ _) ((AngularPeriodic.phase_cutoff _ _ _ _).prod
      (AngularPeriodic.phase_cutoff _ _ _ _))
    (fun _ hq hz => Or.inl (exterior_vanish_ends hq hz))
    (fun q hq hq' _ => exterior_admissible (hc q hq) (hd' q hq) hq')
    (fun q hq hq' => hd q hq (exterior_pos.mp hq'))
    ht (exterior_z hL ht.1 hp) (exterior_pos.mpr hp)

theorem shrink_le (hC : 0 < C) (hε : 0 < ε) (ht : 0 ≤ t) :
    ε * Real.exp (-C * t) ≤ ε :=
  mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le) ht))

theorem narrow_range (hL : 0 < L) (hb : b < L/2) (hεL : ε ≤ L/2)
    (ht : p.1 ∈ Icc 0 b) (hu : phase (-L) 0 p ∈ Ico 0 ε) :
    p.2 0 ∈ Ioo (-(1/2) : ℝ) (1/2) := by
  unfold phase at hu
  exact ⟨lt_of_mul_lt_mul_left (by linarith [ht.1,hu.2] :
    L * -(1/2) < L * p.2 0) hL.le, lt_of_mul_lt_mul_left
      (by linarith [ht.2,hu.1] : L * p.2 0 < L * (1/2)) hL.le⟩

/-- Cauchy uniqueness for the zero-extended subsidiary system in a
narrower one-sided tube. Smoothness of the evolved coefficients is used
to obtain the speed constant directly from their values on the axis. -/
theorem Cylinder.narrow [FiniteDimensional ℝ F]
    (h : Cylinder H A u b (-(1/2)) (1/2))
    (hL : 0 < L) (hb : b < L/2) (hε : 0 < ε) (hεL : ε ≤ L/2)
    (hu : ∀ p ∈ slab b (-(1/2)) (1/2), AxisCondition H A (-L) 0 p)
    (he : ∀ p ∈ slab b (-(1/2)) (1/2), phase (-L) 0 p < 0 → u p = 0)
    (hd : ∀ p ∈ slab b (-(1/2)) (1/2), phase (-L) 0 p ∈ Ico 0 ε → u p ≠ 0 →
      ‖residual A u p‖ ≤ M * ‖u p‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Point, p.1 ∈ Icc 0 b →
      phase (-L) 0 p ∈ Ico 0 (ε * Real.exp (-C * p.1)) → u p = 0 := by
  obtain ⟨C,hC,hc⟩ := axis_speed h.symmetric (neg_ne_zero.mpr hL.ne') (d := 0) (by
    intro s hs
    simp only [low_zero, high_zero]
    have hs₁ := div_nonneg hs.1 hL.le
    refine ⟨s/L, ⟨by linarith, (div_le_iff₀ hL).mpr (by linarith [hs.2])⟩, ?_⟩
    rw [neg_mul, mul_div_cancel₀ _ hL.ne', add_neg_cancel]) hu
  let η := cutoff (-C) ε (phase (-L) 0)
  have hs (q : Point) (hq : q ∈ slab b (-(1/2)) (1/2)) (hm : 0 < η q) :
      phase (-L) 0 q < ε :=
    (narrow_pos.mp hm).trans_le (shrink_le hC hε (slab_time hq).1)
  have hend (q : Point) (hq : q ∈ slab b (-(1/2)) (1/2))
      (hz : q.2 0 = -(1/2) ∨ q.2 0 = 1/2) : η q = 0 ∨ u q = 0 := by
    apply or_iff_not_imp_right.mpr
    intro hne
    apply le_antisymm _ (cutoff_nonneg _ _ _ _)
    by_contra! hm
    have hx := narrow_range hL hb hεL (slab_time hq)
      ⟨le_of_not_gt (mt (he q hq) hne), hs _ hq hm⟩
    exact hz.elim hx.1.ne' hx.2.ne
  refine ⟨C,hC,fun p ht hp => ?_⟩
  have h' : phase (-L) 0 p ∈ Ico 0 ε :=
    ⟨hp.1,hp.2.trans_le (shrink_le hC hε ht.1)⟩
  exact h.vanish (η := η) (regular_plane_cutoff _ _ _ _) (cutoff_nonneg _ _ _)
    (AngularPeriodic.phase_cutoff _ _ _ _) hend
    (fun q hq _ hne => (hc q hq).inside (regular_phase _ _).contDiffAt
      (le_of_not_gt (mt (he q hq) hne)) ε)
    (fun q hq hm hne => hd q hq ⟨le_of_not_gt (mt (he q hq) hne),hs q hq hm⟩ hne)
    ht (narrow_range hL hb hεL ht h') (narrow_pos.mpr hp.2)

/-- Uniform width on a fixed compact time interval. -/
theorem uniform_width (hε : 0 < ε) (hC : 0 < C) (b : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ ∀ t ∈ Icc 0 b, d < ε * Real.exp (-C * t) := by
  let w := ε * Real.exp (-C * max 0 b)
  have hw : 0 < w := mul_pos hε (Real.exp_pos _)
  refine ⟨w/2,half_pos hw,(half_lt_self hw).trans_le
    (shrink_le hC hε (le_max_left _ _)),fun t ht => ?_⟩
  exact (half_lt_self hw).trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (ht.2.trans (le_max_right _ _)) (neg_nonpos.mpr hC.le))) hε.le)

end Propagation

end NullPenrose.Characteristic.Quasilinear
