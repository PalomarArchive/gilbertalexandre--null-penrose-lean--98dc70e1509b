module

public import NullPenrose.Characteristic.QuasilinearWaveTrace

/-!
# Uniqueness for the coupled subsidiary wave system

The homogeneous lower-order terms may couple the complete first jet.
The null flux argument gives a single width over the full time interval.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Wave

open Propagation

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : Point → F} {B : Point → Space} {C : Point → Coeff}
  {R : Point → Bundle F →L[ℝ] F} {D : Set Point} {p : Point} {L b ε : ℝ}

def homogeneous (B : Point → Space) (C : Point → Coeff)
    (R : Point → Bundle F →L[ℝ] F) (w : Point → F) (p : Point) : Prop :=
  along Wave.time (along Wave.time w) p - spatialPart (B p) (C p) w p = R p (firstJet w p)

theorem homogeneous.residual (he : homogeneous B C R w p) (hw : ContDiffAt ℝ ∞ w p) :
    Propagation.residual (matrixAt F B C) (firstJet w) p =
      (along Wave.time w p, R p (firstJet w p), 0) := by
  let P : Operator F := ⟨fun z => B z.1,fun z => C z.1,fun _ => 0⟩
  have h := P.frozen_residual 0 hw
  change P.frozenWave 0 w p = _ at he
  rw [he] at h
  exact h

theorem homogeneous_bound (hc : IsCompact D) (hR : ContinuousOn R D)
    (hw : ∀ p ∈ D, ContDiffAt ℝ ∞ w p) (B : Point → Space) (C : Point → Coeff) :
    ∃ M : ℝ, ∀ p ∈ D, homogeneous B C R w p →
      ‖Propagation.residual (matrixAt F B C) (firstJet w) p‖ ≤ M * ‖firstJet w p‖ := by
  obtain ⟨M,h⟩ := hc.exists_bound_of_continuousOn hR
  refine ⟨max 1 M, fun p hp he => ?_⟩
  rw [he.residual (hw p hp),Prod.norm_def,Prod.norm_def,norm_zero]
  have ht : ‖along Wave.time w p‖ ≤ ‖firstJet w p‖ :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact max_le (ht.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)))
    (max_le (((R p).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((h p hp).trans (le_max_right _ _)) (norm_nonneg _))) (by positivity))

theorem angular_jet (hw : AngularPeriodic w) : AngularPeriodic (firstJet w) := by
  intro p z hz
  let q : Point := (0,fun i => z i)
  have hs (x : Point) : x + q = translate x z := Prod.ext (add_zero _) rfl
  have he : fderiv ℝ w (translate p z) = fderiv ℝ w p := by
    rw [← hs,← fderiv_comp_add_right,show (fun x => w (x+q)) = w from
      funext fun x => by rw [hs,hw x z hz]]
  simp only [firstJet,along,he,hw p z hz]

/-- Principal coefficients can be those of the evolved metric. The
lower-order coupling acts on the entire first jet. -/
structure Subsidiary (B : Point → Space) (C : Point → Coeff)
    (R : Point → Bundle F →L[ℝ] F) (w : Point → F) (L b ε : ℝ) : Prop where
  time : 0 < b
  period : b < L/2
  width : 0 < ε
  regular : ∀ p ∈ ambient b, ContDiffAt ℝ 1 B p ∧ ContDiffAt ℝ 1 C p
  smooth : ∀ p : Point, p.1 ∈ Icc 0 b → ContDiffAt ℝ ∞ w p
  lower : ContinuousOn R (ambient b)
  spatial : ∀ p ∈ ambient b, Symmetric (C p) ∧ Positive (C p)
  angular : AngularPeriodic B ∧ AngularPeriodic C ∧ AngularPeriodic w
  data : ∀ k, k = -L ∨ k = L → ZeroLeg w b k
  null : ∀ k, k = -L ∨ k = L → ∀ q : Point, q.1 ∈ Icc 0 b →
    q.1 + k * q.2 0 = 0 → NullCovector (B q) (C q) k
  equation : ∀ q ∈ ambient b, q ∈ wedge L b → (q.1 - L*q.2 0)/2 ≤ ε →
    homogeneous B C R w q

theorem Subsidiary.interior [FiniteDimensional ℝ F] (h : Subsidiary B C R w L b ε) :
    ∃ d : ℝ, 0 < d ∧ d < 2*ε ∧ ∀ q : Point, q.1 ≤ b →
      -q.1 < L * q.2 0 → L * q.2 0 < q.1 → phase (-L) 0 q ≤ d → firstJet w q = 0 := by
  have hL : 0 < L := by linarith [h.time,h.period]
  have hB := h.angular.1
  have hC := h.angular.2.1
  have hp := h.angular.2.2
  have hH : AngularPeriodic (energyAt F C) := by
    intro q z hz
    simp [energyAt,hC q z hz]
  have hA (i : Axis) : AngularPeriodic (matrixAt F B C i) := by
    intro q z hz
    simp [matrixAt,hB q z hz,hC q z hz]
  have hw (q : Point) (hq : q ∈ ambient b) : ContDiffAt ℝ ∞ w q :=
    h.smooth q (slab_time hq)
  obtain ⟨M,hm⟩ := homogeneous_bound (slab_compact _ _ _) h.lower hw B C
  have hn := wave_null_trace hL h.time (fun q hq => (h.smooth q hq).differentiableAt
    (by simp)) h.data h.null
  refine wedge_unique (M := M) hL h.period (mul_pos (by norm_num) h.width)
    (fun q hq => regular_waves F (h.regular q hq).1 (h.regular q hq).2
      (h.spatial q hq).1 (h.spatial q hq).2)
    (fun q hq => (firstJet_smooth_at (hw q hq)).of_le (by simp))
    hH hA (angular_jet hp) hn ?_ ?_
  · intro q hq
    apply axis_condition F (h.spatial q hq).1 (h.spatial q hq).2
    intro hz
    exact (h.null _ (Or.inl rfl) q (slab_time hq) (by simpa [phase] using hz)).le
  intro q hq hw hφ
  exact hm q hq (h.equation q hq hw (by unfold phase at hφ; linarith))

/-- Vanishing of the gauge fields on a full compact one-sided slab.
The only trace data imposed are the values on the two legs. -/
theorem Subsidiary.gauge_unique [FiniteDimensional ℝ F] (h : Subsidiary B C R w L b ε) :
    ∃ ε' ∈ Ioo 0 ε, ∀ q : Point, q.1 ≤ b → 0 ≤ (q.1 + L*q.2 0)/2 →
      (q.1 - L*q.2 0)/2 ∈ Icc 0 ε' → w q = 0 := by
  obtain ⟨d,hd,hd',hi⟩ := h.interior
  refine ⟨d/2, ⟨by linarith,by linarith⟩,fun q ht hv hu => ?_⟩
  have hq : q.1 ∈ Icc 0 b := ⟨by linarith [hu.1],ht⟩
  rcases hv.eq_or_lt with hv | hv
  · exact h.data _ (Or.inr rfl) q hq (by linarith)
  rcases hu.1.eq_or_lt with hx | hx
  · exact h.data _ (Or.inl rfl) q hq (by linarith)
  exact congrArg Prod.fst (hi q ht (by linarith) (by linarith)
    (by unfold phase; linarith [hu.2]))

end Wave

end NullPenrose.Characteristic.Quasilinear
