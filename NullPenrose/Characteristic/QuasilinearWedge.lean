module

public import NullPenrose.Characteristic.QuasilinearConeFlux

/-!
# Uniqueness inside a narrowing characteristic wedge

The spacetime divergence argument takes place entirely on the original
side of the two faces. No homogeneous extension across them is required.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Quasilinear

open Filter Topology Set Metric
open scoped ContDiff

namespace Propagation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Point → Bilinear F} {A : Axis → Point → (F →L[ℝ] F)}
  {u : Point → F} {p : Point} {L b ε M : ℝ}

theorem regular_speed [FiniteDimensional ℝ F] (hL : 0 < L) (hb : b < L/2)
    (hs : ∀ q ∈ ambient b, Symmetrizes H A q)
    (ha : ∀ q ∈ ambient b, AxisCondition H A (-L) 0 q) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ ambient b, LowerSpeed H A (phase (-L) 0) C q := by
  refine axis_speed hs (neg_ne_zero.mpr hL.ne') ?_ ha
  intro s ht
  simp only [low_zero, high_zero]
  have hs := div_nonneg ht.1 hL.le
  refine ⟨s/L, ⟨by linarith, (div_le_iff₀ hL).mpr (by linarith [ht.2])⟩, ?_⟩
  rw [neg_mul,mul_div_cancel₀ _ hL.ne',add_neg_cancel]

theorem AngularPeriodic.quadratic (hH : AngularPeriodic H) (hu : AngularPeriodic u) :
    AngularPeriodic (Propagation.quadratic H u) := by
  intro q z hz
  simp [Propagation.quadratic, hH q z hz, hu q z hz]

/-- A homogeneous equation on the original wedge with vanishing null
flux suffices for uniqueness on a narrower tube. In particular, one
need not extend the unknown across a characteristic axis. -/
theorem wedge_unique [FiniteDimensional ℝ F] (hL : 0 < L) (hb : b < L/2) (hε : 0 < ε)
    (hs : ∀ q ∈ ambient b, Symmetrizes H A q)
    (hu : ∀ q ∈ ambient b, ContDiffAt ℝ 1 u q)
    (hH : AngularPeriodic H) (hA : ∀ j, AngularPeriodic (A j)) (hp : AngularPeriodic u)
    (hn : NullTrace (quadratic H u) (spatialFlux H A u) L b)
    (ha : ∀ q ∈ ambient b, AxisCondition H A (-L) 0 q)
    (hd : ∀ q ∈ ambient b, q ∈ wedge L b → phase (-L) 0 q < ε →
      ‖residual A u q‖ ≤ M * ‖u q‖) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ ∀ q : Point, q.1 ≤ b →
      -q.1 < L * q.2 0 → L * q.2 0 < q.1 → phase (-L) 0 q ≤ d → u q = 0 := by
  obtain ⟨C,hC,hc⟩ := regular_speed hL hb hs ha
  obtain ⟨d,h₁,h₂,h₃⟩ := uniform_width hε hC b
  have hcomp : IsCompact (ambient b) := isCompact_Icc
  obtain ⟨K,_,hk⟩ := energy_rate hcomp hs M
  let η := cutoff (-C) ε (phase (-L) 0)
  have hh : ContDiff ℝ 1 η := regular_plane_cutoff _ _ _ _
  have hpη : AngularPeriodic η := AngularPeriodic.phase_cutoff _ _ _ _
  have hJ (q : Point) (hq : q ∈ ambient b) (i : Axis) :
      ContDiffAt ℝ 1 (spatialFlux H A u i) q :=
    regular_quadratic ((hs q hq).regular_flux i) (hu q hq)
  have he (q : Point) (hq : q ∈ ambient b) : ContDiffAt ℝ 1 (quadratic H u) q :=
    regular_quadratic (hs q hq).regular (hu q hq)
  have hd' (q : Point) (hq : q ∈ ambient b) (hw : q ∈ wedge L b) :
      divergence (η * quadratic H u) (multiply η (spatialFlux H A u)) q ≤
        (K + 0) * (η * quadratic H u) q := by
    have hu' : 0 ≤ phase (-L) 0 q := by unfold phase; linarith [hw.2.2]
    apply weighted_rate (hs q hq) (hu q hq) hh.contDiffAt (cutoff_nonneg _ _ _)
      (fun _ _ => (hc q hq).inside (regular_phase _ _).contDiffAt hu' ε)
    intro hq'
    exact hk _ hq u (hu q hq)
      (hd q hq hw ((narrow_pos.mp hq').trans_le (shrink_le hC hε hw.1.1)))
  refine ⟨d,h₁,h₂,fun q ht hl hr hφ => ?_⟩
  have ht' : 0 < q.1 := by linarith
  have htq : q.1 ∈ Icc 0 b := ⟨ht'.le,ht⟩
  have hq : 0 < η q := narrow_pos.mpr (hφ.trans_lt (h₃ _ htq))
  have heq := cone_zero (e := η * quadratic H u) hL hb
    (fun y hy => hh.contDiffAt.mul (he y hy))
    (fun y hy i => hh.contDiffAt.mul (hJ y hy i))
    (hpη.prod (hH.quadratic hp)) (fun i => hpη.prod (hH.flux hA hp i))
    hn.multiply hd' (fun y hy => mul_nonneg (cutoff_nonneg _ _ _ _) ((hs y hy).nonneg _))
    ht hl hr
  have hz : q.2 0 ∈ Ioo (-(1/2) : ℝ) (1/2) :=
    ⟨lt_of_mul_lt_mul_left (by linarith : L * -(1/2) < L * q.2 0) hL.le,
      lt_of_mul_lt_mul_left (by linarith : L * q.2 0 < L * (1/2)) hL.le⟩
  obtain ⟨z,hz,h₁,h₂⟩ := shift_inside q.2 hz q.1
  have hqz : translate q z ∈ ambient b :=
    ⟨⟨ht'.le, fun i => (h₁ i).le⟩, ⟨ht,fun i => (h₂ i).le⟩⟩
  have hpq := (hs _ hqz).positive
  rw [hH q z hz] at hpq
  by_contra hne
  exact (mul_pos hq (hpq _ hne)).ne' heq

end Propagation

end NullPenrose.Characteristic.Quasilinear
