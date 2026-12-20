module

public import NullPenrose.Restart.LayerInvariant

/-!
# Elementwise witnesses for the sharp charged bound
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Layer

theorem exists_sheet {a Q ν T ε : ℝ} (ha : 0 < a) (hQ : 0 ≤ Q) (hν : 0 ≤ ν)
    (hT : 0 < T) (hε : 0 < ε) :
    ∃ (S : ScreenMetric) (p X : Base → ℝ) (m : ℝ),
      S.T = (fun _ => T) ∧ ContDiff ℝ ∞ S.q ∧ ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ X ∧
      (∀ x, p (0,x) = 0) ∧ S.Cross S.intrinsicGauss 0 (fun z => X z ^ 2) p ν ∧
      (∀ η, skyBlock S.q η 0 = a^2 • (1:M2) ∧
        S.rawMeasured 0 p ν η.1 η.2 + Q^2 / S.R (sky η) = 2*m ∧
        ∀ s ∈ Icc 0 T, S.rawVolume (s,sky η) * X (s,sky η) = Q ∧
          0 ≤ S.j η s ∧ S.Jm 0 η s = 0) ∧
      mCharged ν Q a ≤ m ∧ m < mCharged ν Q a + ε ∧
      (m = mCharged ν Q a ↔ ChargedPenrose.ae ν Q ≤ a) := by
  obtain ⟨n,hn⟩ := ((mass_limit (Q:=Q) ha hT hν).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  let L := cylinders ha hT Q ν n
  have ht : L.δ ≤ T := (before_cut ha hT n).le
  let S := L.screen ht
  let m := L.mass Q ν
  have hb : m ∈ screenMasses ν Q a univ := screen_member L ht hQ hν (mem_univ _)
  refine ⟨S,L.trace Q ν,(L.field Q).p,m,rfl,round_smooth L.size_smooth,L.trace_smooth Q ν,
    (L.coulomb_smooth Q).comp contDiff_fst,L.initial_trace Q ν,L.screen_cross ht Q ν,
    ?_,(mass_bound hν hb).1,hn,(mass_bound hν hb).2,?_⟩
  · intro η
    refine ⟨?_,?_,fun s hs => ?_⟩
    · rw [L.screen_block ht,Parameters.size,L.positive_eq le_rfl,L.radius_zero]
      rfl
    · have hh := L.screen_aspect ht Q ν η.1 η.2
      rw [ScreenMetric.chargedAspect,L.screen_potential,L.cut_constant Q ν ht] at hh
      exact hh
    · refine ⟨?_,?_,L.screen_mixed ht η s⟩
      · rw [L.screen_volume]
        exact mul_div_cancel₀ _ (L.size_pos s).ne'
      · rw [L.screen_j ht η hs.1]
        exact L.density_nonneg hs.1
  · intro he
    exact (L.cut_energy Q ν ht).symm.trans (attained ha hT he n)

end Layer

end RN


end

end NullPenrose.ShearedFit
