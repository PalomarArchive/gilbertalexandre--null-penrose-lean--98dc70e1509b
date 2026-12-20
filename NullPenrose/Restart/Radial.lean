module

public import NullPenrose.Restart.Tight
public import NullPenrose.ShearedComplete.SchwarzschildData

/-!
# The radial charged equality case

Subtracting the radial electric energy preserves the optical equations,
the dominant energy inequality and the angular momentum constraint.
This reduces all curvature terms except the pressure source to the
uncharged radial identities.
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

variable {S : Physical} {H : V3 → ℝ} {A : Current} {Q ν s : ℝ}

namespace Radial

variable (h : Radial S H Q)
include h

/-- The same coframe, momentum and pressure with the pure radial Maxwell
contribution removed from the transverse energy density. -/
def vacuum (h : Radial S H Q) : Physical where
  toPolar := S.toPolar
  W := S.W
  Jm := S.Jm
  e _ _ := 0
  p := S.p
  hW := S.hW
  he := continuous_const
  hpc := S.hpc
  hp := S.hp
  cone := by
    intro ω t ht
    have hh := (S.cone ω t ht).2
    rw [h.j_zero ω ht.1] at hh ⊢
    exact ⟨le_rfl,by simpa only [mul_zero,zero_mul] using hh⟩
  momentum := S.momentum

theorem vacuum_radial : h.vacuum.Radial :=
  ⟨h.delay,h.initial,h.pressure,h.connection,fun _ _ _ => rfl⟩

theorem metric (ω : Angle) (hs : 0 ≤ s) :
    (E (S.X ω) s)ᵀ * E (S.X ω) s = (s + S.aC)^2 • (1 : M2) :=
  h.vacuum_radial.metric ω hs

theorem theta (ω : Angle) (hs : 0 ≤ s) :
    Matrix.trace (expansion (S.X ω) s) = 2 / (s + S.aC) :=
  h.vacuum_radial.theta ω hs

theorem current (ω : Angle) (hm : s ∈ Icc 0 (S.X ω).T) : components S.Jm ω s = 0 :=
  h.vacuum_radial.current ω hm

lemma outer_cost (ω : Angle) : S.outerCost ω = 0 := h.vacuum_radial.outer_cost ω

lemma cost (ω : Angle) (hm : s ∈ Icc 0 (S.X ω).T) : S.cost ω s = Q ^ 2 / (s + S.aC) ^ 2 := by
  have hp := add_pos_of_nonneg_of_pos hm.1 S.aC_pos
  rw [Physical.cost,h.connection ω s hm]
  change (P _ (0:Plane) 0 ^ 2 + P _ (0:Plane) 1 ^ 2) / _ + _ * S.e s (sky ω) = _
  rw [h.energy ω s hm,h.radius ω hm.1]
  simp [P]
  field_simp

lemma ray (ω : Angle) :
    S.rayEnergy ω + H (sky ω) / ((S.X ω).T + (S.X ω).u) = S.aC + Q ^ 2 / S.aC := by
  have he : (∫ s in (0:ℝ)..(S.X ω).T, S.cost ω s) =
      ∫ s in (0:ℝ)..(S.X ω).T, Q ^ 2 / (s + S.aC) ^ 2 :=
    intervalIntegral.integral_congr_Ioo_of_le (S.X ω).hT.le
      (fun _ hs => h.cost ω (Ioo_subset_Icc_self hs))
  rw [Physical.rayEnergy,Physical.flatPrice,h.pressure _ (nVec_dot_self _ _),
    h.outer_cost,h.delay,h.tail,he,restart_integral S.aC_pos (S.X ω).hT.le,
    add_comm S.aC (S.X ω).T]
  ring

theorem observation (ν : ℝ) : 2 * observed S H ν = phiQ ν Q S.aC := by
  have hc : Continuous fun ω => H (sky ω) / ((S.X ω).T + (S.X ω).u) := by
    simp_rw [h.tail]
    exact continuous_const.div ((Current.T_cont S).add (Current.u_cont S))
      fun ω => (S.X ω).hTu.ne'
  rw [measured_balance,Physical.Estar2,surcharge,← integral_add S.energy_integrable
    (integrable_skyProb hc.continuousOn), surplus,h.volume]
  simp_rw [h.ray]
  rw [integral_const,probReal_univ,one_smul,phiQ]
  ring

theorem equality (horizon : ChargedPenrose.ae ν Q ≤ S.aC) :
    observed S H ν = mCharged ν Q S.aC := by
  rw [mCharged,bStar,max_eq_left horizon,← h.observation]
  ring


lemma cross (ν : ℝ) (ω : Angle) (hs : 0 ≤ s) (ht : s < (S.X ω).T) :
    S.fitted.cross ν s ω.1 ω.2 =
      h.vacuum.fitted.cross ν s ω.1 ω.2 + Q ^ 2 / (s + S.aC) ^ 2 := by
  have hp := add_pos_of_nonneg_of_pos hs S.aC_pos
  have hm : s ∈ Icc 0 (S.X ω).T := ⟨hs,ht.le⟩
  have hT := ht.le.trans (S.graph ω).le
  have he : S.fitted.innerMatter s ω.1 ω.2 = (Q / (s + S.aC) ^ 2) ^ 2 := by
    rw [S.fitted.innerMatter_eq _ _ ⟨hs,hT⟩]
    exact (ite_eq_left hT).trans (h.energy ω s hm)
  have hg : S.fitted.gauss s ω.1 ω.2 = 1 / (s + S.aC) ^ 2 :=
    h.vacuum_radial.gauss ω hs ht
  have hd : S.fitted.divergence S.fitted.torsion s ω.1 ω.2 = 0 :=
    h.vacuum_radial.divergence ω hs ht
  have hr : S.fitted.rad s ω.1 ω.2 = s + S.aC := h.vacuum_radial.level_radius ω hm
  have hz : S.fitted.J S.fitted.torsion (s,sky ω) = 0 := h.vacuum_radial.torsion_zero ω hm
  have hc : h.vacuum.fitted.cross ν s ω.1 ω.2 = -1 - 3 * ν * (s + S.aC)^2 :=
    h.vacuum_radial.cross ν ω hs ht
  rw [hc,FittedMomentumCone.cross,hr,hg,hd,he]
  unfold sky at hz
  simp only [GraphCoframe.square,hz,zero_dotProduct,zero_div]
  field_simp
  ring

lemma scaled (ν : ℝ) (ω : Angle) (hs : s ∈ Icc 0 (S.X ω).T) :
    S.fitted.scaledPressure ν s ω.1 ω.2 =
      -s - ν * (s + S.aC)^3 + ν * S.aC^3 + Q ^ 2 * (1 / S.aC - 1 / (S.aC + s)) := by
  have hv : IntervalIntegrable (fun t => h.vacuum.fitted.cross ν t ω.1 ω.2)
      MeasureTheory.volume 0 s :=
    ((FittedMomentumCone.cross_cont h.vacuum.fitted_smooth ν).slice _ _).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun t => Q ^ 2 / (t + S.aC) ^ 2)
      MeasureTheory.volume 0 s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1 (continuousOn_const.div
      ((continuousOn_id.add continuousOn_const).pow 2)
      (fun t (ht : t ∈ Icc 0 s) => pow_ne_zero _ (add_pos_of_nonneg_of_pos ht.1 S.aC_pos).ne'))
  have he : (∫ t in (0:ℝ)..s, S.fitted.cross ν t ω.1 ω.2) =
      ∫ t in (0:ℝ)..s, h.vacuum.fitted.cross ν t ω.1 ω.2 + Q ^ 2 / (t + S.aC) ^ 2 :=
    intervalIntegral.integral_congr_Ioo_of_le hs.1
      (fun _ ht => h.cross _ _ ht.1.le (ht.2.trans_le hs.2))
  have ha : h.vacuum.fitted.scaledPressure ν s ω.1 ω.2 =
      -s - ν * (s + S.aC)^3 + ν * S.aC^3 := h.vacuum_radial.scaled_pressure ν ω hs
  rw [← ha,← restart_integral S.aC_pos hs.1,FittedMomentumCone.scaledPressure,
    FittedMomentumCone.scaledPressure,he,intervalIntegral.integral_add hv hc,add_assoc]
  rfl

/-- The transverse expansion is the Reissner–Nordström formula in the
same affine gauge. -/
theorem pressure_formula (ν : ℝ) (ω : Angle) (hs : s ∈ Icc 0 (S.X ω).T) :
    let r := s + S.aC
    S.fitted.levelP ν s ω.1 ω.2 =
      -(1 - phiQ ν Q S.aC / r + Q ^ 2 / r ^ 2 + ν * r ^ 2) / r := by
  have hr : S.fitted.rad s ω.1 ω.2 = s + S.aC := h.vacuum_radial.level_radius ω hs
  have hp := add_pos_of_nonneg_of_pos hs.1 S.aC_pos
  have hd := S.aC_pos
  dsimp only
  rw [FittedMomentumCone.levelP,hr,h.scaled ν ω hs,phiQ,add_comm S.aC s]
  field_simp
  ring

end Radial

end RN


end

end NullPenrose.ShearedFit
