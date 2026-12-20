module

public import NullPenrose.ShearedComplete.RadialGeometry

/-!
# Schwarzschild transverse expansion and the full finite equality criterion

Once the relative connection and torsion vanish, the cross-focusing equation
on each ray integrates to the Schwarzschild expression with cosmological
constant. The resulting criterion involves the constrained fields on the
physical segment only.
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

namespace Physical

open Polar FiniteInequality

namespace Radial

variable {S : Physical} (h : S.Radial)
include h

lemma level_radius (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    S.fitted.rad s ω.1 ω.2 = s + S.aC := by
  rw [GraphCoframe.rad, S.fitted.r_eq ω hs]
  exact (S.comparison_radius _ ω s).trans (h.radius ω hs.1)

lemma gauss (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (ht : s < (S.X ω).T) :
    S.fitted.gauss s ω.1 ω.2 = 1 / (s + S.aC)^2 := by
  have hm : s < S.T (nVec ω.1 ω.2) := ht.trans_eq (S.graph ω)
  have hd : jdiv S.fitted.H s ω.1 ω.2 = 0 := by
    apply jdiv_zero_cap S.time.continuous S.fitted_smooth.H_C1 hm
    intro θ φ hT
    exact h.relative_zero (θ,φ) ⟨hs,((S.graph (θ,φ)).symm ▸ hT).le⟩
  rw [GraphCoframe.gauss, hd, sub_zero,
    ← S.fitted.r_sq, show S.fitted.r (s,nVec ω.1 ω.2) = _ from
      h.level_radius ω ⟨hs,ht.le⟩]

lemma divergence (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (ht : s < (S.X ω).T) :
    S.fitted.divergence S.fitted.torsion s ω.1 ω.2 = 0 := by
  have hm : s < S.T (nVec ω.1 ω.2) := ht.trans_eq (S.graph ω)
  have hd : jdiv (S.fitted.J S.fitted.torsion) s ω.1 ω.2 = 0 := by
    apply jdiv_zero_cap S.time.continuous S.fitted_smooth.J_C1 hm
    intro θ φ hT
    exact h.torsion_zero (θ,φ) ⟨hs,hT.le.trans (S.graph (θ,φ)).ge⟩
  rw [GraphCoframe.divergence, hd, zero_div]

lemma cross (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (ht : s < (S.X ω).T) :
    S.fitted.cross ν s ω.1 ω.2 = -1 - 3 * ν * (s + S.aC)^2 := by
  have hp := add_pos_of_nonneg_of_pos hs S.aC_pos
  have hm : s ∈ Icc 0 (S.X ω).T := ⟨hs,ht.le⟩
  have he : S.fitted.innerMatter s ω.1 ω.2 = 0 := by
    have hk : s ≤ S.T (nVec ω.1 ω.2) := ht.le.trans (S.graph ω).le
    rw [S.fitted.innerMatter_eq _ _ ⟨hs,hk⟩]
    exact (ite_eq_left hk).trans (h.energy ω s hm)
  rw [FittedMomentumCone.cross, h.level_radius ω hm, h.gauss ω hs ht,
    h.divergence ω hs ht, he]
  simp only [GraphCoframe.square, h.torsion_zero ω hm,zero_dotProduct,zero_div]
  field_simp
  ring

lemma scaled_pressure (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    S.fitted.scaledPressure ν s ω.1 ω.2 = -s - ν * (s + S.aC)^3 + ν * S.aC^3 := by
  let F (t : ℝ) := S.fitted.scaledPressure ν t ω.1 ω.2 + t + ν * (t + S.aC)^3
  have hc : Continuous F := by
    have hh : Continuous (fun t => S.fitted.scaledPressure ν t ω.1 ω.2) :=
      Continuous.comp (g := fun z : ℝ × ℝ × ℝ => S.fitted.scaledPressure ν z.1 z.2.1 z.2.2)
        (f := fun t => (t,ω))
        (FittedMomentumCone.scaledPressure_cont (K := S.fitted) S.fitted_smooth ν)
        (continuous_id.prodMk (continuous_const (y := ω)))
    exact (hh.add continuous_id).add
      (continuous_const.mul ((continuous_id.add continuous_const).pow 3))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 s) : HasDerivAt F 0 t := by
    have he := FittedMomentumCone.cross_focusing (K := S.fitted) S.fitted_smooth ν ω.1 ω.2 t
    rw [S.fitted.scaled, h.cross ν ω ht.1.le (ht.2.trans_le hs.2)] at he
    have hv := (((hasDerivAt_id' t).add_const S.aC).pow 3).const_mul ν
    refine ((he.add (hasDerivAt_id' t)).add hv).congr_deriv ?_
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hc.continuousOn hd
    intervalIntegrable_const
  have hz : S.fitted.scaledPressure ν 0 ω.1 ω.2 = 0 := by
    rw [FittedMomentumCone.scaledPressure,
      show S.fitted.p (nVec ω.1 ω.2) = 0 from h.pressure _ (nVec_dot_self _ _),
      mul_zero, intervalIntegral.integral_same, add_zero]
  simp only [intervalIntegral.integral_zero, F, hz, zero_add] at he
  linarith only [he]

theorem pressure_formula (ν : ℝ) (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    let r := s + S.aC
    S.fitted.levelP ν s ω.1 ω.2 = -(1 - 2 * mν ν S.aC / r + ν * r^2) / r := by
  have hp := add_pos_of_nonneg_of_pos hs.1 S.aC_pos
  dsimp only
  rw [FittedMomentumCone.levelP, h.scaled_pressure ν ω hs, h.level_radius ω hs, mν]
  field_simp
  ring

end Radial

variable (S : Physical)

/-- The Schwarzschild constrained fields in affine normalization, on the original sheet. -/
structure SchwarzschildData (ν : ℝ) : Prop where
  radius : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, (S.X ω).r s = s + S.aC
  metric : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T,
    (E (S.X ω) s)ᵀ * E (S.X ω) s = (s + S.aC)^2 • (1 : M2)
  theta : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T,
    Matrix.trace (expansion (S.X ω) s) = 2 / (s + S.aC)
  pressure : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, let r := s + S.aC
    S.fitted.levelP ν s ω.1 ω.2 = -(1 - 2 * mν ν S.aC / r + ν * r^2) / r
  connection : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, components S.W ω s = 0
  density : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, (S.X ω).j s = 0
  current : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, components S.Jm ω s = 0
  energy : ∀ ω, ∀ s ∈ Icc 0 (S.X ω).T, S.e s (nVec ω.1 ω.2) = 0

theorem schwarzschild_iff (ν : ℝ) : S.Radial ↔ S.SchwarzschildData ν := by
  constructor
  · intro h
    exact ⟨fun ω _ hs => h.radius ω hs.1, fun ω _ hs => h.metric ω hs.1,
      fun ω _ hs => h.theta ω hs.1, fun ω _ => h.pressure_formula ν ω, h.connection,
      fun ω _ hs => h.density ω hs.1, fun ω _ => h.current ω, h.energy⟩
  · intro h
    refine ⟨?_,?_,?_,h.connection,h.energy⟩
    · intro ω
      have he := h.radius ω (S.X ω).T ⟨(S.X ω).hT.le,le_rfl⟩
      rw [(S.X ω).r_tail le_rfl] at he
      exact add_left_cancel he
    · intro ω
      simpa only [zero_add] using h.radius ω 0 ⟨le_rfl,(S.X ω).hT.le⟩
    · intro x hx
      obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
      have he := h.pressure (θ,φ) 0 ⟨le_rfl,(S.X (θ,φ)).hT.le⟩
      simp only [zero_add, S.fitted.levelP_zero, mν] at he
      change S.fitted.p (nVec θ φ) = 0
      rw [he]
      field_simp [S.aC_pos.ne']
      ring

theorem fixed_equality {ν : ℝ} (hν : 0 ≤ ν) :
    S.fitted.fixedEnergy ν = mν ν S.aC ↔ S.SchwarzschildData ν :=
  (S.fixed_rigidity hν).trans (S.schwarzschild_iff ν)

end Physical


end

end NullPenrose.ShearedFit
