module

public import NullPenrose.Uniformization.BondiEvolution

/-!
# Charge and expansion on round luminosity ends

An arbitrary nonnegative radial incoming flux with finite second
moment yields the full angular and radial equations for a round
metric and vanishing normal connection. The charge is half the
integrated mass function and the dipole vanishes.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

variable {α : Exponent} [S : FunctionScale α]

namespace Round

variable (D : Gradient)

def cut (c : ℝ) : AngularData where
  z := fun _ => c
  k := fun _ => 0
  div := fun _ => 0
  sq := fun _ => 0
  hz := integrable_const _
  hk := integrable_zero _ _ _
  hd := integrable_zero _ _ _
  hs := integrable_zero _ _ _
  hs_nonneg := fun _ => le_rfl

lemma zero_density : density (integrable_zero Sph ℝ skyMeasure) = 0 := by
  ext u
  simp [density_apply]

lemma zero_tangent : Tangent 0 := by
  simp [Tangent]

lemma zero_divergence : WeakDivergence D round 0 0 := by
  simp [WeakDivergence, dualPair]

lemma zero_shear : ShearDivergence D round 0 0 := by
  simp [ShearDivergence, Gradient.twiceDiv, raised, Gradient.covD]

lemma zero_square : ∀ᵐ x ∂skyMeasure, dualSquare round x ((0:OneForm) x) = 0 := by
  simp [dualSquare, dualPair]

lemma zero_section (hk : WeakCurvature D round 0) (c : ℝ) :
    Section D round 0 0 0 (cut c) := by
  refine ⟨round_covariant, round_area, zero_tangent, ?_, ?_, zero_square.mono (fun _ hx => hx.symm), zero_shear D⟩
  · simpa only [cut, zero_density] using hk
  · simpa only [cut, zero_density] using zero_divergence D

def endData (z e : ℝ → ℝ) : Evolution where
  D := D
  A _ := round
  dA _ := 0
  w _ := 0
  Y _ := 0
  F r := cut (z r)
  j _ := 0
  e r _ := e r
  he _ := integrable_const _
  J _ := 0

variable {z e : ℝ → ℝ} {a : ℝ}

lemma kappa_zero (r : ℝ) : (endData D z e).κ r = 0 := by
  simp [Evolution.κ, endData, nonaffinity, shearSq, shear, tensorComp, Sky.tr]

lemma metric_zero : DistributionalRound (fun _ => round) := by
  intro p φ _
  simp

lemma zero_matter (r : ℝ) (h : 0 ≤ e r) :
    MatterCone r round 0 (fun _ => e r) 0 :=
  ⟨zero_tangent, by simp, Eventually.of_forall fun _ => h, by simp [dualSquare, dualPair]⟩

def constantDensity : Dual := density (integrable_const (1:ℝ))

lemma density_constant (c : ℝ) :
    density (integrable_const (μ := skyMeasure) c) = c • constantDensity := by
  apply ContinuousLinearMap.ext
  intro f
  simp [constantDensity, density_apply, integral_const_mul, mul_comm]

lemma aspect_value (r : ℝ) : (endData D z e).aspect.z r = z r • constantDensity :=
  density_constant _

lemma aspect_rhs (r : ℝ) :
    (endData D z e).aspect.dz r = (r ^ 2 * e r) • constantDensity := by
  rw [← density_constant]
  apply ContinuousLinearMap.ext
  intro f
  simp only [Aspect.dz, Evolution.aspect, kappa_zero, density_apply]
  simp [AngularData.rhs, endData, cut]

lemma aspect_deriv {r : ℝ} (hz : HasDerivAt z (r ^ 2 * e r) r) :
    HasDerivAt (endData D z e).aspect.z ((endData D z e).aspect.dz r) r := by
  rw [aspect_rhs]
  exact (hz.smul_const constantDensity).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => aspect_value D _)

lemma connection_deriv (r : ℝ) :
    HasDerivAt (fun t => t ^ 2 • (endData D z e).w t)
      (r ^ 2 • connectionRhs (endData D z e).Y (endData D z e).gradκ
        (endData D z e).J r) r := by
  simp only [connectionRhs, Evolution.gradκ, kappa_zero]
  simp [endData]
  exact hasDerivAt_const _ _

lemma eSize {r : ℝ} (h : 0 ≤ e r) : (endData D z e).aspect.eSize r = e r := by
  simp [Aspect.eSize, Evolution.aspect, endData, Real.norm_of_nonneg h]

theorem solves (hk : WeakCurvature D round 0) (ha : 0 < a)
    (he : ∀ r ∈ Ioi a, 0 ≤ e r) (hi : IntegrableOn (fun r => r ^ 2 * e r) (Ioi a))
    (hz : ∀ r ∈ Ioi a, HasDerivAt z (r ^ 2 * e r) r) : (endData D z e).Solves a := by
  refine ⟨ha, metric_zero, fun _ _ => hasDerivAt_const _ _, fun r _ => zero_section D hk (z r),
    fun r hr => zero_matter r (he r hr), aestronglyMeasurable_const, aestronglyMeasurable_const,
    ?_, ?_, ?_, fun r _ => connection_deriv D r, fun r hr => aspect_deriv D (hz r hr)⟩
  · simp [Evolution.G, endData]
  · simp [endData]
  · refine hi.congr_fun (fun r hr => ?_) measurableSet_Ioi
    rw [eSize D (he r hr)]

include D in
lemma direction_zero (i : Fin 3) : constantDensity (direction i) = 0 := by
  have h := D.parts 1 i
  simp only [D.constant, Scalar.one_apply, mul_one, integral_const_mul] at h
  simp at h
  simpa [constantDensity, density_apply, direction_apply, pt] using h

include D in
lemma translation_constant : translation constantDensity = ((1:ℝ)/2, 0) := by
  have ht : constantDensity 1 = 1 := by simp [constantDensity, density_apply]
  rw [translation_apply]
  simp [charges, radius_zero, spatial_zero, ht, direction_zero D]
  exact map_zero _

lemma normalized (r : ℝ) : (endData D z e).normalized r = (z r / 2, 0) := by
  rw [Evolution.normalized, aspect_value, map_smul, translation_constant D]
  simp [div_eq_mul_inv]

lemma energies {m : ℝ} (hz : Tendsto z atTop (𝓝 (2 * m))) :
    (endData D z e).energy = m ∧ (endData D z e).dipole = 0 := by
  constructor
  · refine Tendsto.limUnder_eq ?_
    simpa [normalized] using hz.div_const 2
  · refine Tendsto.limUnder_eq ?_
    simp [normalized]

end Round

end NullPenrose.Uniformization.Bondi
