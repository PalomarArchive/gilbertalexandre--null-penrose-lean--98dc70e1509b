module

public import NullPenrose.ShearedComplete.D3Equality
public import NullPenrose.ShearedComplete.D3Angular

public import NullPenrose.Uniformization.BondiOrigin

/-!
# Area and energy of complete affine data

The geometric cost uses the original sky probability law. Its value
is obtained from the affine balance on the boosted sphere, with the
lapse, area dilation and angular momentum flux all transported by the
same observer.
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

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

namespace Rays

variable {O : Observer} {D : Gauge} {S : Expansion} {T : Radiation} (h : Rays O D S T)

lemma area_eq {a : ℝ} (ha : 0 ≤ a) (hm : Avg (fun y => D.radius O 0 y ^ 2) (a^2)) :
    h.smoothData.area = a := by
  have he := hm.eq
  rw [integral_skyMeasure hm.int.aestronglyMeasurable] at he
  unfold RN.Complete.area
  change sqrt (∫ ω, (h.ray ω).ρ 0 ∂skyProb) = _
  simp_rw [h.ray_density _ le_rfl]
  exact (congrArg sqrt he).trans (sqrt_sq ha)

lemma energy_eq (hr : RegularFields S T) {m : ℝ} (he : Avg (D.flat O S T) (2*m)) :
    h.smoothData.energy = m := by
  have hh := he.eq
  rw [integral_skyMeasure he.int.aestronglyMeasurable] at hh
  simp_rw [h.flat_eq] at hh
  have hi : Integrable (fun ω => (h.ray ω).u + (h.ray ω).ρ 0 * h.smoothData.p (RN.sky ω))
      skyProb := h.intercept_integrable.add (h.lower_integrable hr)
  rw [integral_add hi
    (h.angular_integrable hr he.int),integral_add h.intercept_integrable (h.lower_integrable hr)] at hh
  change ((∫ ω, (h.ray ω).u ∂skyProb) + (∫ ω, h.smoothData.cost ω ∂skyProb) +
    (∫ ω, (h.ray ω).ρ 0 * h.smoothData.p (RN.sky ω) ∂skyProb)) / 2 = m
  linarith

end Rays

open Luminosity NullPenrose.Potential.Schauder

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ} (C : Cut) (O : Observer)
  (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x))

def data (ha : ∀ x : Sph, a < C.radius (pt x)) :=
  (rays_of_fields C O Y h d ha).smoothData

def LocalMixed :=
  MixedEquation O (SkyFamily.affine C O Y h d) (Y.expansion h) (Radiation.fromFields X)

theorem area : (data C O Y h d ha).area = C.areaRadius :=
  (rays_of_fields C O Y h d ha).area_eq C.positive_area.le
    (C.boosted_area O (S := Y.expansion h) d.toOrders.kappa)

theorem energy (hc : SkyFamily.LocalCross C O Y h d) :
    (data C O Y h d ha).energy = (action O (momentum Y.m)).1 :=
  (rays_of_fields C O Y h d ha).energy_eq (SkyFamily.regular Y h)
    (SkyFamily.energy_eq C O Y h d ha hc).2

theorem laws (hc : SkyFamily.LocalCross C O Y h d) (hm : LocalMixed C O Y h d) :
    (data C O Y h d ha).toComplete.Laws := by
  have he := SkyFamily.energy_eq C O Y h d ha hc
  exact (rays_of_fields C O Y h d ha).laws (SkyFamily.regular Y h) hm he.1 he.2.int

lemma pressure_boost (y : V3) (hy : y ∈ S2) :
    (data C O Y h d ha).p y = (SkyFamily.affine C O Y h d).scale O 0 (O.x y) *
      C.pressure (Y.expansion h) (O.x y) := by
  let x : Sph := ⟨WithLp.toLp 2 (O.x y),
    mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one (O.xp hy))⟩
  exact C.pressure_initial _ O d.toOrders.kappa (SkyFamily.regular Y h) x

theorem initial_pressure :
    (data C O Y h d ha).InitialPressure ↔ ∀ x : Sph, 0 ≤ C.pressure (Y.expansion h) (pt x) := by
  constructor
  · intro hp x
    have hy := O.yp (pt_dot_self x)
    have hi := hp _ hy
    rw [pressure_boost _ _ _ _ _ _ _ hy,O.xy (pt_dot_self x)] at hi
    exact nonneg_of_mul_nonneg_right hi ((SkyFamily.affine C O Y h d).scale_pos _ _ _)
  intro hp y hy
  rw [pressure_boost _ _ _ _ _ _ _ hy]
  let x : Sph := ⟨WithLp.toLp 2 (O.x y),
    mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one (O.xp hy))⟩
  exact mul_nonneg ((SkyFamily.affine C O Y h d).scale_pos _ _ _).le (hp x)

theorem initial_zero :
    (∀ y ∈ S2, (data C O Y h d ha).p y = 0) ↔ ∀ x : Sph, C.pressure (Y.expansion h) (pt x) = 0 := by
  constructor
  · intro hp x
    have hy := O.yp (pt_dot_self x)
    have hi := hp _ hy
    rw [pressure_boost _ _ _ _ _ _ _ hy,O.xy (pt_dot_self x)] at hi
    exact (mul_eq_zero.mp hi).resolve_left ((SkyFamily.affine C O Y h d).scale_pos _ _ _).ne'
  intro hp y hy
  rw [pressure_boost _ _ _ _ _ _ _ hy]
  let x : Sph := ⟨WithLp.toLp 2 (O.x y),
    mem_sphere_zero_iff_norm.mpr (norm_toLp_eq_one (O.xp hy))⟩
  exact mul_eq_zero_of_right _ (hp x)

variable (hc : SkyFamily.LocalCross C O Y h d) (hm : LocalMixed C O Y h d)
  (hp : ∀ x : Sph, 0 ≤ C.pressure (Y.expansion h) (pt x))
  (Z : Test uncharged) {ζ : ℂ} (hf : (data C O Y h d ha).Matched Z ζ)
include hc hm hp hf

theorem fixed_bound : C.areaRadius ≤ 2 * (action O (momentum Y.m)).1 := by
  rw [← area C O Y h d ha,← energy C O Y h d ha hc]
  exact hf.bound (laws C O Y h d ha hc hm) (data C O Y h d ha).cancellation
    ((initial_pressure C O Y h d ha).mpr hp)

theorem fixed_equality :
    2 * (action O (momentum Y.m)).1 = C.areaRadius ↔
      Z.a = C.areaRadius ∧ ζ = 0 ∧ (∀ x : Sph, C.pressure (Y.expansion h) (pt x) = 0) ∧
        ∀ᵐ ω ∂skyProb, (data C O Y h d ha).Exact Z ω := by
  have hh := (data C O Y h d ha).toComplete.iff_exact Z hf (laws C O Y h d ha hc hm)
    (data C O Y h d ha).cancellation ((initial_pressure C O Y h d ha).mpr hp)
  rw [energy C O Y h d ha hc,area C O Y h d ha,initial_zero C O Y h d ha] at hh
  exact hh

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
