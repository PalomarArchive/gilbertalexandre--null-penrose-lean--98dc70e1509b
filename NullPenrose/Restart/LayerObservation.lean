module

public import NullPenrose.Restart.LayerSpacetime
public import NullPenrose.Restart.RadialAtlas
public import NullPenrose.Characteristic.ZonalCaps

/-!
# The geometric four-momentum of every exterior section of a smooth layer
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

open SkyMomentum

theorem dipole_const (c : ℝ) : dipole (fun _ _ => c) = 0 := by
  obtain ⟨v,hv,h⟩ := opposite_axis (dipole (fun _ _ => c))
  have hz := ZonalCaps.zonal_mean hv (F := fun x => x*c) (by fun_prop)
  rw [intervalIntegral.integral_mul_const,integral_id] at hz
  norm_num at hz
  rw [dipole_projection (show C2 (fun _ _ => c) from continuous_const)] at h
  simp_rw [dotProduct_comm v] at h
  rw [hz,zero_div] at h
  exact norm_eq_zero.mp (by linarith only [h])

def sign (x : V3) : ℝ := if 0 ≤ x 2 then 1 else -1

theorem sign_sq (x : V3) : sign x ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

def point (s : ℝ) (x : V3) := RadialChart.coords (sign x) (s,0,x)

theorem point_level (s : ℝ) (x : V3) : point s x 0 = s := rfl

theorem point_label (s : ℝ) {x : V3} (hx : x ⬝ᵥ x = 1) :
    RadialChart.chart (sign x) (point s x) = (s,0,x) := by
  apply RadialChart.chart_coords (sign_sq x) hx
  change 1 + sign x * x 2 ≠ 0
  unfold sign
  split <;> linarith

namespace Parameters

variable (L : Parameters) (Q ν : ℝ)

def cutAspect (s θ φ : ℝ) :=
  (L.profile Q ν).aspect Q ν (point s (nVec θ φ))

theorem angular_measurement {p : RadialChart.Point} (hp : L.δ ≤ p 0) :
    (L.profile Q ν).aspect Q ν p = 2 * L.mass Q ν := by
  have ht := L.hδ.le.trans hp
  have hh := add_pos (L.hδ.trans_le hp) (L.ha.trans_le L.hab)
  rw [(L.profile Q ν).aspect_eq]
  simp only [profile,(L.positive_derivative ht).deriv,L.speed_outer hp,
    L.positive_eq ht,L.radius_outer hp,L.exterior Q ν hp]
  field_simp
  ring

theorem cut_constant {s : ℝ} (hs : L.δ ≤ s) :
    L.cutAspect Q ν s = fun _ _ => 2 * L.mass Q ν := by
  funext θ φ
  exact L.angular_measurement Q ν (p := point s (nVec θ φ)) hs

theorem cut_energy {s : ℝ} (hs : L.δ ≤ s) :
    SkyMomentum.energy (L.cutAspect Q ν s) = L.mass Q ν := by
  rw [L.cut_constant Q ν hs,SkyMomentum.energy]
  simp

theorem cut_dipole {s : ℝ} (hs : L.δ ≤ s) :
    SkyMomentum.dipole (L.cutAspect Q ν s) = 0 := by
  rw [L.cut_constant Q ν hs,dipole_const]


/-- The induced area element divided by the oriented round element. -/
def areaRatio (s : ℝ) (x : V3) :=
  let p := point s x
  let m := L.g Q ν p
  Real.sqrt (m 2 2 * m 3 3 - m 2 3 * m 3 2) / RadialChart.orientation (sign x) p

theorem area_ratio (s : ℝ) (x : V3) : L.areaRatio Q ν s x = L.positive s ^ 2 := by
  let p := point s x
  have hp := (L.profile Q ν).height_pos p
  have hc := RadialChart.scale_pos (p 2) (p 3)
  change Real.sqrt ((L.profile Q ν).height p * (L.profile Q ν).height p -
    (0:ℝ) * 0) / RadialChart.orientation (sign x) p = _
  rw [RadialChart.orientation_eq (sign_sq x),zero_mul,sub_zero,← pow_two,Real.sqrt_sq hp.le]
  change L.positive s ^ 2 * RadialChart.σ (p 2) (p 3)^2 / _ = _
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc.ne')

def areaRadius (s : ℝ) :=
  Real.sqrt (∫ η : Angle, L.areaRatio Q ν s (sky η) ∂skyProb)

theorem areaRadius_eq {s : ℝ} (hs : 0 ≤ s) : L.areaRadius Q ν s = L.radius s := by
  simp [areaRadius,L.area_ratio,L.positive_eq hs,Real.sqrt_sq (L.radius_pos hs).le]

theorem initial_area : L.areaRadius Q ν 0 = L.a := by
  rw [L.areaRadius_eq Q ν le_rfl,L.radius_zero]

def electricCharge (s : ℝ) :=
  ∫ η : Angle, L.areaRatio Q ν s (sky η) *
    RadialChart.pair (L.F Q ν (point s (sky η))) RadialChart.generator
      ((L.profile Q ν).inward (point s (sky η))) ∂skyProb

def magneticCharge (s : ℝ) :=
  ∫ η : Angle, L.F Q ν (point s (sky η)) 2 3 /
    RadialChart.orientation (sign (sky η)) (point s (sky η)) ∂skyProb

theorem electric_cuts (s : ℝ) : L.electricCharge Q ν s = Q := by
  simp [electricCharge,L.normal_electric,L.area_ratio,coulomb,point_level,
    mul_div_cancel₀ _ (pow_ne_zero _ (L.positive_pos s).ne')]

theorem magnetic_cuts (s : ℝ) : L.magneticCharge Q ν s = 0 := by
  simp [magneticCharge,L.field_components Q ν _ 2 3 (by decide)]


theorem initial_speed (h : L.a < L.b) : 1 < L.speed 0 := by
  have hc : cutoff.χ' 0 < 0 := by
    change -Real.smoothTransition (1-0) / primitive 1 < 0
    rw [sub_zero,Real.smoothTransition.one_of_one_le le_rfl]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr one_pos) primitive_pos
  rw [speed,ConvexCutoff.rδ',zero_div]
  linarith only [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr h) hc) L.hδ]

theorem expansion_strict (h : L.a < L.b) (x : V3) :
    2 / L.a < RadialChart.expansion (L.g Q ν) RadialChart.outgoing (point 0 x) := by
  rw [L.focus_expansion Q ν (by rw [point_level]),point_level,L.radius_zero]
  exact (div_lt_div_iff_of_pos_right L.ha).mpr (by linarith [L.initial_speed h])


/-- In a proper layer some generator level has strictly positive
residual null stress in every direction. -/
theorem strict_focusing (h : L.a < L.b) :
    ∃ t ∈ Ioo (0:ℝ) L.δ, ∀ x : V3,
      0 < RadialChart.pair (L.matter Q ν (point t x)) RadialChart.generator RadialChart.generator := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope L.speed L.acceleration L.hδ
    L.speed_smooth.continuous.continuousOn (fun t _ => L.speed_derivative t)
  have hp : 0 < L.density t := by
    rw [density,he,L.speed_outer le_rfl,sub_zero]
    exact div_pos (neg_pos.mpr (div_neg_of_neg_of_pos
      (sub_neg.mpr (L.initial_speed h)) L.hδ)) (L.positive_pos t)
  refine ⟨t,ht,fun x => ?_⟩
  rw [L.matter_row Q ν (by rw [point_level]; exact ht.1.le),point_level]
  simp [RadialChart.radialPart,RadialChart.generator,hp]

end Parameters

end Layer

end RN


end

end NullPenrose.ShearedFit
