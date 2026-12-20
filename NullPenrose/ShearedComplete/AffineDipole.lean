module

public import NullPenrose.ShearedComplete.AffineSharpness
public import NullPenrose.ShearedComplete.RNMean
public import NullPenrose.Characteristic.SkyMomentum

/-!
# Antipodal quadratic aspects have zero dipole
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


namespace AffineSphere.Profile

open NullPenrose.ShearedComplete NullPenrose.SharpnessAndBochner


open RN

lemma odd_cubic (v : V3) :
    HasMean (fun ω => (nVec ω.1 ω.2 ⬝ᵥ v)^3) 0 := by
  have hi : Integrable (fun ω : ℝ × ℝ => (nVec ω.1 ω.2 ⬝ᵥ v)^3) skyProb :=
    ZonalCaps.integrable_comp (f := fun x => (x ⬝ᵥ v)^3) (by fun_prop)
  by_cases hv : v = 0
  · exact ⟨hi,by simp [hv]⟩
  have hp : 0 < v ⬝ᵥ v := lt_of_not_ge fun he => hv (eq_zero_of_dot_self_le he)
  let r := Real.sqrt (v ⬝ᵥ v)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hu : ((1/r) • v) ⬝ᵥ ((1/r) • v) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    have hs : r^2 = v ⬝ᵥ v := Real.sq_sqrt hp.le
    field_simp
    exact hs.symm
  have he := ZonalCaps.zonal_mean hu (F := fun x => (r*x)^3) (by fun_prop)
  simp only [dotProduct_smul,smul_eq_mul,←mul_assoc,mul_one_div_cancel hr.ne',one_mul] at he
  have hz := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := 1)
    (fun x => (r*x)^3)
  simp only [neg_neg,mul_neg,(by decide : Odd 3).neg_pow,intervalIntegral.integral_neg] at hz
  exact ⟨hi,by linarith⟩


lemma odd_linear {v : V3} (hv : v ⬝ᵥ v = 1) :
    HasMean (fun ω => nVec ω.1 ω.2 ⬝ᵥ v) 0 := by
  have he := ZonalCaps.zonal_mean hv (F := id) continuous_id
  simp [id_eq,integral_id] at he
  exact ⟨ZonalCaps.integrable_comp (f := fun x => x ⬝ᵥ v) (by fun_prop),by linarith⟩

lemma rest_component {v : V3} (hv : v ⬝ᵥ v = 1) (ε : ℝ) :
    HasMean (fun ω => (v ⬝ᵥ nVec ω.1 ω.2) * P6 ε (nVec ω.1 ω.2 2)) 0 := by
  have hu := ((odd_cubic (v+axis)).add (odd_cubic (v-axis))).sub ((odd_cubic v).scale 2)
  refine (((odd_linear hv).scale (1+2*ε^2)).sub (hu.scale (ε^2/2))).congr (fun ω => ?_) (by ring)
  simp only [dotProduct_add,dotProduct_sub,height,P6,dotProduct_comm v]
  ring

lemma flat_rest (ε : ℝ) :
    SkyMomentum.dipole (fun θ φ => P6 ε (nVec θ φ 2)) = 0 := by
  have hc : C2 (fun θ φ => P6 ε (nVec θ φ 2)) :=
    (show Continuous (fun x : V3 => P6 ε (x 2)) by unfold P6; fun_prop).comp continuous_nVec
  obtain ⟨v,hv,he⟩ := SkyMomentum.opposite_axis
    (SkyMomentum.dipole (fun θ φ => P6 ε (nVec θ φ 2)))
  rw [SkyMomentum.dipole_projection hc,(rest_component hv ε).2,zero_div] at he
  exact norm_eq_zero.mp (by linarith only [he])

end AffineSphere.Profile


end

end NullPenrose.ShearedFit
