module

public import NullPenrose.Restart.CompanionMaxwellOverlap

/-!
# Angular covariance of the geometric source terms
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)

namespace Companion


namespace Seed.Matched
variable {C : Bool → Seed} (H : Matched C)
include H


lemma ratio : ScalarLaw (fun i => (C i).ratio) := by
  intro i j p h
  simp only [Seed.ratio,H.area.generator (fun i => (C i).area_smooth) h,H.area h]
  rw [mul_div_mul_left _ _ (factor_pos i j p).ne']

lemma conformal : ScalarLaw (fun i => (C i).conformal) := by
  intro i j p h
  have h₁ := (hemisphere_pos p).ne'
  have h₂ := (hemisphere_pos (Φ i j p)).ne'
  have h₃ := ((C j).area_pos (Φ i j p)).ne'
  have hf : factor i j p = (hemisphere p / hemisphere (Φ i j p))^2 := rfl
  simp only [Seed.conformal,H.area h,roundLog,Real.log_mul (factor_pos i j p).ne' h₃]
  rw [hf,Real.log_pow,Real.log_div h₁ h₂]
  push_cast
  ring

lemma curvature : Weight (fun i => (C i).laplacian) := by
  have hg := H.conformal.gradient (fun i => (C i).smooth_conformal)
  have hd := hg.div (fun i => pd_smooth (C i).smooth_conformal 2)
    (fun i => pd_smooth (C i).smooth_conformal 3)
  intro i j p h
  have hs : hemisphere p ^ 2 = factor i j p * hemisphere (Φ i j p) ^ 2 :=
    (factor_mul i j p).symm
  simp only [Seed.curvature,hd h,hs]
  ring

lemma gradient {i j : Bool} {p : Coord} (h : p ∈ Stereo.domain i j) :
    let J := jacMat (Φ i j) p
    let q := Φ i j p
    (C i).gradient 2 p = factor i j p *
      (J 2 2 * (C j).gradient 2 q + J 3 2 * (C j).gradient 3 q) ∧
    (C i).gradient 3 p = factor i j p *
      (J 2 3 * (C j).gradient 2 q + J 3 3 * (C j).gradient 3 q) := by
  have hr := H.ratio.gradient (fun i => (C i).smooth_ratio) h
  simp only [deriv_ratio,H.area h,hr.1,hr.2]
  constructor <;> ring

end Seed.Matched
end Companion

end NullPenrose.ShearedFit.RN.Pulse.Development
