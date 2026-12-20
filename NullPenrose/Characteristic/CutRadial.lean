module

public import NullPenrose.Characteristic.MobiusRest

/-!
# Rest-frame equations at a finite section

These are the constrained fields of the radial Schwarzschild or
Schwarzschild–anti-de Sitter sheet. The pressure is measured along
the conjugate null direction of the affine levels.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

open FiniteInequality Affine.Mobius

namespace Chart

variable (C : Chart)

def Radial (ν : ℝ) : Prop :=
  ∀ ω, ∀ s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2)),
    let x := nVec ω.1 ω.2
    let r := s + C.S.aC
    skyBlock C.S.q ω s = r^2 • (1 : M2) ∧
    C.S.B ω s = (1/r) • (1 : M2) ∧
    Matrix.trace (C.S.B ω s) = 2/r ∧
    tproj x (C.M.torsion (s,x)) = 0 ∧
    C.expansion (s,x) (axes ω 0) (axes ω 1) =
      -(1 - 2 * mν ν C.S.aC / r + ν*r^2)/r ∧
    C.fluxFree ν ω s

lemma radial_iff (ν : ℝ) : C.Radial ν ↔ C.Rest ν north 0 := by
  unfold Radial Rest
  apply forall_congr'
  intro ω
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  have hr := (add_pos_of_nonneg_of_pos hs.1 C.S.aC_pos).ne'
  have he : (-s - ν * ((s + C.S.aC)^3 - C.S.aC^3)) / (s + C.S.aC)^2 =
      -(1 - 2 * mν ν C.S.aC / (s + C.S.aC) + ν*(s + C.S.aC)^2)/(s + C.S.aC) := by
    rw [mν]
    field_simp
    ring
  simp only [cosh_zero,sinh_zero,zero_mul,add_zero,div_one,zero_smul,smul_zero,
    zero_dotProduct,mul_zero,he]
  refine and_congr_right fun _ => and_congr_right fun hb => ?_
  rw [hb,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  norm_num
  simp [inv_mul_eq_div]

namespace Admissible

variable {C} {ν : ℝ} (H : C.Admissible ν)
include H

theorem observation (hν : 0 ≤ ν) (v : V3) (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    SkyMomentum.pair v t (C.measured ν) = 2 * mν ν C.S.aC ↔ C.Rest ν v t := by
  have h := H.dominant.convergence
  let D := C.data h
  have hd := (C.S.collar_dominant h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ν).mp
    H.optical.dominant
  rw [C.measured_eq h,C.rest_iff h]
  exact C.S.observed_equality C.M.torsion (D.energy ν) D.p (C.torsion_C2.of_le (by norm_num))
    (D.energy_cont ν) D.p_C2.continuous hd H.optical.expansion
    (C.S.collar_cross h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ν) hν v hv t

theorem fixed (hν : 0 ≤ ν) :
    SkyMomentum.energy (C.measured ν) = mν ν C.S.aC ↔ C.Radial ν := by
  rw [C.radial_iff,← H.observation hν _ north_mem]
  rw [SkyMomentum.pair_eq H.measured_cont north_mem,cosh_zero,sinh_zero,zero_mul,add_zero,one_mul]
  exact (mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)).symm

end Admissible

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
