module

public import NullPenrose.Characteristic.MobiusRelabel

/-!
# Rest sky and invariant mass

For future timelike measured momentum the rest parametrization
exists, realizes the least energy and is unique up to a spatial
orthogonal transformation.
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

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

open Mobius FiniteInequality

def mass (ν : ℝ) := Real.sqrt (normSq (S.momentum (1/3) ν))

lemma mass_eq (B : Sky G) (ν : ℝ) : S.mass ν = B.mass ν :=
  congrArg Real.sqrt (mass_invariant S B (1/3) ν)

variable {ν : ℝ} (ht : ‖S.dipole ν‖ < S.energy ν)

include ht

lemma energy_pos : 0 < S.energy ν := (norm_nonneg _).trans_lt ht

lemma future : 0 < normSq (S.momentum (1/3) ν) := by
  rw [S.invariant_mass]
  exact sub_pos.mpr (pow_lt_pow_left₀ ht (norm_nonneg _) (by norm_num))

lemma mass_pos : 0 < S.mass ν := Real.sqrt_pos.mpr (S.future ht)

lemma mass_sq : S.mass ν ^ 2 = S.energy ν ^ 2 - ‖S.dipole ν‖ ^ 2 :=
  (Real.sq_sqrt (S.future ht).le).trans (S.invariant_mass ν)

lemma mass_le : S.mass ν ≤ S.energy ν := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (S.energy_pos ht).le
  rw [S.mass_sq ht]
  exact sub_le_self _ (sq_nonneg _)

lemma at_rest : S.mass ν = S.energy ν ↔ S.dipole ν = 0 := by
  constructor
  · intro h
    have he := S.mass_sq ht
    rw [h] at he
    apply norm_eq_zero.mp
    nlinarith
  · intro h
    rw [mass,S.invariant_mass,h,norm_zero,zero_pow (by norm_num : 2 ≠ 0),sub_zero,
      Real.sqrt_sq (S.energy_pos ht).le]

theorem rest_sky : ∃ B : Sky G, S.mass ν = B.energy ν ∧ B.dipole ν = 0 := by
  obtain ⟨v,t,hv,he⟩ := SkyMomentum.optimizing_pair (S.aspect_cont (1/3) ν) (S.mass_pos ht)
  let B := (Lorentz.observer hv t).relabel S
  rw [Lorentz.observed _ hv] at he
  change S.mass ν * (2 * B.energy ν) =
    2 * (Real.sqrt (‖S.dipole ν‖ ^ 2 + S.mass ν ^ 2) * S.energy ν - ‖S.dipole ν‖ ^ 2) at he
  have hs : ‖S.dipole ν‖ ^ 2 + S.mass ν ^ 2 = S.energy ν ^ 2 := by
    rw [S.mass_sq ht];ring
  rw [hs,Real.sqrt_sq (S.energy_pos ht).le] at he
  have hm : S.mass ν = B.energy ν := by
    apply mul_left_cancel₀ (S.mass_pos ht).ne'
    nlinarith [S.mass_sq ht]
  refine ⟨B,hm,norm_eq_zero.mp ?_⟩
  have hb := Mobius.mass_eq S B ν
  rw [← S.mass_sq ht,hm] at hb
  nlinarith

theorem rest_unique (B : Sky G) (hb : ‖B.dipole ν‖ < B.energy ν) (hS : S.dipole ν = 0)
    (hB : B.dipole ν = 0) :
    ∃ O : Endo, (∀ x y : V3, O x ⬝ᵥ O y = x ⬝ᵥ y) ∧ ∀ x ∈ S2, S.φ (O x) = B.φ x := by
  obtain ⟨L,hl,hm⟩ := Mobius.covariance S B
  have he := congrArg Prod.fst (hm (1/3) ν)
  rw [L.apply] at he
  change S.energy ν = cosh L.t * B.energy ν +
    sinh L.t * (L.v ⬝ᵥ WithLp.ofLp (B.dipole ν)) at he
  have heq : S.energy ν = B.energy ν := by
    rw [← (S.at_rest ht).mpr hS,← (B.at_rest hb).mpr hB,S.mass_eq B]
  rw [hB,show WithLp.ofLp (0:FiniteInequality.E3) = (0:V3) from rfl,dotProduct_zero,
    mul_zero,add_zero,heq] at he
  have hc : cosh L.t = 1 :=
    mul_right_cancel₀ (B.energy_pos hb).ne' (he.symm.trans (one_mul _).symm)
  have hs := cosh_sq_sub_sinh_sq L.t
  rw [hc] at hs
  have ht' : L.t = 0 := Real.sinh_eq_zero.mp (by nlinarith)
  refine ⟨L.O,L.ortho,fun x hx => ?_⟩
  have hh := hl x hx
  rwa [ht',Boost.act_zero L.unit hx] at hh

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
