module

public import NullPenrose.Characteristic.MobiusLorentz

/-!
# Four-momentum of a finite cut

The sky integral is integrable in all components for every coefficient.
Its time component and spatial vector recover the energy and dipole
used in the finite-cut inequality.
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

open Mobius NullPenrose.Theorem12Fit
open NullPenrose.ShearedComplete

def momentum (τ ν : ℝ) : Four :=
  (SkyMomentum.energy (S.aspect τ ν),WithLp.ofLp (SkyMomentum.dipole (S.aspect τ ν)))

def weighted (τ ν : ℝ) (x : V3) : Four := S.aspectAt τ ν x • cone x

lemma aspect_cont (τ ν : ℝ) : C2 (S.aspect τ ν) := by
  have hh : Continuous (fun ω : ℝ × ℝ => S.aspectAt τ ν (nVec ω.1 ω.2)) :=
    (S.aspectAt_cont τ ν).comp continuous_nVec
  simp only [S.aspect_polar] at hh
  exact hh

lemma weighted_cont (τ ν : ℝ) : Continuous (S.weighted τ ν) :=
  (S.aspectAt_cont τ ν).smul (continuous_const.prodMk continuous_id)

lemma weighted_integrable (τ ν : ℝ) :
    Integrable (fun ω : ℝ × ℝ => S.weighted τ ν (nVec ω.1 ω.2)) skyProb := by
  have hc : Continuous (fun ω : ℝ × ℝ => S.weighted τ ν (nVec ω.1 ω.2)) :=
    (S.weighted_cont τ ν).comp continuous_nVec
  obtain ⟨c,hc'⟩ := isCompact_skyDomain.exists_bound_of_continuousOn hc.continuousOn
  exact SphereGreenOperator.integrable_skyProb_of_bound hc.aestronglyMeasurable
    (C := c) fun ω hω => (mul_le_of_le_one_left (norm_nonneg _) (sin_le_one _)).trans (hc' ω hω)

theorem momentum_eq (τ ν : ℝ) :
    S.momentum τ ν =
      (1/2:ℝ) • ∫ ω : ℝ × ℝ, S.weighted τ ν (nVec ω.1 ω.2) ∂skyProb := by
  have ht := (ContinuousLinearMap.fst ℝ ℝ V3).integral_comp_comm (S.weighted_integrable τ ν)
  have hs := (ContinuousLinearMap.snd ℝ ℝ V3).integral_comp_comm (S.weighted_integrable τ ν)
  have hd := ofLpL.integral_comp_comm (SkyMomentum.int_dipole (S.aspect_cont τ ν))
  apply Prod.ext
  · rw [Prod.smul_fst,smul_eq_mul,one_div,inv_mul_eq_div]
    change (∫ ω : ℝ × ℝ, S.aspect τ ν ω.1 ω.2 ∂skyProb) / 2 = _
    apply congrArg (fun t : ℝ => t / 2)
    refine Eq.trans ?_ ht
    apply integral_congr_ae
    refine Eventually.of_forall (fun ω => ?_)
    change S.aspect τ ν ω.1 ω.2 = (S.weighted τ ν _).1
    rw [weighted,cone,S.aspect_polar,Prod.smul_fst,smul_eq_mul,mul_one]
  · rw [Prod.smul_snd]
    change ofLpL ((1/2:ℝ) • _) = _
    rw [map_smul]
    apply congrArg (fun v : V3 => (1/2:ℝ) • v)
    refine hd.symm.trans (Eq.trans ?_ hs)
    apply integral_congr_ae
    refine Eventually.of_forall (fun ω => ?_)
    change ofLpL (S.aspect τ ν ω.1 ω.2 • _) = (S.weighted τ ν _).2
    rw [weighted,cone,S.aspect_polar,Prod.smul_snd,map_smul]
    rfl

lemma invariant_mass (ν : ℝ) :
    normSq (S.momentum (1/3) ν) = S.energy ν ^ 2 - ‖S.dipole ν‖ ^ 2 := by
  change S.energy ν ^ 2 - WithLp.ofLp (S.dipole ν) ⬝ᵥ WithLp.ofLp (S.dipole ν) = _
  rw [dot_ofLp]

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
