module

public import NullPenrose.Characteristic.RadialCut

/-!
# Dependence on the connection coefficient

The terminal energy is nondecreasing in every sky. If the normalized
hypersurface is radial in one sky, the scaled connection vanishes in
all skies, so every coefficient gives the same measurement.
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

open FiniteInequality Mobius

namespace Sky

variable {G : Geometry} (S : Sky G)

theorem aspect_integrable (τ ν : ℝ) :
    Integrable (fun ω : ℝ × ℝ => S.aspect τ ν ω.1 ω.2) skyProb :=
  integrable_skyProb (S.aspect_cont τ ν).continuousOn

lemma aspect_mono (θ φ ν : ℝ) : Monotone (fun τ => S.aspect τ ν θ φ) := by
  intro a b h
  have hs := NullPenrose.SphereCalculus.dot_self_nonneg' (S.Z (nVec θ φ))
  have hr := S.R_pos (nVec θ φ)
  dsimp only [aspect,flux]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h hs) (sq_nonneg _)) _) _) (pow_nonneg hr.le _)

theorem energy_mono (ν : ℝ) : Monotone (fun τ => SkyMomentum.energy (S.aspect τ ν)) := by
  intro a b h
  exact div_le_div_of_nonneg_right (integral_mono (S.aspect_integrable a ν)
    (S.aspect_integrable b ν) (fun ω => S.aspect_mono ω.1 ω.2 ν h)) (by norm_num)

end Sky

namespace Segment

variable (D : Segment) (S : Sky D.geometry) {ν : ℝ} (h : D.geometry.EnergyCondition ν)
  {B : Sky D.geometry} (hr : B.normalized.Radial ν)

include h hr

lemma radial_connection {x : V3} (hx : x ∈ S2) : S.Z x = 0 := by
  have hb {y : V3} (hy : y ∈ S2) : B.Z y = 0 := by
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hy
    have H := D.admissible h B
    rw [B.Z_eq H.dominant.convergence,H.Z_eq,hr.connection]
  have he := (Transition.compatible B S).pulls.square hx
  exact dotProduct_self_eq_zero.mp (he.trans (by rw [hb ((Transition.compatible B S).maps hx),
    zero_dotProduct,mul_zero]))

theorem radial_aspect (τ σ : ℝ) : S.aspect τ ν = S.aspect σ ν := by
  funext θ φ
  dsimp only [Sky.aspect,Sky.flux]
  rw [D.radial_connection S h hr (nVec_dot_self θ φ),zero_dotProduct,mul_zero,mul_zero]

end Segment

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
