module

public import NullPenrose.Restart.PulseSheet

/-!
# A complete smooth atlas for the null generators
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit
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

namespace Pulse

namespace Development

open RadialChart

open Component Stereo

/-- Angular vectors are recorded in Euclidean ambient coordinates. -/
abbrev Ambient := ℝ × ℝ × V3

namespace Stereo

variable (θ φ : ℝ)

def sphere (p : Coord) : V3 :=
  (2*T.f p-1) • nVec θ φ + (T.f p*p 2) • eθ θ φ + (T.f p*p 3) • eφ θ φ

def embed (p : Coord) : Ambient := (p 0,p 1,sphere θ φ p)

def localCoord (z : Ambient) : Coord :=
  ![z.1,z.2.1,2 * (z.2.2 ⬝ᵥ eθ θ φ) / (1 + z.2.2 ⬝ᵥ nVec θ φ),
    2 * (z.2.2 ⬝ᵥ eφ θ φ) / (1 + z.2.2 ⬝ᵥ nVec θ φ)]

theorem sphere_smooth : ContDiff ℝ ∞ (sphere θ φ) := by
  have h := (valid_T 0).smooth
  unfold sphere
  exact ((((contDiff_const.mul h).sub contDiff_const).smul contDiff_const).add
    ((h.mul (valid_u 0).smooth).smul contDiff_const)).add
      ((h.mul (valid_v 0).smooth).smul contDiff_const)

theorem embed_smooth : ContDiff ℝ ∞ (embed θ φ) :=
  (valid_y 0).smooth.prodMk ((valid_n 0).smooth.prodMk (sphere_smooth θ φ))

theorem localCoord_smooth {z : Ambient} (hz : 1 + z.2.2 ⬝ᵥ nVec θ φ ≠ 0) :
    ContDiffAt ℝ ∞ (localCoord θ φ) z := by
  have hd (a : V3) : ContDiff ℝ ∞ (fun z : Ambient => z.2.2 ⬝ᵥ a) := by
    simp only [dot3]
    fun_prop
  have h (a : V3) : ContDiffAt ℝ ∞
      (fun z : Ambient => 2*(z.2.2 ⬝ᵥ a)/(1 + z.2.2 ⬝ᵥ nVec θ φ)) z :=
    (contDiffAt_const.mul (hd a).contDiffAt).div
      (contDiffAt_const.add (hd _).contDiffAt) hz
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiffAt_fst
  · exact contDiffAt_snd.fst
  · exact h _
  · exact h _

theorem sphere_axial (p : Coord) : sphere θ φ p ⬝ᵥ nVec θ φ = 2 * T.f p - 1 := by
  simp [sphere,add_dotProduct,smul_dotProduct,nVec_dot_self,
    (frameS θ φ).hux,(frameS θ φ).hvx]

theorem sphere_theta (p : Coord) : sphere θ φ p ⬝ᵥ eθ θ φ = T.f p * p 2 := by
  simp [sphere,add_dotProduct,smul_dotProduct,nVec_dot_eθ,eθ_dot_self,
    dotProduct_comm (eφ θ φ),eθ_dot_eφ]

theorem sphere_phi (p : Coord) : sphere θ φ p ⬝ᵥ eφ θ φ = T.f p * p 3 := by
  simp [sphere,add_dotProduct,smul_dotProduct,nVec_dot_eφ,eφ_dot_self,eθ_dot_eφ]

theorem sphere_height (p : Coord) :
    sphere θ φ p 2 = (X (cos θ) (-sin θ)).f p := by
  simp [sphere,nVec,eθ,eφ]
  change _ = cos θ * (2*T.f p-1) + -sin θ*T.f p*p 2
  ring

theorem sphere_mem (p : Coord) : sphere θ φ p ∈ S2 := by
  change sphere θ φ p ⬝ᵥ sphere θ φ p = 1
  rw [(frameS θ φ).dot_eq,sphere_theta,sphere_phi,sphere_axial]
  linear_combination 4 * T.f p * T_mul p

theorem domain (p : Coord) : 1 + sphere θ φ p ⬝ᵥ nVec θ φ ≠ 0 := by
  rw [sphere_axial]
  linarith [T_pos p]

theorem center (s : ℝ) : embed θ φ (o s) = (s,0,nVec θ φ) := by
  have ht := (valid_T s).value
  rw [T_v] at ht
  simp [embed,sphere,ht,show o s 2 = 0 from rfl,show o s 3 = 0 from rfl]
  norm_num [o]

theorem cover {z : V3} (hz : z ∈ S2) (s : ℝ) :
    ∃ θ φ, embed θ φ (o s) = (s,0,z) := by
  obtain ⟨θ,φ,rfl⟩ := NullPenrose.SphereGreenOperator.exists_nVec_eq hz
  exact ⟨θ,φ,center θ φ s⟩


theorem left_inverse : LeftInverse (localCoord θ φ) (embed θ φ) := by
  intro p
  have hp := (T_pos p).ne'
  ext i
  fin_cases i <;> simp [localCoord,embed,sphere_theta,sphere_phi,sphere_axial] <;>
    field_simp

theorem inverse_scale {z : Ambient} (hz : z.2.2 ∈ S2) (hn : 1 + z.2.2 ⬝ᵥ nVec θ φ ≠ 0) :
    T.f (localCoord θ φ z) = (1 + z.2.2 ⬝ᵥ nVec θ φ)/2 := by
  have hm := T_mul (localCoord θ φ z)
  have hh : z.2.2 ⬝ᵥ z.2.2 = 1 := hz
  rw [(frameS θ φ).dot_eq] at hh
  have hi : (1 + z.2.2 ⬝ᵥ nVec θ φ)/2 *
      (1 + (localCoord θ φ z 2 * localCoord θ φ z 2 +
        localCoord θ φ z 3 * localCoord θ φ z 3) * (1/4)) = 1 := by
    simp [localCoord]
    field_simp
    linear_combination 4 * hh
  exact mul_right_cancel₀ (denom_pos (localCoord θ φ z)).ne' (hm.trans hi.symm)

theorem right_inverse {z : Ambient} (hz : z.2.2 ∈ S2) (hn : 1 + z.2.2 ⬝ᵥ nVec θ φ ≠ 0) :
    embed θ φ (localCoord θ φ z) = z := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change sphere θ φ (localCoord θ φ z) = z.2.2
  rw [sphere,inverse_scale θ φ hz hn]
  conv_rhs => rw [(frameS θ φ).decomp z.2.2]
  ext i
  simp [localCoord]
  field_simp
  ring

theorem overlap (θ' φ' : ℝ) {p : Coord} (h : 1 + sphere θ φ p ⬝ᵥ nVec θ' φ' ≠ 0) :
    ContDiffAt ℝ ∞ (localCoord θ' φ' ∘ embed θ φ) p ∧
    embed θ' φ' (localCoord θ' φ' (embed θ φ p)) = embed θ φ p :=
  ⟨(localCoord_smooth θ' φ' (z := embed θ φ p) h).comp p
      (embed_smooth θ φ).contDiffAt,right_inverse θ' φ' (sphere_mem θ φ p) h⟩

end Stereo

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
