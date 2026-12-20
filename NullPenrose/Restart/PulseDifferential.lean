module

public import NullPenrose.Restart.PulseAtlas

/-!
# Differential and round metric of the centered angular coordinates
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

namespace Stereo

variable (θ φ : ℝ)

/-- The angular projection of the coordinate differential. -/
def dir (p : Coord) (i : Index) : V3 :=
  fderiv ℝ (sphere θ φ) p (Pi.single i 1)

theorem dir_spec (p : Coord) (i : Index) :
    HasDerivAt (fun t => sphere θ φ (update p i t)) (dir θ φ p i) (p i) := by
  have hd := ((sphere_smooth θ φ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_update p i (p i))
  simpa only [update_eq_self] using! hd

theorem dir_height (p : Coord) (i : Index) :
    dir θ φ p i 2 = (U (cos θ) (-sin θ)).f p * unit 2 i +
      (V (cos θ) (-sin θ)).f p * unit 3 i := by
  rw [← pd_X]
  have h := hasDerivAt_pi.mp (dir_spec θ φ p i) 2
  simp_rw [sphere_height] at h
  exact h.deriv.symm

theorem dir_raw (p : Coord) (i : Index) :
    dir θ φ p i =
      (2 * pd i T.f p) • nVec θ φ +
        (pd i T.f p * p 2 + T.f p * unit 2 i) • eθ θ φ +
        (pd i T.f p * p 3 + T.f p * unit 3 i) • eφ θ φ := by
  have ht := pd_spec (valid_T 0).smooth p i
  have hu := pd_spec (valid_u 0).smooth p i
  have hv := pd_spec (valid_v 0).smooth p i
  have hd := ((((ht.const_mul 2).sub_const 1).smul_const (nVec θ φ)).fun_add
    ((ht.fun_mul hu).smul_const (eθ θ φ))).fun_add ((ht.fun_mul hv).smul_const (eφ θ φ))
  have h := (dir_spec θ φ p i).unique hd
  have hu' : u.f = fun z => z 2 := rfl
  have hv' : v.f = fun z => z 3 := rfl
  simpa only [update_eq_self,hu',hv',pd_coordinate] using h

def base (p : Coord) := sphere θ φ p + nVec θ φ

def frameU (p : Coord) := eθ θ φ - (p 2 / 2) • base θ φ p
def frameV (p : Coord) := eφ θ φ - (p 3 / 2) • base θ φ p

theorem dir_zero (p : Coord) : dir θ φ p 0 = 0 := by simp [dir_raw,pd_T,Component.unit]
theorem dir_one (p : Coord) : dir θ φ p 1 = 0 := by simp [dir_raw,pd_T,Component.unit]

theorem dir_two (p : Coord) : dir θ φ p 2 = T.f p • frameU θ φ p := by
  rw [dir_raw,pd_T,frameU,base,sphere]
  ext i
  simp [Component.unit]
  ring

theorem dir_three (p : Coord) : dir θ φ p 3 = T.f p • frameV θ φ p := by
  rw [dir_raw,pd_T,frameV,base,sphere]
  ext i
  simp [Component.unit]
  ring


theorem base_theta (p : Coord) : base θ φ p ⬝ᵥ eθ θ φ = T.f p * p 2 := by
  simp [base,add_dotProduct,sphere_theta,nVec_dot_eθ]

theorem base_phi (p : Coord) : base θ φ p ⬝ᵥ eφ θ φ = T.f p * p 3 := by
  simp [base,add_dotProduct,sphere_phi,nVec_dot_eφ]

theorem base_sphere (p : Coord) : base θ φ p ⬝ᵥ sphere θ φ p = 2 * T.f p := by
  have hs : sphere θ φ p ⬝ᵥ sphere θ φ p = 1 := sphere_mem θ φ p
  rw [base,add_dotProduct,hs,dotProduct_comm,sphere_axial]
  ring

theorem base_sq (p : Coord) : base θ φ p ⬝ᵥ base θ φ p = 4 * T.f p := by
  conv_rhs => rw [show 4 * T.f p = 2 * T.f p + 2 * T.f p by ring]
  conv_lhs => rhs; rw [base]
  rw [dotProduct_add,base_sphere,base,add_dotProduct,sphere_axial,nVec_dot_self]
  ring

theorem frameU_sq (p : Coord) : frameU θ φ p ⬝ᵥ frameU θ φ p = 1 := by
  rw [frameU,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,dotProduct_comm (eθ θ φ) (base θ φ p),
    base_theta,base_sq,eθ_dot_self]
  simp only [smul_eq_mul]
  ring

theorem frameV_sq (p : Coord) : frameV θ φ p ⬝ᵥ frameV θ φ p = 1 := by
  rw [frameV,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,dotProduct_comm (eφ θ φ) (base θ φ p),
    base_phi,base_sq,eφ_dot_self]
  simp only [smul_eq_mul]
  ring

theorem frame_orthogonal (p : Coord) : frameU θ φ p ⬝ᵥ frameV θ φ p = 0 := by
  rw [frameU,frameV,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,dotProduct_comm (eθ θ φ) (base θ φ p),
    base_theta,base_phi,base_sq,eθ_dot_eφ]
  simp only [smul_eq_mul]
  ring

theorem dir_tangent (p : Coord) (i : Index) :
    dir θ φ p i ⬝ᵥ sphere θ φ p = 0 := by
  fin_cases i
  · simp [dir_zero]
  · simp [dir_one]
  · simp [dir_two,frameU,smul_dotProduct,sub_dotProduct,base_sphere,
      dotProduct_comm (eθ θ φ),sphere_theta]
    right
    ring
  · simp [dir_three,frameV,smul_dotProduct,sub_dotProduct,base_sphere,
      dotProduct_comm (eφ θ φ),sphere_phi]
    right
    ring

theorem round_metric (p : Coord) (i j : Index) :
    dir θ φ p i ⬝ᵥ dir θ φ p j = (T.f p)^2 * axis i j := by
  have h := frame_orthogonal θ φ p
  have hh : frameV θ φ p ⬝ᵥ frameU θ φ p = 0 := (dotProduct_comm _ _).trans h
  fin_cases i <;> fin_cases j <;>
    simp [axis,Component.unit,dir_zero,dir_one,dir_two,dir_three,smul_dotProduct,
      dotProduct_smul,frameU_sq,frameV_sq,h,hh,pow_two]


theorem grad_sq (x d : ℝ) (hd : d^2 = 1-x^2) (p : Coord) :
    (U x d).f p ^ 2 + (V x d).f p ^ 2 = (T.f p)^2 * (1 - (X x d).f p ^ 2) := by
  have hx : (X x d).f p + x = T.f p * (2*x+d*p 2) := by
    change x*(2*T.f p-1)+d*T.f p*p 2+x = _
    ring
  have hh : ((X x d).f p+x) * (1 + (p 2*p 2+p 3*p 3)*(1/4)) = 2*x+d*p 2 := by
    rw [hx,mul_right_comm,T_mul,one_mul]
  change (T.f p * (d - ((X x d).f p+x)*p 2*(1/2)))^2 +
    (-(T.f p * ((X x d).f p+x) * p 3 * (1/2)))^2 = _
  linear_combination T.f p ^ 2 * (hd + ((X x d).f p+x)*hh)


def basis (p : Coord) (i : Index) : Ambient := fderiv ℝ (embed θ φ) p (Pi.single i 1)

theorem basis_eq (p : Coord) (i : Index) :
    basis θ φ p i = (unit 0 i,unit 1 i,dir θ φ p i) := by
  have h := ((embed_smooth θ φ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_update p i (p i))
  have hd (j : Index) := hasDerivAt_pi.mp (hasDerivAt_update p i (p i)) j
  simpa only [update_eq_self,Pi.single_apply,Component.unit] using!
    h.unique ((hd 0).prodMk ((hd 1).prodMk (dir_spec θ φ p i)))

def pullMetric (M : Ambient → Ambient → Ambient → ℝ) (p : Coord) : Mat :=
  Matrix.of fun i j => M (embed θ φ p) (basis θ φ p i) (basis θ φ p j)

def pullPotential (A : Ambient → Ambient → ℝ) (p : Coord) : Coord :=
  fun i => A (embed θ φ p) (basis θ φ p i)

end Stereo

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
