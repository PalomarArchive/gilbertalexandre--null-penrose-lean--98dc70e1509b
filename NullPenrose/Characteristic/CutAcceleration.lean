module

public import NullPenrose.Characteristic.CutPush

/-!
# The second fundamental form of the actual cut

A great circle in the uniformizing sky gives a curve on the terminal
surface. We differentiate its velocity in the original spacetime.
The ordinary second derivative includes the angular chart correction.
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

open Collar (graphPoint cutDir cutCurve cutVelocity)

local notation "C" => S.normalized
local notation "P" => S.input.map

def velocity (x a : V3) (t : ℝ) := S.V (gc x a t) (-sin t • x + cos t • a)

def accel (x a : V3) := deriv (S.velocity x a) 0

def form (x a : V3) :=
  -(G.M.g (S.cut x) (S.accel x a) (S.normal x) +
    G.M.K (S.cut x) (S.V x a) (S.V x a) (S.normal x))

def pressure (θ φ : ℝ) :=
  let x := nVec θ φ
  (S.form x (eθ θ φ) + S.form x (eφ θ φ)) / S.R x ^ 2

def hess (x a : V3) := fderiv ℝ (tgrad (C).S.T) x a ⬝ᵥ a

lemma tangential {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) (t : ℝ) :
    (-sin t • x + cos t • a) ⬝ᵥ gc x a t = 0 := by
  simp only [gc,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    show x ⬝ᵥ x = 1 from hx,ha,hu,dotProduct_comm x a]
  ring

lemma velocity_deriv {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) (t : ℝ) :
    HasDerivAt (fun t => S.cut (gc x a t)) (S.velocity x a t) t := by
  have h := hasDerivAt_gc x a t
  have hd := (S.T_C6.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t h
  have hp := (S.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t h
  rw [velocity,V,k,tgrad_dot_tan (tangential hx ha hu t)]
  exact hd.prodMk ((hasDerivAt_const t (0:ℝ)).prodMk hp)

lemma push_velocity {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) (t : ℝ) :
    S.velocity x a t = (P).D (S.target (gc x a t)) (cutVelocity (C).S.T x a t) :=
  (S.push_dir (tangential hx ha hu t)).symm

lemma velocity_zero (x a : V3) : S.velocity x a 0 = S.V x a := by simp [velocity,gc_zero]

lemma target_velocity {x : V3} (hx : x ∈ S2) (a : V3) :
    HasDerivAt (cutVelocity (C).S.T x a) (S.hess x a,0,-x) 0 := by
  have hg := ((contDiff_tgrad ((C).S.time.of_le (by norm_num))).differentiable
    one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_gc_zero x a)
    (gc_zero x a).symm
  have hh := hasDerivAt_dot hg (hasDerivAt_gc' x a 0)
  have hd := hh.prodMk ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_gc' x a 0))
  unfold cutVelocity
  simpa [Function.comp_def,gc_zero,cutDir,hess,dotProduct_neg,tgrad_tan _ _ hx] using hd

lemma push_accel {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    HasDerivAt (S.velocity x a)
      ((P).H (S.target x) (S.dir x a) (S.dir x a) +
        (P).D (S.target x) (S.hess x a,0,-x)) 0 := by
  have hp := ((P).D_C3.differentiable (by norm_num) (S.target x)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (S.target_deriv ha) (by rw [gc_zero])
  refine ((hp.clm_apply (S.target_velocity hx a)).congr_of_eventuallyEq
    (Eventually.of_forall (S.push_velocity hx ha hu))).congr_deriv ?_
  rw [Function.comp_apply,gc_zero,Collar.cutVelocity_zero]
  rfl

lemma accel_eq {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) (hu : a ⬝ᵥ a = 1) :
    S.accel x a = (S.target_at hx).chart.H 0 (S.dir x a) (S.dir x a) +
      S.hess x a • S.outgoing x := by
  have ht : Tan (S.target x).2.2 (S.dir x a) := ha
  have he : ((S.hess x a,0,-x) : Event) = S.hess x a • ell - Normal.N (S.target x) := by
    simp [Normal.N,target,base,graphPoint,atH,ell,horizontal]
  rw [accel,(S.push_accel hx ha hu).deriv,(S.target_at hx).hessian ht ht,
    show inner (S.dir x a) (S.dir x a) = 1 from hu,one_smul,he,map_sub,map_smul,S.push_ell hx]
  abel

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
