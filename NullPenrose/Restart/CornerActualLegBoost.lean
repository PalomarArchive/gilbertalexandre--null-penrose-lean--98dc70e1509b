module

public import NullPenrose.Restart.CornerActualLegConnection

/-!
# The two independent affine normalizations at the upper cut
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

variable {g : Spacetime → Mat} {x : Plane} {a : ℝ} {l u : Plane → ℝ}

def oldCut (a : ℝ) (l : Plane → ℝ) (x : Plane) : ℝ := a / l x

def ratio (u l : Plane → ℝ) (x : Plane) : ℝ := u x / l x

theorem sharp_smul (G : Mat) (c : ℝ) (k : Plane →L[ℝ] ℝ) :
    sharp G (c • k) = c • sharp G k := by
  have he : (![0,0,(c • k) ![1,0],(c • k) ![0,1]] : Spacetime) =
      c • ![0,0,k ![1,0],k ![0,1]] := by
    funext i
    fin_cases i <;> simp
  rw [sharp,he,mulVec_smul]
  rfl

theorem shape_smul (G : Mat) (H : Index → Mat) (w : Plane) (c : ℝ) (k : Plane →L[ℝ] ℝ) :
    shape G H w (c • k) = c * shape G H w k := by
  simp only [shape,sharp_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ratio_positive (hl : 0 < l x) (hu : 0 < u x) : 0 < ratio u l x :=
  div_pos hu hl

theorem oldCut_smooth (a : ℝ) (hl : 0 < l x) (h : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (oldCut a l) x := contDiffAt_const.div h hl.ne'

theorem ratio_smooth (hl : 0 < l x) (h : ContDiffAt ℝ ∞ l x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (ratio u l) x := hu.div h hl.ne'

theorem reversed_parameter (a : ℝ) (l u : Plane → ℝ) (z : Parameters) :
    height (oldCut a l) (ratio u l) z = (a - z.1 * u z.2) / l z.2 := by
  rw [height,oldCut,ratio,sub_div,mul_div_assoc]

theorem quotient_rule (hl : 0 < l x) (h : ContDiffAt ℝ ∞ l x)
    (hu : ContDiffAt ℝ ∞ u x) (w : Plane) :
    u x / l x * fderiv ℝ l x w + l x * fderiv ℝ (fun y => u y / l y) x w =
      fderiv ℝ u x w := by
  have he : (fun y => u y / l y) * l =ᶠ[𝓝 x] u :=
    (h.continuousAt.eventually_ne hl.ne').mono fun _ hh => div_mul_cancel₀ _ hh
  have hd := (((hu.div h hl.ne').differentiableAt (by simp)).hasFDerivAt.mul
    (h.differentiableAt (by simp)).hasFDerivAt)
  exact DFunLike.congr_fun (hd.unique ((hu.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq he)) w

theorem oldCut_deriv (a : ℝ) (hl : 0 < l x) (h : ContDiffAt ℝ ∞ l x) :
    fderiv ℝ (oldCut a l) x =
      (-(oldCut a l x / l x)) • fderiv ℝ l x := by
  ext w
  have he := quotient_rule hl h (contDiffAt_const (c := a)) w
  simp at he
  unfold oldCut
  simp only [_root_.smul_apply,smul_eq_mul]
  field_simp at he ⊢
  linarith

theorem ratio_deriv (hl : 0 < l x) (hu : 0 < u x)
    (h : ContDiffAt ℝ ∞ l x) (hu' : ContDiffAt ℝ ∞ u x) (w : Plane) :
    fderiv ℝ (ratio u l) x w / ratio u l x =
      fderiv ℝ u x w / u x - fderiv ℝ l x w / l x := by
  have he := quotient_rule hl h hu' w
  unfold ratio
  field_simp at he ⊢
  linarith

def physicalShape (G B : Mat) (w : Plane) (k : Plane →L[ℝ] ℝ) : ℝ :=
  ∑ i ∈ screen 1 0, embed w i * ∑ j ∈ screen 1 0, sharp G k j * B j i

theorem shape_rescale {G B : Mat} {H : Index → Mat} {c : ℝ}
    (hB : ∀ i ∈ screen 1 0, ∀ j ∈ screen 1 0, H 0 i j / 2 = c * B i j)
    (w : Plane) (k : Plane →L[ℝ] ℝ) :
    shape G H w k = c * physicalShape G B w k := by
  simp only [shape,physicalShape,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [hB j hj i hi]
  ring

/-- Optical quantities read in the physical affine normalization at the
upper corner. The lower chart is already rescaled by `l`; its constant
generator parameter surfaces tilt by `(a/l) dl`. -/
structure Reading (G : Mat) (H : Index → Mat) (a : ℝ) (l u : Plane → ℝ)
    (x : Plane) (B : Mat) (ρ : Plane → ℝ) : Prop where
  firstForm : ∀ i ∈ screen 1 0, ∀ j ∈ screen 1 0, H 0 i j / 2 = l x * B i j
  connection : ∀ w, connectionForm H w =
    ρ w - oldCut a l x * physicalShape G B w (fderiv ℝ l x) + fderiv ℝ l x w / l x
  upper : ∀ w, ρ w = -(fderiv ℝ u x w / u x)

theorem Reading.torsion_zero {B : Mat} {ρ : Plane → ℝ}
    (hl : 0 < l x) (hu : 0 < u x)
    (h : ContDiffAt ℝ ∞ l x) (hu' : ContDiffAt ℝ ∞ u x)
    (hr : Gauge.Regular g (point (oldCut a l) (ratio u l) (0,x)))
    (hJ : BlockJet 1 0 (g (point (oldCut a l) (ratio u l) (0,x)))
      (pdM g (point (oldCut a l) (ratio u l) (0,x))))
    (ha : pdM g (point (oldCut a l) (ratio u l) (0,x)) 1 0 0 = 0)
    (hq : Reading (g (point (oldCut a l) (ratio u l) (0,x)))
      (pdM g (point (oldCut a l) (ratio u l) (0,x))) a l u x B ρ) (w : Plane) :
    (leg g (oldCut a l) (ratio u l)).torsion g x w = 0 := by
  rw [torsion (oldCut_smooth a hl h) (ratio_smooth hl h hu') (ratio_positive hl hu) hr hJ ha,
    hq.connection,hq.upper,oldCut_deriv a hl h,shape_smul,shape_rescale hq.firstForm,
    ratio_deriv hl hu h hu']
  field_simp
  ring


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
