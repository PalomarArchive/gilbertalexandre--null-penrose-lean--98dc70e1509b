module

public import NullPenrose.Restart.PulseRadiation

/-!
# The exact optical potential on the spacetime collar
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

/-- The characteristic profiles are evaluated at physical time and height. -/
def along (x d : ℝ) (f : Scalar) (p : Coord) := f (0,(X x d).f p) (p 0)

theorem along_smooth (x d : ℝ) {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) :
    ContDiff ℝ ∞ (along x d f) :=
  (valid_profile 0 x d hf).smooth

theorem pd_along (x d : ℝ) {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry)
    (p : Coord) (i : Index) :
    pd i (along x d f) p =
      ((U x d).f p * unit 2 i + (V x d).f p * unit 3 i) * along x d (dx f) p +
      unit 0 i * along x d (dy f) p := by
  change pd i (profile 0 x d f).f p = _
  unfold profile
  rw [pd_lift hf (valid_X 0 x d).smooth (valid_y 0).smooth]
  change pd i (X x d).f p * _ + pd i (fun z => z 0) p * _ = _
  rw [pd_X,pd_coordinate]
  rfl

def exterior (A : Coord → Coord) (p : Coord) : Mat :=
  Matrix.of fun i j => pd i (fun z => A z j) p - pd j (fun z => A z i) p

theorem exterior_closed {A : Coord → Coord} (h : ContDiff ℝ ∞ A) (p : Coord) :
    ClosedAt (exterior A) p := by
  intro i j k
  have hs (i : Index) := contDiff_pi.mp h i
  have hd (i j k : Index) : pd i (fun z => exterior A z j k) p =
      pd i (pd j (fun z => A z k)) p - pd i (pd k (fun z => A z j)) p :=
    ((pd_spec (pd_smooth (hs k) j) p i).fun_sub (pd_spec (pd_smooth (hs j) k) p i)).deriv
  rw [hd,hd,hd,pd_mixed (hs k) i j,pd_mixed (hs j) i k,pd_mixed (hs i) j k]
  ring

namespace Fields

variable (F : Fields) (x d : ℝ)

/-- The radial and angular coefficients of the global potential. -/
def electricPotential (p : Coord) :=
  p 1 * (-along x d F.E p + p 1 * along x d F.D p)

def angularPotential (p : Coord) :=
  along x d F.α p + p 1 * along x d F.k p

def potential (p : Coord) : Coord :=
  ![F.electricPotential x d p, 0,
    F.angularPotential x d p * (U x d).f p, F.angularPotential x d p * (V x d).f p]

theorem electricPotential_smooth : ContDiff ℝ ∞ (F.electricPotential x d) :=
  (valid_n 0).smooth.mul ((along_smooth x d F.he).neg.add
    ((valid_n 0).smooth.mul (along_smooth x d F.D_smooth)))

theorem angularPotential_smooth : ContDiff ℝ ∞ (F.angularPotential x d) :=
  (along_smooth x d F.hα).add
    ((valid_n 0).smooth.mul (along_smooth x d F.k_smooth))

theorem potential_smooth : ContDiff ℝ ∞ (F.potential x d) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact F.electricPotential_smooth x d
  · exact contDiff_const
  · exact (F.angularPotential_smooth x d).mul (valid_U 0 x d).smooth
  · exact (F.angularPotential_smooth x d).mul (valid_V 0 x d).smooth


theorem pd_product {f g : Coord → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i : Index) (p : Coord) : pd i (fun z => f z * g z) p =
    pd i f p * g p + f p * pd i g p := by
  simpa only [update_eq_self] using! ((pd_spec hf p i).fun_mul (pd_spec hg p i)).deriv

theorem pd_electricPotential (p : Coord) (i : Index) :
    pd i (F.electricPotential x d) p =
    unit 1 i * (-along x d F.E p + p 1 * along x d F.D p) +
      p 1 * (-pd i (along x d F.E) p + (unit 1 i * along x d F.D p +
        p 1 * pd i (along x d F.D) p)) := by
  have h := pd_spec (valid_n 0).smooth p i
  have hd := h.fun_mul (pd_spec (along_smooth x d F.D_smooth) p i)
  have he := h.fun_mul ((pd_spec (along_smooth x d F.he) p i).fun_neg.fun_add hd)
  have hn : n.f = fun z => z 1 := rfl
  simpa only [update_eq_self,hn,pd_coordinate] using! he.deriv

theorem pd_angularPotential (p : Coord) (i : Index) :
    pd i (F.angularPotential x d) p =
    pd i (along x d F.α) p + (unit 1 i * along x d F.k p +
      p 1 * pd i (along x d F.k) p) := by
  have hd := (pd_spec (valid_n 0).smooth p i).fun_mul
    (pd_spec (along_smooth x d F.k_smooth) p i)
  have he := (pd_spec (along_smooth x d F.hα) p i).fun_add hd
  have hn : n.f = fun z => z 1 := rfl
  simpa only [update_eq_self,hn,pd_coordinate] using! he.deriv

theorem field_explicit (p : Coord) :
    F.field x d p =
      let a := along x d
      let m := a F.t p + p 1 * (a (dy F.k) p + a (dx F.E) p + p 1 * -a (dx F.D) p)
      Coefficients.form (a F.E p + p 1 * (-2 * a F.D p + p 1 * 0))
        (m * (U x d).f p) (m * (V x d).f p)
        (a F.k p * (U x d).f p) (a F.k p * (V x d).f p) := by
  unfold field radiation
  dsimp only
  rw [ev_skew]
  rfl


set_option maxHeartbeats 1400000 in
theorem field_exact (hα : dy F.α = F.t) :
    F.field x d = exterior (F.potential x d) := by
  funext p
  have hr := pd_radial x d 0 (.inl rfl) p
  have hs := pd_radial x d 1 (.inr rfl) p
  have hzero (i : Index) : pd i (fun _ => 0) p = 0 := deriv_const _ _
  have hu := pd_product (F.angularPotential_smooth x d) (valid_U 0 x d).smooth
  have hv := pd_product (F.angularPotential_smooth x d) (valid_V 0 x d).smooth
  rw [F.field_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Coefficients.form,exterior,potential,hzero,hu,hv,
      F.pd_electricPotential,F.pd_angularPotential,
      pd_along x d F.hα,pd_along x d F.k_smooth,pd_along x d F.he,
      pd_along x d F.D_smooth,hr.2.1,hr.2.2,hs.2.1,hs.2.2,pd_UV,
      Component.unit,hα] <;> ring

theorem field_closed (hα : dy F.α = F.t) (p : Coord) :
    ClosedAt (F.field x d) p := by
  rw [F.field_exact x d hα]
  exact exterior_closed (F.potential_smooth _ _) p

end Fields

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
