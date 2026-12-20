module

public import NullPenrose.Uniformization.BondiCoulombEquations
public import NullPenrose.Uniformization.FGMaxwellForms
public import NullPenrose.Characteristic.SachsTotal

/-!
# Static Coulomb forms and their intrinsic traces

The radial two-form uses the retarded-time plane. Its companion
is charge times the oriented sphere form. Their mixed angular
waves vanish exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Coulomb

open Real Rest Rest.Affine


open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.Characteristic NullPenrose.ShearedFit
open Rest.Affine.Transport
open FG.GaussianEnd.Warped.Charged
open Collar (Tan horizontal)
open Matrix
namespace Model

variable (D : Model)

def value (r : ℝ) := D.Q / D.radius r ^ 2

lemma value_smooth : ContDiff ℝ ∞ D.value :=
  contDiff_const.div (D.radius_smooth.pow 2) fun r => pow_ne_zero 2 (D.radius_pos r).ne'

def W : EM.TwoForm := electric D.value (D.value_smooth.of_le (by simp))

def U : EM.TwoForm := magnetic (-D.Q)

lemma W_eq (z u v : Event) : D.W.F z u v = D.value z.1 * (u.1*v.2.1 - u.2.1*v.1) := rfl

lemma U_eq (z u v : Event) : D.U.F z u v = D.Q * (z.2.2 ⬝ᵥ (u.2.2 ⨯₃ v.2.2)) := by
  rw [U,magnetic_eq,neg_neg]
  rfl

lemma W_closed (z : Event) : D.W.ClosedAt z := electric_closed _

lemma U_closed {z : Event} (h : z.2.2 ⬝ᵥ z.2.2 = 1) : D.U.ClosedAt z :=
  magnetic_closed _ h


lemma W_wave (z : ℝ × V3) : D.W.wave z = 0 := by
  ext i
  change D.W.F _ _ _ = 0
  rw [D.W_eq]
  simp [Collar.ell,Collar.horizontal]

lemma U_wave (z : ℝ × V3) : D.U.wave z = 0 := by
  ext i
  change D.U.F _ _ _ = 0
  rw [D.U_eq]
  simp [Collar.ell,Collar.horizontal]

lemma W_radiation : D.W.radiation = 0 := by
  funext z
  rw [EM.TwoForm.radiation,D.W_wave]
  simp [tproj]

lemma U_radiation : D.U.radiation = 0 := by
  funext z
  rw [EM.TwoForm.radiation,D.U_wave]
  simp [tproj]

lemma W_density (z : ℝ × V3) : D.W.density z = 0 := by
  simp [EM.TwoForm.density,EM.TwoForm.axial,D.W_eq,Collar.horizontal,dotProduct,Fin.sum_univ_three]

lemma U_density (z : ℝ × V3) : D.U.density z = D.Q * (z.2 ⬝ᵥ z.2) := by
  simp [EM.TwoForm.density,EM.TwoForm.axial,D.U_eq,Collar.atH,Collar.horizontal,
    EM.TwoForm.basis,crossProduct,dotProduct,Fin.sum_univ_three]
  ring


lemma W_scaled : ScaledOrder 1 2 D.W.radiation := by
  rw [D.W_radiation]
  exact Compact.Profile.scaled (show Compact.Profile 1 (0 : Base3 → V3) 0 from
    ⟨contDiff_const,contDiff_const,Eventually.of_forall fun _ _ => (smul_zero _).symm⟩) _

lemma U_scaled : ScaledOrder 1 2 D.U.radiation := by
  rw [D.U_radiation,← D.W_radiation]
  exact D.W_scaled

lemma electric_charge (C : Cut) : Light.charge C D.U = D.Q := by
  have he (x : Sph) : C.radius (pt x)^2 * initialFlux C D.U (pt x) = D.Q := by
    rw [initialFlux,graphFlux,D.U_density,EM.TwoForm.current,D.U_radiation]
    have hr := C.positive (pt x)
    simp [pt_dot_self]
    field_simp
  simp [Light.charge,he]

lemma magnetic_charge (C : Cut) : Light.charge C D.W = 0 := by
  simp [Light.charge,initialFlux,graphFlux,D.W_density,EM.TwoForm.current,D.W_radiation]

lemma total (C : Cut) : Light.total C D.W D.U = |D.Q| := by
  simp [Light.total,D.electric_charge,D.magnetic_charge,Real.sqrt_sq_eq_abs]

end Model

end Coulomb
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
