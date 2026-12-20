module

public import NullPenrose.Uniformization.BondiRNChristoffel

/-!
# Riemann curvature in the exterior splitting

The two radial directions and the spherical screen are kept separate.
The formula holds for arbitrary tangent slots, so a null tetrad need not
follow the principal radial directions.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.ShearedFit.RN

open Real Set Filter Topology MeasureTheory
open NullPenrose.SphereCalculus NullPenrose.Matrix2x2
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance

namespace Exterior

open Matrix NullPenrose.Uniformization NullPenrose.Potential NullPenrose.Fit
open NullPenrose.Characteristic.Momentum (hat_frame ehat_dot ehat_tan)

variable {θ : Voltage} {Z : Test θ} {S : Complete} {r s : ℝ}

open Horizon Horizon.Gaussian NullPenrose.Characteristic
open Collar (ell other horizontal Tan)
open Horizon.Gaussian.Normal (N)
open scoped ContDiff

namespace Ambient

variable {a : ℝ} {y : Event} {T : Tetrad}

def radial (θ : Voltage) (a r : ℝ) (A B : Event) :=
  -f θ a r * A.1 * B.1 - A.1 * B.2.1 - A.2.1 * B.1

def angularPart (r : ℝ) (A B : Event) := r^2 * Gaussian.inner A B

lemma radial_symm (θ : Voltage) (a r : ℝ) (A B : Event) :
    radial θ a r A B = radial θ a r B A := by
  unfold radial
  ring

lemma angular_symm (r : ℝ) (A B : Event) :
    angularPart r A B = angularPart r B A := by rw [angularPart,angularPart,inner_symm]

variable (θ : Voltage) (ha : 0 < a)
local notation "M" => raw θ ha

lemma split (hr : a/2 < y.2.1) {A : Event} (hA : Tan y.2.2 A) (B : Event) :
    (M).g y A B = radial θ a y.2.1 A B + angularPart y.2.1 A B := by
  rw [metric_eq θ ha hr.le hA]
  rfl

def value (θ : Voltage) (a r : ℝ) (A B C D : Event) :=
  let H := radial θ a r
  let G := angularPart r
  (-acceleration θ a r)/2 * (H A D * H B C - H A C * H B D) -
    speed θ a r / (2*r) *
      (H A D * G B C + G A D * H B C - H A C * G B D - G A C * H B D) +
    (1 - f θ a r) / r^2 * (G A D * G B C - G A C * G B D)

lemma curvature (hr : a/2 < y.2.1) (ht : T.Valid (M) y) {A B C D : Event}
    (hA : Tan y.2.2 A) (hB : Tan y.2.2 B) (hC : Tan y.2.2 C) (hD : Tan y.2.2 D) :
    T.R (M) y A B C D = value θ a y.2.1 A B C D := by
  have hp := (half_pos ha).trans hr
  rw [Tetrad.R,G_tan θ ha hr _ _ hB hD,G_tan θ ha hr _ _ hA hC,
    G_tan θ ha hr _ _ hB hC,G_tan θ ha hr _ _ hA hD,
    second_tan θ ha hr _ _ hB hD,second_tan θ ha hr _ _ hA hC,
    second_tan θ ha hr _ _ hB hC,second_tan θ ha hr _ _ hA hD,
    Q_tan θ ha hA,Q_tan θ ha hB,Q_tan θ ha hB,Q_tan θ ha hA,
    contracted θ ha hr ht hA hC hB hD,contracted θ ha hr ht hB hC hA hD]
  simp only [value,metric,christoffel,radial,angularPart,Gaussian.inner,
    add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    dotProduct_comm D.2.2 B.2.2,dotProduct_comm D.2.2 A.2.2,dotProduct_comm D.2.2 C.2.2,
    dotProduct_comm C.2.2 A.2.2,dotProduct_comm C.2.2 B.2.2,dotProduct_comm B.2.2 A.2.2]
  field_simp
  ring
end Ambient

end Exterior

end NullPenrose.ShearedFit.RN
