module

public import NullPenrose.Characteristic.ShearTrace
public import NullPenrose.ShearedComplete.PolarLaw

/-!
# The transformed vector equation on an individual ray

Under a change of observer the angular Cartan term and the torsion
receive different corrections. Their difference obeys the same
momentum equation, including the shift in the matter current.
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

open Optics

namespace Tilt

def shift (X : ShearRay) (b : Plane) (s : ℝ) : Plane :=
  s • (expansion X s *ᵥ P (E X s) b) - P (E X s) b

def angular (X : ShearRay) (b : Plane) (s : ℝ) : Plane :=
  E X s *ᵥ b - s • P (E₁ X s) b

def minus (X : ShearRay) (b : Plane) (s : ℝ) : Plane :=
  angular X b s - shift X b s

def plus (X : ShearRay) (b : Plane) (s : ℝ) : Plane :=
  angular X b s + shift X b s

lemma angular_eq {X : ShearRay} {s : ℝ} (hs : s ∈ Icc 0 X.T) (b : Plane) :
    angular X b s = E X s *ᵥ b -
      s • ((expansion X s).trace • P (E X s) b - expansion X s *ᵥ P (E X s) b) := by
  rw [angular, ← velocity X s hs.1, p_deriv_algebra (symmetric hs)]

lemma minus_eq {X : ShearRay} {s : ℝ} (hs : s ∈ Icc 0 X.T) (b : Plane) :
    minus X b s = E X s *ᵥ b + (1 - s * (expansion X s).trace) • P (E X s) b := by
  rw [minus, angular_eq hs, shift]
  module

lemma variation (A : M2) (p z : Plane) (s j : ℝ) :
    A *ᵥ z + ((1 - s * A.trace) • (A.trace • p - A *ᵥ p) +
      -(1 * A.trace + s * (2 * (A.det - j) - A.trace ^ 2)) • p) =
    A *ᵥ (z - s • (A.trace • p - A *ᵥ p) + (s • (A *ᵥ p) - p)) + (2*s*j) • p := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, characteristic A p]
  module

theorem minus_deriv {X : ShearRay} {s : ℝ} (hs : s ∈ Ioo 0 X.T) (b : Plane) :
    HasDerivAt (minus X b)
      (expansion X s *ᵥ plus X b s + (2*s*X.j s) • P (E X s) b) s := by
  have h := (action_deriv hs b).add
    (((((hasDerivAt_id' s).mul (derivative_trace hs)).const_sub 1)).smul (p_deriv hs b))
  have hc := Ioo_subset_Icc_self hs
  rw [plus, angular_eq hc, shift, ← variation]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  exact minus_eq (Ioo_subset_Icc_self ht) b

def current (X : ShearRay) (b : Plane) (s : ℝ) (J : Plane) : Plane :=
  J - (2*s*X.j s) • b

def torsion (X : ShearRay) (b : Plane) (s : ℝ) (W : Plane) : Plane :=
  W + s • ((inverse (E X s) * E₁ X s)ᵀ *ᵥ b) - b

lemma P_torsion {X : ShearRay} {s : ℝ} (hs : s ∈ Icc 0 X.T) (b W : Plane) :
    P (E X s) (torsion X b s W) = P (E X s) W + shift X b s := by
  rw [torsion, P_sub, P_add, P_smul, P_dual hs, shift, add_sub_assoc]

lemma P_current (X : ShearRay) (s : ℝ) (b J : Plane) :
    P (E X s) (current X b s J) = P (E X s) J - (2*s*X.j s) • P (E X s) b := by
  rw [current, P_sub, P_smul]

/-- The change in Cartan covector and torsion along the same old generator. -/
theorem vector_deriv (S : Physical) (ω : ℝ × ℝ) {s : ℝ}
    (hs : s ∈ Ioo 0 (S.X ω).T) (b : Plane) :
    HasDerivAt (fun t => S.derivativeForm ω t + minus (S.X ω) b t)
      (expansion (S.X ω) s *ᵥ (S.plusForm ω s + plus (S.X ω) b s) -
        P (E (S.X ω) s) (current (S.X ω) b s (Polar.components S.Jm ω s))) s := by
  have h : HasDerivAt (S.derivativeForm ω) (expansion (S.X ω) s *ᵥ S.plusForm ω s -
      P (E (S.X ω) s) (Polar.components S.Jm ω s)) s :=
    hasDerivAt_pi.mpr (S.vector_equation ω hs)
  refine (h.add (minus_deriv hs b)).congr_deriv ?_
  rw [P_current, Matrix.mulVec_add]
  abel

end Tilt

end

end NullPenrose.ShearedFit
