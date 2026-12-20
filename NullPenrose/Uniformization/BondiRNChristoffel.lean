module

public import NullPenrose.Uniformization.BondiRNSpacetime

/-!
# Koszul form and sphere-valued reparametrization in the RN chart

The time coordinate has nonzero norm away from the horizon. Only its angular
orthogonality enters the correction for the ambient sphere normal.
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

variable (θ : Voltage) (ha : 0 < a)

lemma angular (A B : Event) : (raw θ ha).g y (horizontal A.2.2) B = (raw θ ha).Q y A B := by
  change coef θ a _ _ _ = coef θ a _ _ _
  simp [coef,horizontal,ang,Gaussian.inner]

local notation "M" => raw θ ha

lemma lower_normal (hx : y.2.2 ∈ S2) {A B : Event} (hA : Tan y.2.2 A) (hB : Tan y.2.2 B) :
    (M).K y A B (N y) = -(M).Q y A B - (M).d y (N y) A B / 2 := by
  rw [Raw.K,(M).d_symm _ A B,(M).d_symm _ B A,N,(M).d_normal hx hA,(M).d_normal hx hB,
    angular θ ha,angular θ ha,(M).Q_symm _ B A]
  ring

lemma R_normal (T : Tetrad) (hx : y.2.2 ∈ S2) {A B C D : Event}
    (hA : Tan y.2.2 A) (hB : Tan y.2.2 B) (hC : Tan y.2.2 C) (hD : Tan y.2.2 D) :
    T.R (M) y A B C D = (M).naive y A B C D +
      Gaussian.inner B D * (M).K y A C (N y) + Gaussian.inner A C * (M).K y B D (N y) -
      Gaussian.inner A D * (M).K y B C (N y) - Gaussian.inner B C * (M).K y A D (N y) +
      T.contract ((M).K y A C) ((M).K y B D) - T.contract ((M).K y B C) ((M).K y A D) := by
  rw [lower_normal θ ha hx hA hC,lower_normal θ ha hx hB hD,
    lower_normal θ ha hx hB hC,lower_normal θ ha hx hA hD]
  unfold Tetrad.R Raw.G Raw.naive N
  ring

theorem riemann (F : Param) {u v : Event} (ht : (F.tetrad u v).Valid (M) F.y)
    (A B C D : Event) :
    Gaussian.Coordinates.R (F.metric (M)) u v A B C D =
      (F.tetrad u v).R (M) F.y (F.L A) (F.L B) (F.L C) (F.L D) := by
  rw [Gaussian.Coordinates.R,F.principal,F.contract (M) ht,F.contract (M) ht,
    R_normal θ ha _ ht.hx (F.tan A) (F.tan B) (F.tan C) (F.tan D)]
  ring

def christoffel (θ : Voltage) (a r : ℝ) (A B : Event) : Event :=
  (-speed θ a r / 2 * A.1 * B.1 + r * Gaussian.inner A B,
   f θ a r * speed θ a r / 2 * A.1 * B.1 +
     speed θ a r / 2 * (A.2.1 * B.1 + B.2.1 * A.1) - r * f θ a r * Gaussian.inner A B,
   (A.2.1/r) • B.2.2 + (B.2.1/r) • A.2.2)

lemma christoffel_tan (r : ℝ) {x : V3} {A B : Event}
    (hA : Tan x A) (hB : Tan x B) :
    Tan x (christoffel θ a r A B) := by
  simp only [Tan,christoffel,add_dotProduct,smul_dotProduct,smul_eq_mul,
    show A.2.2 ⬝ᵥ x = 0 from hA,show B.2.2 ⬝ᵥ x = 0 from hB,mul_zero,add_zero]

lemma koszul (hr : a/2 < y.2.1) {A B C : Event}
    (hA : Tan y.2.2 A) (hB : Tan y.2.2 B) (hC : Tan y.2.2 C) :
    (M).K y A B C = (M).g y (christoffel θ a y.2.1 A B) C := by
  have hp := (half_pos ha).trans hr
  rw [Raw.K,first_tan θ ha hr _ hB hC,first_tan θ ha hr _ hA hC,
    first_tan θ ha hr _ hA hB,metric_eq θ ha hr.le (christoffel_tan θ _ hA hB)]
  simp only [metric,christoffel,Gaussian.inner,add_dotProduct,smul_dotProduct,smul_eq_mul]
  field_simp
  ring

lemma contracted (hr : a/2 < y.2.1) (ht : T.Valid (M) y) {A B C D : Event}
    (hA : Tan y.2.2 A) (hB : Tan y.2.2 B) (hC : Tan y.2.2 C) (hD : Tan y.2.2 D) :
    T.contract ((M).K y A B) ((M).K y C D) =
      metric θ a y.2.1 (christoffel θ a y.2.1 A B) (christoffel θ a y.2.1 C D) := by
  have he := ht.contract_pair (christoffel θ a y.2.1 A B) (christoffel θ a y.2.1 C D)
  rw [metric_eq θ ha hr.le (christoffel_tan θ _ hA hB)] at he
  rw [←he]
  simp only [Tetrad.contract,koszul θ ha hr hA hB ht.hl,koszul θ ha hr hA hB ht.hn,
    koszul θ ha hr hA hB ht.hu,koszul θ ha hr hA hB ht.hv,
    koszul θ ha hr hC hD ht.hl,koszul θ ha hr hC hD ht.hn,
    koszul θ ha hr hC hD ht.hu,koszul θ ha hr hC hD ht.hv]

lemma G_tan (hr : a/2 < y.2.1) (A B : Event) {C D : Event}
    (hC : Tan y.2.2 C) (hD : Tan y.2.2 D) :
    (M).G y A B C D = (M).dd y A B C D := by
  simp [Raw.G,first_tan θ ha hr _ hC hD,horizontal]

lemma Q_tan {A : Event} (hA : Tan y.2.2 A) (B : Event) :
    (M).Q y A B = y.2.1 ^ 2 * Gaussian.inner A B := by
  change coef θ a y (horizontal A.2.2) (horizontal B.2.2) = _
  simp [coef,horizontal,ang,Gaussian.inner,dotProduct_comm y.2.2 A.2.2,
    show A.2.2 ⬝ᵥ y.2.2 = 0 from hA]
end Ambient

end Exterior

end NullPenrose.ShearedFit.RN
