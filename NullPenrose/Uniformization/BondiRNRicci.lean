module

public import NullPenrose.Uniformization.BondiRNCurvature

/-!
# Trace identities for the time-radius plane and spherical screen

For every tangent Lorentz tetrad the two projected metrics have trace two,
and their mixed contraction vanishes.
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
local notation "M" => raw θ ha

def base (A : Event) : Event := (A.1,A.2.1,0)

lemma base_pair (hr : a/2 < y.2.1) (A : Event) :
    ⇑((M).g y (base A)) = radial θ a y.2.1 A := by
  funext B
  rw [metric_eq θ ha hr.le (by simp [Tan,base] : Tan y.2.2 (base A))]
  simp [metric,radial,base]

lemma screen_pair (hr : a/2 < y.2.1) {A : Event} (hA : Tan y.2.2 A) :
    ⇑((M).g y (horizontal A.2.2)) = angularPart y.2.1 A := by
  funext B
  rw [metric_eq θ ha hr.le (show Tan y.2.2 (horizontal A.2.2) from hA)]
  simp [metric,angularPart,horizontal,Gaussian.inner]

variable (hr : a/2 < y.2.1) (ht : T.Valid (raw θ ha) y)
include hr ht

lemma radial_pair (A B : Event) :
    T.contract (radial θ a y.2.1 A) (radial θ a y.2.1 B) = radial θ a y.2.1 A B := by
  have h := ht.contract_pair (base A) (base B)
  change T.contract _ _ = (⇑((M).g y (base A))) (base B) at h
  simp only [base_pair θ ha hr] at h
  exact h

lemma angular_pair {A B : Event} (hA : Tan y.2.2 A) (hB : Tan y.2.2 B) :
    T.contract (angularPart y.2.1 A) (angularPart y.2.1 B) = angularPart y.2.1 A B := by
  have h := ht.contract_pair (horizontal A.2.2) (horizontal B.2.2)
  simp only [screen_pair θ ha hr hA,screen_pair θ ha hr hB] at h
  exact h

lemma mixed_pair (A : Event) {B : Event} (hB : Tan y.2.2 B) :
    T.contract (radial θ a y.2.1 A) (angularPart y.2.1 B) = 0 := by
  have h := ht.contract_pair (base A) (horizontal B.2.2)
  simp only [base_pair θ ha hr,screen_pair θ ha hr hB] at h
  rw [h]
  simp [radial,horizontal]

lemma radial_trace :
    radial θ a y.2.1 T.u T.u + radial θ a y.2.1 T.v T.v -
      radial θ a y.2.1 T.l T.n - radial θ a y.2.1 T.n T.l = 2 := by
  have h₁ := radial_pair θ ha hr ht ell other
  have h₂ := radial_pair θ ha hr ht other other
  simp only [Tetrad.contract,radial,ell,other] at h₁ h₂ ⊢
  linear_combination -2 * h₁ + f θ a y.2.1 * h₂

lemma angular_trace :
    angularPart y.2.1 T.u T.u + angularPart y.2.1 T.v T.v -
      angularPart y.2.1 T.l T.n - angularPart y.2.1 T.n T.l = 2 := by
  have hu := ht.uu
  have hv := ht.vv
  have hl := ht.ln
  have hn := ht.nl
  rw [split θ ha hr ht.hu] at hu
  rw [split θ ha hr ht.hv] at hv
  rw [split θ ha hr ht.hl] at hl
  rw [split θ ha hr ht.hn] at hn
  linear_combination hu + hv - hl - hn - radial_trace θ ha hr ht

lemma ricci_trace {A B : Event} (hA : Tan y.2.2 A) (hB : Tan y.2.2 B) :
    T.ricci (M) y A B =
      (-(acceleration θ a y.2.1)/2 - speed θ a y.2.1 / y.2.1) * radial θ a y.2.1 A B +
      ((1 - f θ a y.2.1) / y.2.1^2 - speed θ a y.2.1 / y.2.1) * angularPart y.2.1 A B := by
  rw [Tetrad.ricci,curvature θ ha hr ht ht.hu hA hB ht.hu,
    curvature θ ha hr ht ht.hv hA hB ht.hv,curvature θ ha hr ht ht.hl hA hB ht.hn,
    curvature θ ha hr ht ht.hn hA hB ht.hl]
  have h₁ := radial_trace θ ha hr ht
  have h₂ := angular_trace θ ha hr ht
  have h₃ := radial_pair θ ha hr ht A B
  have h₄ := angular_pair θ ha hr ht hA hB
  have h₅ := mixed_pair θ ha hr ht A hB
  have h₆ := mixed_pair θ ha hr ht B hA
  simp only [value,Tetrad.contract,radial_symm θ a y.2.1 T.u B,radial_symm θ a y.2.1 T.v B,
    radial_symm θ a y.2.1 T.l B,radial_symm θ a y.2.1 T.n B,
    angular_symm y.2.1 T.u B,angular_symm y.2.1 T.v B,angular_symm y.2.1 T.l B,
    angular_symm y.2.1 T.n B] at h₃ h₄ h₅ h₆ ⊢
  linear_combination
    (-acceleration θ a y.2.1 / 2) * (radial θ a y.2.1 A B * h₁ - h₃)
      - (speed θ a y.2.1 / (2*y.2.1)) *
        (angularPart y.2.1 A B * h₁ + radial θ a y.2.1 A B * h₂ - h₅ - h₆)
      + ((1 - f θ a y.2.1) / y.2.1^2) * (angularPart y.2.1 A B * h₂ - h₄)

lemma ricci {A B : Event} (hA : Tan y.2.2 A) (hB : Tan y.2.2 B) :
    T.ricci (M) y A B = q₀ θ a y.2.1 ^ 2 *
      (angularPart y.2.1 A B - radial θ a y.2.1 A B) := by
  have hp := (half_pos ha).trans hr
  rw [ricci_trace θ ha hr ht hA hB,f_expand]
  unfold acceleration speed k q₀
  field_simp
  ring

lemma scalar : T.scalar (M) y = 0 := by
  rw [Tetrad.scalar,ricci θ ha hr ht ht.hu ht.hu,ricci θ ha hr ht ht.hv ht.hv,
    ricci θ ha hr ht ht.hl ht.hn,ricci θ ha hr ht ht.hn ht.hl]
  linear_combination (q₀ θ a y.2.1 ^ 2) *
    (angular_trace θ ha hr ht - radial_trace θ ha hr ht)

lemma einstein :
    T.einstein (M) 0 y T.l T.n =
      q₀ θ a y.2.1 ^ 2 * (1 + 2 * angularPart y.2.1 T.l T.n) := by
  rw [Tetrad.einstein,scalar θ ha hr ht,ricci θ ha hr ht ht.hl ht.hn]
  have hl := ht.ln
  rw [split θ ha hr ht.hl] at hl
  linear_combination -(q₀ θ a y.2.1 ^ 2) * hl
end Ambient

end Exterior

end NullPenrose.ShearedFit.RN
