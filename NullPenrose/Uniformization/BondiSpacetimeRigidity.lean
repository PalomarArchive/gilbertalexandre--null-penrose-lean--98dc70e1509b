module

public import NullPenrose.Uniformization.BondiObservation
public import NullPenrose.Uniformization.BondiFalloffEnd
public import NullPenrose.Characteristic.SachsTotal

/-!
# Spacetime Bondi rigidity for differentiated luminosity falloff

Work directly with a Bondi–Sachs metric. Use the measured Einstein
current, or the residual current of a Hodge pair of spacetime forms.
The limiting momentum is common to the luminosity charges, the mass
aspect, and all aligned conformal skies. No terminal fitting input is
needed for either equality statement.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open NullPenrose.ChargedPenrose
open Luminosity NullPenrose.Potential.Schauder

namespace Strong

variable {X : Luminosity.Fields} {a : ℝ} {M : Sachs.Metric}
  (P : Falloff X) (C : Cut) (H : M.Restriction X a)
  (ha : ∀ x : Sph, a < C.radius (pt x)) (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))

def VacuumCurrent (M : Sachs.Metric) (C : Cut) :=
  ∀ x : Sph, ∀ r ≥ C.radius (pt x),
    M.ricciLL r x = 0 ∧ M.einsteinLN r x = 0 ∧ ∀ i, M.ricciLA r x i = 0

include ha H in
theorem vacuum_current :
    Reading.Vacuum X C ↔ VacuumCurrent M C := by
  constructor
  · intro hv x r hr
    obtain ⟨hj,he,hJ⟩ := hv x r hr
    have ht := (ha x).trans_le hr
    rw [←H.outgoing r ht x,←H.incoming r ht x,hj,he,mul_zero]
    exact ⟨rfl,rfl,fun i => (H.mixed r ht x i).symm.trans (hJ i)⟩
  intro hv x r hr
  obtain ⟨hj,he,hJ⟩ := hv x r hr
  have ht := (ha x).trans_le hr
  rw [←H.outgoing r ht x] at hj
  rw [←H.incoming r ht x] at he
  exact ⟨(mul_eq_zero.mp hj).resolve_left (by norm_num),he,fun i => (H.mixed r ht x i).trans (hJ i)⟩

def Measurements (M : Sachs.Metric) (X : Luminosity.Fields) (p : Ex) (B : Four) :=
  Tendsto X.normalized atTop (𝓝 B) ∧ Tendsto M.profiles.moments atTop (𝓝 B) ∧
    (∃ e, X.AlignedFamily p e) ∧
    (∀ e, X.AlignedFamily p e → ∀ τ,
      Tendsto (X.physical (fun t => radiusAt (e t)) (fun t => skyAt (e t)) τ)
        atTop (𝓝 B)) ∧
    (∀ m : Sph → ℝ, Integrable m skyMeasure →
      Tendsto (fun r => ∫ x, ‖M.profiles.mass r x - m x‖ ∂skyMeasure) atTop (𝓝 0) →
      Avg m B.1 ∧ Avg (fun x => m x • (x:Fit.E3)) B.2)

variable (p : Ex) (hn : M.profiles.Normalized)

include H hn in
theorem measurements (s : X.Solves p a) :
    Measurements M X p (Rest.momentum (P.mass s)) := by
  have ht := P.normalized s
  exact ⟨ht,H.induces.identification hn s ht,s.choose_aligned,P.physical s,
    fun _ => H.induces.mass_aspect hn s ht⟩

include P H hn ha hp

/-- Uncharged invariant inequality and geometric equality in one rest sky.
The connection is computed by the radial first variation of the actual
Schwarzschild metric paired against the normal. -/
theorem schwarzschild (hd : M.Dominant a) :
    ∃ B, Measurements M X p B ∧ ‖B.2‖ < B.1 ∧ sqrt (‖B.2‖^2 + (C.areaRadius/2)^2) ≤ B.1 ∧
      (B.1 = sqrt (‖B.2‖^2 + (C.areaRadius/2)^2) ↔
        (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ VacuumCurrent M C ∧
          ∃ O : Observer, (action O B).2 = 0 ∧
            ∃ (Z : Test uncharged) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧ Reading.Matches C O X Z ψ) := by
  let s := P.solves p H hd
  let Y := P.orders s
  obtain ⟨ht,hb⟩ := Compact.End.bound C Y s P.differentiated ha hp
  refine ⟨_,measurements P H p hn s,ht,hb,?_⟩
  rw [← vacuum_current C H ha]
  exact Reading.schwarzschild_explicit C Y s P.differentiated ha hp

/-- Charged inequality with equality for the actual duality-rotated RN
trace, and strict inequality if the charge exceeds the graph radius. -/
theorem reissner_nordstrom {W U : EM.TwoForm} (hF : Light.Physical H W U) :
    let s := P.solves p H hF.dominant
    let Q := Light.total C W U
    let B := Rest.momentum (P.mass s)
    let L := sqrt (‖B.2‖^2 + (mCharged 0 Q C.areaRadius)^2)
    Measurements M X p B ∧ ‖B.2‖ < B.1 ∧ L ≤ B.1 ∧
      (B.1 = L ↔ Light.Recovered C (P.orders s) s P.differentiated ha W U) ∧
      (C.areaRadius < Q → L < B.1) := by
  let s := P.solves p H hF.dominant
  exact ⟨measurements P H p hn s,
    Light.charged_bondi C (P.orders s) s P.differentiated ha hp (hF.source (P.orders s) s)⟩

end Strong

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
