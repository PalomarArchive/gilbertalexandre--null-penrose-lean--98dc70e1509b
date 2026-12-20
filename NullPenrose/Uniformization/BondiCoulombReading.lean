module

public import NullPenrose.Uniformization.BondiObservation
public import NullPenrose.Uniformization.BondiRNObservation

/-!
# Reading the Coulomb data on boosted cuts

The fields in luminosity coordinates suffice. Pull back their traces
to the affine cut, and use the radial energy and one derivative of
the graph. The residual dominant condition supplies the mixed stress.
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

namespace Reading

open RN.Exterior

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x)) {θ : Voltage} (Z : Test θ) (ω : RN.Angle)
  (W U : EM.TwoForm)

def inverseAt (X : Luminosity.Fields) (r : ℝ) (x u : V3) :=
  let H i j := (X.g i j).val (r,x) - Ambient.sphere i j x
  let L (v : V3) : V3 := fun i => (fun k => H k i) ⬝ᵥ v
  u - (L u - (∑ i, L (Pi.single i 1) i) • u)

lemma reciprocal_eq (z : Base3) (v : V3) :
    reciprocal ((Y.expansion h).A z) v = inverseAt X z.1 z.2 v := by
  rw [reciprocal_apply,correction_apply,trace3_apply]
  rfl

def Tilt (C : Cut) (O : Observer) (X : Luminosity.Fields) (s : ℝ) (x : V3) :=
  levelR C O X s x / O.f x

def Factor (C : Cut) (O : Observer) (X : Luminosity.Fields) (s : ℝ) (x : V3) :=
  O.f x * lapse C O X x (levelR C O X s x)

def Star (C : Cut) (O : Observer) (X : Luminosity.Fields) (Z : Test θ) (ω : RN.Angle)
    (U : EM.TwoForm) (s : ℝ) : Plane :=
  let x := O.x (RN.sky ω)
  let r := Tilt C O X s x
  let v := (Factor C O X s x)⁻¹ • U.radiation (r,x)
  fun i => O.f x * (v ⬝ᵥ axesBack O Z ω i)

def Energy (C : Cut) (O : Observer) (X : Luminosity.Fields) (ω : RN.Angle) (s : ℝ) :=
  let x := O.x (RN.sky ω)
  let r := Tilt C O X s x
  let l := logSlope O (levelR C O X) s x
  let k := inverseAt X r x l
  X.e.val (r,x) + (k ⬝ᵥ (fun i => (X.J i).val (r,x))) / r + X.j.val (r,x) * (k ⬝ᵥ l)

def Focus (C : Cut) (O : Observer) (X : Luminosity.Fields) (ω : RN.Angle) (s : ℝ) :=
  let x := O.x (RN.sky ω)
  X.j.val (Tilt C O X s x,x) / Factor C O X s x ^ 2

lemma tilt_eq : (SkyFamily.affine C O Y h d).tilted O = Tilt C O X := by
  funext s x
  simp only [Gauge.tilted,level,radius_eq,Tilt]

lemma factor_eq : (SkyFamily.affine C O Y h d).scale O = Factor C O X := by
  funext s x
  have he : ((SkyFamily.affine C O Y h d).rays x).lapse = lapse C O X x := rfl
  simp only [Gauge.scale,radius_eq,he,Factor]

local notation "D" => SkyFamily.affine C O Y h d
local notation "S" => data C O Y h d ha
local notation "A" => Light.radiation O (D) W U

lemma energy_eq (s : ℝ) : (S).e (s,RN.sky ω) = Energy C O X ω s := by
  let x := O.x (RN.sky ω)
  let T := Radiation.fromFields X
  change (D).incoming O (Y.expansion h) T s x = _
  have hc : (D).cometric O (Y.expansion h) s x = reciprocal
      ((Y.expansion h).A ((D).tilted O s x,x)) := rfl
  simp only [Gauge.incoming,Matter.incoming,Matter.charge,hc,tilt_eq,radius_eq,reciprocal_eq]
  rfl

lemma focus_eq (s : ℝ) : ((S).X ω).j s = Focus C O X ω s := by
  let x := O.x (RN.sky ω)
  change X.j.val ((D).tilted O s x,x) / (D).scale O s x ^ 2 = _
  rw [tilt_eq,factor_eq]
  rfl

lemma star_eq {s : ℝ} (hs : 0 ≤ s) :
    Exterior.components Z ω ((A).star (s,RN.sky ω)) = Star C O X Z ω U s := by
  change Exterior.components Z ω (wave O (D) U.radiation (s,RN.sky ω)) = _
  rw [wave_eq O (D) _ _ hs,tilt_eq,factor_eq]
  ext i
  simp only [Exterior.components,Star,axesBack,smul_dotProduct,smul_eq_mul]
  rw [←dual_dot,dotProduct_comm,smul_dotProduct,smul_eq_mul]

def Signal (C : Cut) (O : Observer) (X : Luminosity.Fields) (Z : Test θ)
    (W U : EM.TwoForm) (ψ : V3 → ℝ) (ω : RN.Angle) (s : ℝ) :=
  let y := RN.sky ω
  let x := O.x y
  let G := lensMap θ Z.a Z.b ψ
  let T (i) := fderiv ℝ (G s) y (Z.basis ω i)
  let M := measured θ Z.a Z.b ψ ω (Z.basis ω) s
  let E (F : EM.TwoForm) := graphFlux F (Tilt C O X s) x
  CoulombTrace θ Z.a (Z.b y ⬝ᵥ Z.b y) (G s y).2.1 (deriv (fun u => G u y) s)
    T M.1 M.2 (Star C O X Z ω U s) (E U) (E W) (Focus C O X ω s) (Energy C O X ω s)

lemma signal_eq (ψ : V3 → ℝ) {s : ℝ} (hs : 0 < s) :
    Exterior.Trace (S).toComplete (A) Z ψ ω s ↔ Signal C O X Z W U ψ ω s := by
  rw [Exterior.Trace,star_eq C O Y h d Z ω W U hs.le,energy_eq C O Y h d ha ω,focus_eq C O Y h d ha ω]
  simp only [Signal,measured_eq,←lensMap_eq]
  have hF (F : EM.TwoForm) :
      flux O (D) F (s,RN.sky ω) = graphFlux F (Tilt C O X s) (O.x (RN.sky ω)) := by
    rw [flux,tilt_eq]
  simp only [Light.radiation,hF]
  rfl

variable (hs : Light.Source (Y.expansion h) (Radiation.fromFields X) W U a)

include hs in
lemma dominant (s : ℝ) (ht : 0 < s) : (A).Cone (S).toComplete ω s := by
  apply hs.cone ω (rays_of_fields C O Y h d ha) ht.le
  refine (ha (sourceAt O ω)).trans_le ?_
  apply (le_div_iff₀ (O.fpos _)).mpr
  rw [mul_comm]
  exact ((D).rays _).radius_ge ht.le

include hs in
theorem charged_iff (ψ : V3 → ℝ) :
    ReissnerNordstrom (S).toComplete (A) Z ψ ↔
      (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Matches C O X Z ψ ∧
        ∀ ω s, 0 < s → Signal C O X Z W U ψ ω s := by
  rw [rn_trace_iff (fun ω => dominant C O Y h d ha ω W U hs),
    agrees_iff C O Y h d ha Z ψ,and_assoc,matches_iff C O Y h d ha]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun ω => forall_congr' fun _ => forall_congr'
      fun ht => signal_eq C O Y h d ha Z ω W U ψ ht

end Reading

namespace Light

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x)) {W U : EM.TwoForm}

def Pullback (C : Cut) (X : Luminosity.Fields) (P : Four) (W U : EM.TwoForm) :=
  ∃ c k : ℝ, c^2+k^2=1 ∧
    charge C (combine c k U W) = total C W U ∧ charge C (combine c (-k) W U) = 0 ∧
    ∃ O : Observer, (action O P).2 = 0 ∧
      ∃ (θ : Voltage) (Z : Test θ) (ψ : V3 → ℝ),
        Z.a = C.areaRadius ∧ RN.charge θ Z.a = total C W U ∧
        (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Reading.Matches C O X Z ψ ∧
          ∀ ω s, 0 < s → Reading.Signal C O X Z (combine c (-k) W U) (combine c k U W) ψ ω s

variable (hs : Source (Y.expansion h) (Radiation.fromFields X) W U a)

include hs in
theorem recovered_iff :
    Recovered C Y h d ha W U ↔ Pullback C X (Rest.momentum Y.m) W U := by
  rw [Recovered,Pullback]
  refine exists_congr fun c => exists_congr fun k => and_congr_right fun hc => ?_
  simp only [Reading.charged_iff C _ Y h d ha _ _ _ (hs.rotate hc)]

include hs ha h d in
theorem charged_measurements (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x)) :
    let P := Rest.momentum Y.m
    let Q := total C W U
    let L := sqrt (‖P.2‖^2 + (mCharged 0 Q C.areaRadius)^2)
    L ≤ P.1 ∧ (P.1 = L ↔ Pullback C X P W U) ∧
      (C.areaRadius < Q → L < P.1) := by
  dsimp only
  rw [←recovered_iff C Y h d ha hs]
  exact (charged_bondi C Y h d ha hp hs).2

lemma flat_mass_formula {q : ℝ} (hq : 0 ≤ q) (r : ℝ) :
    mCharged 0 q r = (max r q + q^2 / max r q) / 2 := by
  have he : ChargedPenrose.ae 0 q = q := by
    obtain ⟨h₀,h₁⟩ := ae_spec (Q := q) le_rfl
    simp only [mul_zero,zero_mul,add_zero] at h₁
    exact (sq_eq_sq₀ h₀ hq).mp h₁
  simp only [mCharged,phiQ,bStar,he,zero_mul,add_zero]

include ha h d in
theorem charged_explicit (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))
    (hs : Source (Y.expansion h) (Radiation.fromFields X) W U a) :
    let P := Rest.momentum Y.m
    let Q := total C W U
    let R := max C.areaRadius Q
    let L := sqrt (‖P.2‖^2 + ((R + Q^2 / R)/2)^2)
    L ≤ P.1 ∧ (P.1 = L ↔ Pullback C X P W U) ∧
      (C.areaRadius < Q → L < P.1) := by
  simpa only [flat_mass_formula (show 0 ≤ total C W U from Real.sqrt_nonneg _)] using!
    charged_measurements C Y h d ha hs hp

end Light

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
