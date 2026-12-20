module

public import NullPenrose.Uniformization.BondiReadings

/-!
# Direct metric and connection measurements

The consistency test uses only the exterior metric evaluated on the
cut tangents, its tangential duals and one radial derivative. It does
not differentiate a chosen continuation of the transverse vector.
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

open Luminosity NullPenrose.Potential.Schauder

namespace Reading

open RN.Exterior
variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x)) {θ : Voltage} (Z : Test θ) (ω : RN.Angle)
  {ψ : V3 → ℝ}

/-- Pairing at fixed contravariant angular shift. -/
def Dual (P : ℝ → Plane) (Q : ℝ → M2) (w : Plane) (s : ℝ) :=
  ∃ V : Plane, (Q s) *ᵥ V = P s ∧ ∀ i,
    HasDerivAt (fun t => -P t i + (Q t *ᵥ V) i) (-2 * w i) s

lemma koszul_dual {S : Complete} (hg : Generates Z ψ) (hr : Realized S Z)
    {s : ℝ} (hs : 0 < s) (w : Plane) :
    Koszul Z ψ ω s w ↔ Dual (Exterior.projection Z ψ ω) (screenMetric Z ψ ω) w s := by
  have he (i) : paired Z ψ ω s i =ᶠ[𝓝 s] (fun t =>
      -Exterior.projection Z ψ ω t i + (screenMetric Z ψ ω t *ᵥ Exterior.shift Z ψ ω s) i) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact paired_eq hg ω s i ht.le
  constructor
  · intro hw
    exact ⟨_,shift_dual hg hr ω hs.le,fun i => (hw i).congr_of_eventuallyEq (he i).symm⟩
  rintro ⟨V,hv,hw⟩ i
  have hinj : Function.Injective (screenMetric Z ψ ω s).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,screen_eq hg ω hs.le,
      det_mul,det_transpose,isUnit_iff_ne_zero]
    exact mul_ne_zero (hr.positive ω ((Z.domain ω).ge hs.le)).ne'
      (hr.positive ω ((Z.domain ω).ge hs.le)).ne'
  rw [hinj (hv.trans (shift_dual hg hr ω hs.le).symm)] at hw
  exact (hw i).congr_of_eventuallyEq (he i)

lemma sine_sinc (t : ℝ) : sine (t^2) = sinc t := by
  by_cases ht : t = 0
  · simp [ht,sine_zero]
  rw [sinc_of_ne_zero ht,eq_div_iff ht,mul_comm,sine_sq]

def lensMap (θ a : ℝ) (b : V3 → V3) (ψ : V3 → ℝ) (s : ℝ) (x : V3) : Coordinates :=
  let f (z : ℝ) := (1-z)*(1-θ^2*z)
  let y := b x ⬝ᵥ b x
  let r := Function.invFun (fun R => ∫ t in a..max (20*a/21) R, 1 / √(1-y*f (a/t)/t^2)) s
  let σ (z : ℝ) := √(1 - (y/a^2)*(z^2*f z))
  let J := (∫ z in (0:ℝ)..a/r, 1/σ z)/a
  let I := √y * J
  (ψ x - y*((∫ z in (0:ℝ)..a/r, 1/(σ z*(1+σ z)))/a),r,
    cos I • x - (J*sinc I) • b x)

lemma lensMap_eq (ψ : V3 → ℝ) : sheet Z ψ = lensMap θ Z.a Z.b ψ := by
  funext s x
  dsimp only [sheet,Exterior.graph,Exterior.direction,Cangle,Sangle]
  let J := arc θ Z.a (Z.y x) (Z.radius s x)
  have he : Z.y x * J^2 = (√(Z.y x)*J)^2 := by
    rw [mul_pow,Real.sq_sqrt (show 0 ≤ Z.y x from dot_self_nonneg' _)]
  rw [he,cosine_sq,sine_sinc]
  rfl

def projected (θ a r : ℝ) (u v : Coordinates) :=
  let f := (1-a/r)*(1-θ^2*(a/r))
  (-f)*u.1*v.1-u.1*v.2.1-u.2.1*v.1+r^2*(u.2.2 ⬝ᵥ v.2.2)

def measured (θ a : ℝ) (b : V3 → V3) (ψ : V3 → ℝ) (ω : RN.Angle)
    (E : Fin 2 → V3) (s : ℝ) :=
  let x := RN.sky ω
  let A := lensMap θ a b ψ s
  let J (i) := fderiv ℝ A x (E i)
  let g := projected θ a (A x).2.1
  (Matrix.of fun i j => g (J i) (J j), fun i => -g (1,0,0) (J i))

lemma measured_eq (ψ : V3 → ℝ) (s : ℝ) :
    measured θ Z.a Z.b ψ ω (Z.basis ω) s = (screenMetric Z ψ ω s, Exterior.projection Z ψ ω s) := by
  rw [measured,← lensMap_eq]
  rfl

def Direct (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a)
    (d : SkyFamily.Differentiated X) (Z : Test θ) (ψ : V3 → ℝ) :=
  Generates Z ψ ∧ ∀ ω,
    let V := measured θ Z.a Z.b ψ ω (Z.basis ω)
    ∀ s ≥ 0, (V s).1 = q C O Y h d Z ω s ∧
      (0 < s → Dual (fun t => (V t).2) (fun t => (V t).1) (ζ C O Y h d Z ω s) s)

include ha in
theorem direct_iff (ψ : V3 → ℝ) :
    Direct C O Y h d Z ψ ↔ Agrees C O Y h d Z ψ := by
  simp only [Direct,measured_eq,Agrees]
  apply and_congr_right
  intro hg
  have rel (hs : ∀ ω s, 0 ≤ s → screenMetric Z ψ ω s = q C O Y h d Z ω s) :
      Realized (data C O Y h d ha).toComplete Z := by
    refine Isometric.realized (p := ψ) ?_ hg
    intro ω s ht
    exact (hs ω s ht).trans (q_eq C O Y h d ha Z ω ht).symm
  constructor
  · intro hw ω s hs
    exact ⟨(hw ω s hs).1,fun ht =>
      (koszul_dual Z ω hg (rel fun ω s h => (hw ω s h).1) ht _).mpr ((hw ω s hs).2 ht)⟩
  intro hw ω s hs
  exact ⟨(hw ω s hs).1,fun ht =>
    (koszul_dual Z ω hg (rel fun ω s h => (hw ω s h).1) ht _).mp ((hw ω s hs).2 ht)⟩

def cutMetric (C : Cut) (O : Observer) (X : Luminosity.Fields) (Z : Test θ)
    (ω : RN.Angle) (s : ℝ) : M2 :=
  let x := O.x (RN.sky ω)
  let R := levelR C O X s x
  let U := axesBack O Z ω
  Matrix.of fun i j => R^2 * (angularMetric X x (R/O.f x) (U j) ⬝ᵥ U i)

lemma cutMetric_eq : q C O Y h d Z = cutMetric C O X Z := by
  funext ω s
  simp only [q,cutMetric,radius_eq C O Y h d]

def cutConnection (C : Cut) (O : Observer) (X : Luminosity.Fields) (Z : Test θ)
    (ω : RN.Angle) (s : ℝ) : Plane :=
  let x := O.x (RN.sky ω)
  let R := levelR C O X
  let r := R s x / O.f x
  let g := r • logSlope O R s x
  fun i =>
    let u := axesBack O Z ω i
    O.f x * (Smooth.connection X (r,x) ⬝ᵥ u +
      X.kappa r x * (g ⬝ᵥ u) - (g ⬝ᵥ shape X r x u) - (O.b x ⬝ᵥ u) -
        fderiv ℝ (fun y => log (lapse C O X y (R s y))) x u)

lemma cutConnection_eq : ζ C O Y h d Z = cutConnection C O X Z := by
  funext ω s
  have hL (x : V3) : ((SkyFamily.affine C O Y h d).rays x).lapse = lapse C O X x := rfl
  have he : (SkyFamily.affine C O Y h d).logLapse s =
      fun y => log (lapse C O X y (levelR C O X s y)) := by
    funext y
    simp only [Gauge.logLapse,radius_eq C O Y h d,hL]
  simp only [ζ,cutConnection,he,Gauge.tilted,level,radius_eq C O Y h d]

/-- Match two-metric and paired normal first derivatives on the family of
normalized affine cuts constructed from the original luminosity coefficients. -/
def Matches (C : Cut) (O : Observer) (X : Luminosity.Fields) (Z : Test θ) (ψ : V3 → ℝ) :=
  Generates Z ψ ∧ ∀ ω,
    let V := measured θ Z.a Z.b ψ ω (Z.basis ω)
    ∀ s ≥ 0, (V s).1 = cutMetric C O X Z ω s ∧
      (0 < s → Dual (fun t => (V t).2) (fun t => (V t).1) (cutConnection C O X Z ω s) s)

include ha in
lemma matches_iff (ψ : V3 → ℝ) :
    Matches C O X Z ψ ↔ Agrees C O Y h d Z ψ := by
  rw [← direct_iff C O Y h d ha Z ψ,Direct,cutMetric_eq,cutConnection_eq]
  rfl

include ha d h in
theorem schwarzschild_explicit (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x)) :
    (momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2) ↔
      (∀ x : Sph, Compact.graphPressure X C (pt x) = 0) ∧ Vacuum X C ∧
        ∃ O : Observer, (action O (momentum Y.m)).2 = 0 ∧
          ∃ (Z : Test uncharged) (ψ : V3 → ℝ), Z.a = C.areaRadius ∧ Matches C O X Z ψ := by
  rw [schwarzschild C Y h d ha hp]
  simp only [matches_iff C _ Y h d ha]

end Reading

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
