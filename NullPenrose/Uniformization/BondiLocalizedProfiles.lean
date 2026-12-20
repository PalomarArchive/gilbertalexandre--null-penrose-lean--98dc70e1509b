module

public import NullPenrose.Uniformization.BondiPhysicalSheet

/-!
# Localization of the smooth luminosity equations and electromagnetic traces

A common exterior is used only in the limit argument. Below any particular
luminosity radius the equations and inequalities involve the portion of the
sheet on or above its prescribed initial graph.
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

open Reading Luminosity NullPenrose.Potential.Schauder Ambient
open scoped ContDiff

namespace Intrinsic

variable {X Y : Luminosity.Fields} {C : Cut} {W U : EM.TwoForm} {p : Ex} {a : ℝ}

def profiles (P : Compact.Profiles X)
    (h : ∃ b : ℝ, ∀ z : Base3, b ≤ z.1 → X.Same Y z) : Compact.Profiles Y where
  H := P.H
  W := P.W
  M := P.M
  j := P.j
  e := P.e
  metric := by
    intro i j
    have hd : ContDiff ℝ ∞ (SkyFamily.perturb Y i j) := by
      refine (Y.g i j).smooth.sub ?_
      unfold Ambient.sphere
      fun_prop
    refine ⟨hd,(P.metric i j).regular,?_⟩
    obtain ⟨b,hb⟩ := h
    filter_upwards [(P.metric i j).tail,eventually_ge_atTop b] with r hr ht
    exact fun x => (congrArg (· - sphere i j x) ((hb (r,x) ht).metric i j).symm).trans (hr x)
  connection := by
    intro i
    refine ⟨(Y.w i).smooth,(P.connection i).regular,?_⟩
    obtain ⟨b,hb⟩ := h
    filter_upwards [(P.connection i).tail,eventually_ge_atTop b] with r hr ht
    exact fun x => ((hb (r,x) ht).connection i).symm.trans (hr x)
  pressure := by
    refine ⟨Y.z.smooth,P.pressure.regular,?_⟩
    obtain ⟨b,hb⟩ := h
    filter_upwards [P.pressure.tail,eventually_ge_atTop b] with r hr ht
    exact fun x => (congrArg (fun t => r^2*t+r) (hb (r,x) ht).pressure.symm).trans (hr x)
  outgoing := by
    refine ⟨Y.j.smooth,P.outgoing.regular,?_⟩
    obtain ⟨b,hb⟩ := h
    filter_upwards [P.outgoing.tail,eventually_ge_atTop b] with r hr ht
    exact fun x => (hb (r,x) ht).outgoing.symm.trans (hr x)
  incoming := by
    refine ⟨Y.e.smooth,P.incoming.regular,?_⟩
    obtain ⟨b,hb⟩ := h
    filter_upwards [P.incoming.tail,eventually_ge_atTop b] with r hr ht
    exact fun x => (hb (r,x) ht).incoming.symm.trans (hr x)

structure Equations (X : Luminosity.Fields) (C : Cut) : Prop where
  gauge : X.LuminosityAbove C
  outgoing : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → 0 ≤ X.j.atPoint r x
  incoming : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → 0 ≤ X.e.atPoint r x
  cone : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.square X.J r x ≤ 4 * r ^ 2 * (X.j.atPoint r x * X.e.atPoint r x)
  connection : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → ∀ i,
    2 * r * (X.w i).atPoint r x + r ^ 2 * (X.w.dot i).atPoint r x =
      r ^ 2 * (-X.divShear r i (pt x) + Sobolev.tangentD i (X.kappa r) (pt x) +
        (X.J i).atPoint r x)
  luminosity : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r →
    X.z.dot.atPoint r x + X.kappa r (pt x) * X.z.atPoint r x =
      1 - X.curvature r x + X.div r x + X.square X.w r x + r * X.kappa r (pt x) +
        r ^ 2 * X.e.atPoint r x

variable (P : Compact.Profiles X) (h : Equations X C)

include P in
lemma conormal : Conormal X := ⟨fun i j => (P.metric i j).scaled,P.outgoing.scaled⟩

include P h

theorem Equations.tail (k : Ex) :
    ∃ b, (∀ x : Sph, C.radius (pt x) ≤ b) ∧ X.Solves k b := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (C.smooth.continuous.comp continuous_pt).continuousOn
  let b := max 1 M
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have far (x : Sph) : C.radius (pt x) ≤ b :=
    (le_abs_self _).trans ((hM x (mem_univ x)).trans (le_max_right _ _))
  refine ⟨b,far,P.solves k hb ?_ ?_ ?_⟩
  · intro r hr x
    have ht := (far x).trans hr.le
    obtain ⟨ha,hb,hc,hd,he⟩ := h.gauge r x ht
    exact ⟨ha,hb,hc,hd,he,h.outgoing r x ht,h.incoming r x ht,h.cone r x ht⟩
  · exact fun r hr x => h.connection r x ((far x).trans hr.le)
  exact fun r hr x => h.luminosity r x ((far x).trans hr.le)

theorem Equations.on_collar (k : Ex) (ha : 0 < a)
    (hl : ∀ x : Sph, a < C.radius (pt x)) (hg : ∀ r > a, ∀ x : Sph, X.InGauge r x) :
    X.SolvesAbove k C a := by
  obtain ⟨b,_,s⟩ := h.tail P k
  exact ⟨⟨ha,fun r t x => (hg r t x).1,fun r t x => (hg r t x).2.1,
      fun r t x => (hg r t x).2.2.1,fun r t x => (hg r t x).2.2.2.1,
      fun r t x => (hg r t x).2.2.2.2,b,s⟩,hl,h.outgoing,h.incoming,h.cone,
    h.connection,h.luminosity⟩

omit P h

def source (X : Luminosity.Fields) (C : Cut) (W U : EM.TwoForm) :=
  (∀ r (x : Sph), C.radius (pt x) ≤ r → W.ClosedAt (Collar.atH (r,pt x))) ∧
  (∀ r (x : Sph), C.radius (pt x) ≤ r → U.ClosedAt (Collar.atH (r,pt x))) ∧
  (∀ r (x : Sph), C.radius (pt x) ≤ r →
    let z := (r,pt x)
    Light.Dual (reciprocal (Smooth.deviation X z)) (pt x) (U.radiation z) (W.radiation z)) ∧
  (∀ r (x : Sph), C.radius (pt x) ≤ r →
    let z := (r,pt x)
    let B := reciprocal (Smooth.deviation X z)
    let p := Light.density U z
    let b := Light.density W z
    Matter.Cone B r (X.j.val z - Light.focus B r (U.radiation z))
      (X.e.val z - (p^2 + b^2)) ((fun i => (X.J i).val z) -
        Light.momentum p b (U.radiation z) (W.radiation z)))

lemma source.transport (f : X.IdenticalAbove Y C) (hs : source X C W U)
    (Z : Smooth.Orders Y) (s : Y.Solves p a) :
    Light.SourceAbove C (Z.expansion s) (Radiation.fromFields Y) W U := by
  refine ⟨hs.1,hs.2.1,?_,?_⟩
  · intro r x hr
    have hh := hs.2.2.1 r x hr
    dsimp only at hh
    rw [f.screen r x hr] at hh
    exact hh
  intro r x hr
  have hh := hs.2.2.2 r x hr
  have he := f r x hr
  simp only [f.screen r x hr,he.outgoing,he.incoming,he.mixed] at hh
  exact hh

open OnGraph

/-- The comparison uses only the original fields evaluated on the sheet.
All admissible Maxwell pairs use the same uncharged Bondi four-vector. -/
def Comparison (X : Luminosity.Fields) (C : Cut) (B : Four) :=
  let L := sqrt (‖B.2‖^2 + (C.areaRadius/2)^2)
  ‖B.2‖ < B.1 ∧ L ≤ B.1 ∧ (B.1 = L ↔ Locality.Schwarzschild C X B) ∧
  ∀ W U, source X C W U →
    let Q := Light.total C W U
    let r := max C.areaRadius Q
    let L' := sqrt (‖B.2‖^2 + ((r + Q^2/r)/2)^2)
    L' ≤ B.1 ∧ (B.1 = L' ↔ SmoothPullback C X B W U) ∧ (C.areaRadius < Q → L' < B.1)

include P in
lemma localized (hC : ContDiff ℝ ∞ C.radius)
    (hp : ∀ x : Sph, 0 ≤ Compact.graphPressure X C (pt x))
    (hf : ∃ b : ℝ, ∀ z : Base3, b ≤ z.1 → X.Same Y z)
    (f : X.IdenticalAbove Y C) (s : Y.SolvesAbove p C a)
    (hg : ∀ x : Sph, Compact.graphPressure X C (pt x) = Compact.graphPressure Y C (pt x)) :
    Comparison X C (Rest.momentum P.mass) := by
  let Q := profiles P hf
  let Z := Q.orders s.solves
  have hp' (x : Sph) : 0 ≤ Compact.graphPressure Y C (pt x) :=
    (hp x).trans_eq (hg x)
  obtain ⟨ht,hb,he⟩ := smooth_explicit C Z s Q.differentiated hp' hC
    Q.deviation.leading_smooth (conormal Q)
  refine ⟨ht,hb,he.trans (Locality.schwarzschild P.differentiated Q.differentiated
    f hg).symm,?_⟩
  intro W U hw
  obtain ⟨hi,hm,ho⟩ := charged_explicit C Z s Q.differentiated (hw.transport f Z s.solves)
    hp' hC Q.deviation.leading_smooth (conormal Q) (Q.incoming.scaled 0).value
  exact ⟨hi,hm.trans (Locality.charged P.differentiated Q.differentiated f
    (Rest.momentum P.mass) W U hg).symm,ho⟩

end Intrinsic

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
