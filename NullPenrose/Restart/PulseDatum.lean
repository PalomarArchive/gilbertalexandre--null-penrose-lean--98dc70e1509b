module

public import NullPenrose.Restart.PulseBounds

/-!
# Smooth shear-free electrovacuum data on a finite characteristic cylinder
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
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

/-- A normalized single-field datum. The optical sources are required to
equal their Maxwell stresses. There is no independently specified matter
density or momentum. The affine time origin is a marginal cut. -/
structure Datum (a Q ν T : ℝ) where
  S : ScreenMetric
  W : Base → V3
  p : Base → ℝ
  D : Maxwell.Field
  A : Base → V3
  r : Base → ℝ
  smooth : ContDiff ℝ ∞ S.q
  shift : ContDiff ℝ ∞ W
  trace : ContDiff ℝ ∞ p
  electric : ContDiff ℝ ∞ D.p
  radiation : ContDiff ℝ ∞ D.t
  gauge : ContDiff ℝ ∞ A
  radius : ContDiff ℝ ∞ r
  positive : ∀ z, 0 < r z
  metric : ∀ z, S.q z = (r z)^2 • ContinuousLinearMap.id ℝ V3
  time : S.T = fun _ => T
  size : ∃ b > 0, S.R = (fun _ => b + T) ∧ ∀ s ≥ T, ∀ x, r (s,x) = b+s
  increasing : ∀ s ≥ 0, ∀ x ∈ S2, 1 ≤ deriv (fun t => r (t,x)) s
  exact_shift : ∀ s, ∃ f : V3 → ℝ, ContDiff ℝ ∞ f ∧ tgrad f = fun x => W (s,x)
  marginal : ∀ x, p (0,x) = 0
  horizontal : ∀ s ≥ T, ∀ x, W (s,x) = 0
  magnetic : ∀ z, D.b z = 0
  tangential : ∀ s x, HasDerivAt (fun t => A (t,x)) (D.t (s,x)) s
  endpoints : ∀ s, s ≤ 0 ∨ T ≤ s → ∀ x, A (s,x) = 0 ∧ D.t (s,x) = 0
  area : S.aC = a
  density : ∀ s, s ≤ 0 ∨ T ≤ s → ∀ η : Angle, S.rawVolume (s,sky η)*D.p (s,sky η) = Q
  closed : S.ClosedFields D
  focusing : ∀ η : Angle, ∀ s ∈ Icc 0 T,
    let v := project (axes η) (D.t (s,sky η))
    let H := inverse (skyBlock S.q η s)
    (H *ᵥ v) ⬝ᵥ v = S.j η s
  momentum : ∀ η : Angle, ∀ s ∈ Icc 0 T,
    S.Jm W η s = (2:ℝ) • (D.p (s,sky η) • project (axes η) (D.t (s,sky η)))
  cross : S.Cross S.intrinsicGauss W (fun z => (D.p z)^2) p ν

namespace Datum

variable {a Q ν T : ℝ} (E : Datum a Q ν T)

def aspect := E.S.chargedAspect E.W E.p E.D ν

def mass := Layer.invariantMass E.aspect

theorem charge (hQ : 0 ≤ Q) : E.S.charge E.D = Q := by
  have he : E.S.fluxMean E.D.p = Q := by
    rw [ScreenMetric.fluxMean]
    simp_rw [E.density 0 (.inl le_rfl)]
    simp
  have hm : E.S.fluxMean E.D.b = 0 := by
    simp [ScreenMetric.fluxMean,E.magnetic]
  rw [ScreenMetric.charge,he,hm,zero_pow (by norm_num),add_zero,Real.sqrt_sq hQ]

theorem remaining (η : Angle) (s : ℝ) (hs : s ∈ Icc 0 T) :
    E.S.remaining E.W (fun z => (E.D.p z)^2) E.D η s := by
  simp only [ScreenMetric.remaining,E.momentum η s hs,E.magnetic,E.focusing η s hs]
  simp

theorem member (hQ : 0 ≤ Q) :
    E.mass ∈ Layer.screenMasses ν Q a {fun _ => T} := by
  refine ⟨E.S,E.W,_,E.p,E.D,E.time,E.area,E.charge hQ,E.shift.of_le (by norm_num),
    (E.electric.pow 2).continuous,E.trace.continuous,fun x _ => (E.marginal x).ge,
    E.cross,E.closed,?_,rfl⟩
  intro η s hs
  rw [E.time] at hs
  exact E.remaining η s hs

theorem lower (hQ : 0 ≤ Q) (hν : 0 ≤ ν) :
    mCharged ν Q a ≤ E.mass ∧ (E.mass = mCharged ν Q a → ChargedPenrose.ae ν Q ≤ a) :=
  Layer.mass_bound hν (E.member hQ)

end Datum


namespace Amplitude

variable (C : Amplitude) (Q ν : ℝ) {δ T : ℝ} (hδ : 0 < δ) (hT : 2*δ ≤ T)

include hδ hT in
lemma support_test {s : ℝ} (hs : s ≤ 0 ∨ T ≤ s) : s/δ ∉ Ioo (4/3:ℝ) (5/3) := by
  intro h
  rcases hs with h₁|h₁
  · linarith [h.1,div_nonpos_of_nonpos_of_nonneg h₁ hδ.le]
  · linarith [h.2,(le_div_iff₀ hδ).mpr (hT.trans h₁)]

include hδ hT in
lemma terminal_flux {s : ℝ} (hs : s ≤ 0 ∨ T ≤ s) (x : ℝ) :
    C.flux Q (δ,x) (s/δ) = Q := by
  rcases hs with h|h
  · have hl := div_nonpos_of_nonpos_of_nonneg h hδ.le
    have he (x : ℝ) : C.vectorPotential (δ,x) (s/δ) = 0 := by
      rw [vectorPotential,C.potential_zero _ (by linarith),mul_zero]
    rw [flux,divergence_zero C.vectorPotential_smooth δ _ he,add_zero]
  · exact C.flux_tail Q _ ((le_div_iff₀ hδ).mpr (hT.trans h))

include hδ in
theorem increasing (s : ℝ) (hs : 0 ≤ s) (x : V3) (hx : x ∈ S2) :
    1 ≤ deriv (fun t => atSheet C.r δ (t,x)) s := by
  have h := (C.r_derivative (p := (δ,x 2)) hδ.le (div_nonneg hs hδ.le)).comp s
    ((hasDerivAt_id' s).div_const δ)
  rw [mul_one_div] at h
  exact (one_le_div hδ).mpr (C.speed_lower hx hδ.le (s/δ)) |>.trans h.deriv.ge

def datum : Datum C.a Q ν T where
  S := C.screen hδ hT
  W := C.W δ Q
  p := C.pressure δ Q ν
  D := C.maxwell δ Q
  A := C.gauge δ
  r := atSheet C.r δ
  smooth := tensor_smooth C.area_smooth δ 1
  shift := C.W_smooth δ Q
  trace := C.pressure_smooth δ Q ν
  electric := sheet_smooth (C.field_smooth Q) δ
  radiation := Pulse.meridian_smooth (C.scaled_smooth δ) δ
  gauge := C.gauge_smooth δ
  radius := sheet_smooth C.r_smooth δ
  positive _ := C.r_pos _ _
  metric z := by simp [screen,conformalTensor,atSheet,area]
  time := rfl
  size := by
    refine ⟨C.b,C.b_pos,rfl,fun s hs x => ?_⟩
    rw [atSheet,(C.r_tail hδ.le ((le_div_iff₀ hδ).mpr (hT.trans hs))).1]
    simp [mul_div_cancel₀ _ hδ.ne']
  increasing := C.increasing hδ
  exact_shift s := by
    refine ⟨_,?_,C.W_exact δ Q s⟩
    exact (sheet_smooth (primitiveX_smooth (C.connection_smooth Q)) δ).comp
      (contDiff_const.prodMk contDiff_id)
  marginal := C.pressure_initial δ Q ν
  horizontal s hs := C.W_zero Q hδ (hT.trans hs)
  magnetic _ := rfl
  tangential := C.gauge_diff δ Q
  endpoints s hs x := C.gauge_support Q s x (support_test hδ hT hs)
  area := C.screen_area hδ hT
  density s hs η := (C.electric_density Q hδ hT s η).trans (C.terminal_flux Q hδ hT hs _)
  closed := C.closed_fields Q hδ hT
  focusing η _ hs := C.focusing Q hδ hT η hs.1
  momentum η _ hs := C.screen_current Q hδ hT η hs.1
  cross := C.cross Q ν hδ hT

theorem datum_aspect : (C.datum Q ν hδ hT).aspect = C.aspect Q ν δ :=
  funext fun θ => funext fun φ => C.observed_e7 Q ν hδ hT θ φ

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
