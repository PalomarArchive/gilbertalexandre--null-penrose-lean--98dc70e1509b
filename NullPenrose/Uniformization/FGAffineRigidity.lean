module

public import NullPenrose.Uniformization.FGInitialNormalization

/-!
# AdS equality in an arbitrary affine gauge

Apply the angular identification, finite boost and initial normalization
to the physical restrictions of the same sheet. In equality the optical
comparison gives saturation before the stress contraction is used. The
resulting two-way rigidity criterion describes the original metric,
normal data and flux in the given affine parameter.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


open AngularFlow

namespace Sheet

/-- In an arbitrary common affine parameter the lapse at the initial
cut is the outgoing area speed. Thus the torsion condition is expressed
by the angular differential of its logarithm. -/
structure Schwarzschild (P : Sheet) (a : ℝ) : Prop where
  expanding : ∀ x, 0 < P.speed x
  metric : ∀ x t, 0 ≤ t → ∀ u v : V3, u ⬝ᵥ pt x = 0 → v ⬝ᵥ pt x = 0 →
    P.q x t u ⬝ᵥ v = (a + P.speed x*t)^2 * (u ⬝ᵥ v)
  pressure : ∀ x, P.p x = 0
  torsion : ∀ x, P.w x = (P.speed x)⁻¹ • tgrad (P.speed ∘ pole) (pt x)
  energy : ∀ x t, 0 ≤ t → P.e x t = 0

namespace InitialGauge
variable {P : Sheet} (I : P.InitialGauge)

lemma weight_eq (x : Sph) :
    I.weight x = -((P.speed x)⁻¹ • tgrad (P.speed ∘ pole) (pt x)) := by
  have he : P.speed ∘ pole = I.d ∘ radial := funext fun p => (I.speed_eq (pole p)).symm
  have hd : DifferentiableAt ℝ (P.speed ∘ pole) (pt x) := by
    rw [he]
    exact (I.smooth.differentiable one_ne_zero _).comp _
      ((radial_smooth (v := pt x) (Schauder.sph_ne_zero x)).differentiableAt one_ne_zero)
  have ht : tgrad (P.speed ∘ pole) (pt x) = tgrad I.d (pt x) := by
    ext i
    rw [tgrad_component,tgrad_component]
    apply derivative_on_sphere hd (I.smooth.differentiable one_ne_zero _) _
      (project_tan x (basis i))
    intro y
    rw [he,Function.comp_apply,radial_pt]
  rw [ht,weight,backShift,I.speed_eq,neg_smul]

include I in
lemma speed_pos (x : Sph) : 0 < P.speed x := (I.speed_eq _).symm ▸ I.positive x

lemma at_time (x : Sph) (s : ℝ) : I.normalized x (I.d (pt x)*s) = s := by
  rw [normalized,mul_div_cancel_left₀ _ (I.positive _).ne']

end InitialGauge

end Sheet

namespace Exhaustion
namespace OnSheet
variable {A : Data} {B : A.Atlas} {a : ℝ} {D : Exhaustion B a} {O : Observer}
  {G : A.GeneratorFlow 1} {P : Sheet} (H : D.OnSheet O G P) (h : B.AlignedJets)

/-- The clock is obtained from the original angular metric. Its definition
precedes any equality assumption. -/
def clock : Clock (D.boosted O) where
  v := H.initialGauge.rescale.radius
  continuous := H.initialGauge.radius_cont
  normalized := H.initialGauge.initial
  label n := (D.labels O G n).φ
  aligned x := (D.label_convergence O G h).point (n := id) tendsto_id
    (tendsto_const_nhds (x := x))
  jac n x := (D.labels_oriented O G n).measure (pt x)
  positive n := (D.labels_oriented O G n).measure_pos
  measure_limit x := ((D.label_convergence O G h).measure (D.labels_oriented O G)).value
    (n := id) tendsto_id (tendsto_const_nhds (x := x))
  scale n x := (H.boosted n).rescaled H.initialGauge (pt x)
  expanding n := (H.boosted n).rescaled_pos H.initialGauge
  area n x _ hs := (H.boosted n).change_area H.initialGauge (D.labels_oriented O G n) x hs

/-- After optical saturation the rescaled fields obey the common
comparison laws, including the matter law without extra components. -/
def common (hr : (H.clock h).Affine a) : D.Common O G where
  q := H.initialGauge.rescale.q
  regular := H.initialGauge.rescale.regular
  normalized := H.initialGauge.initial
  scale n := (H.boosted n).rescaled H.initialGauge
  smooth n := (H.boosted n).regular H.initialGauge
  positive n := (H.boosted n).rescaled_pos H.initialGauge
  metric n := (H.boosted n).change_metric H.initialGauge
  w₀ := H.initialGauge.rescale.w
  p₀ := H.initialGauge.rescale.p
  e := H.initialGauge.rescale.e
  w_cont := H.initialGauge.rescale.w_cont
  p_cont := H.initialGauge.rescale.p_cont
  e_cont := H.initialGauge.rescale.e_cont
  tangent := H.initialGauge.rescale.tangent
  pressure n := (H.boosted n).change_pressure H.initialGauge
  torsion n := (H.boosted n).change_torsion H.initialGauge
  matter n := (H.boosted n).change_matter H.initialGauge (hr.saturated n)

lemma affine_of_equality (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O)
    (he : A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖ ^ 2 + mν A.nu a ^ 2)) :
    (H.clock h).Affine a := by
  obtain ⟨k,hk,hg⟩ := D.good_rays hn ha ho he
  exact (H.clock h).affine (D.cap_limit O) hk.tendsto_atTop (hg.mono fun _ hx => hx.1)

lemma affine_of_schwarzschild (ha : 0 < a) (hp : P.Schwarzschild a) :
    (H.clock h).Affine a := by
  intro x s hs
  let I := H.initialGauge
  let t := I.normalized x s
  have ht : 0 ≤ t := div_nonneg hs (I.positive _).le
  obtain ⟨u,v,hf⟩ := CK.frame_at (pt_dot_self x)
  let U := ![u,v]
  have F : Frame (U 0) (U 1) (pt x) := hf
  have hu := (round_iff F _ _).mpr (hp.metric x t ht)
  have he : P.speed x * t = s := by
    rw [← I.speed_eq]
    exact mul_div_cancel₀ _ (I.positive x).ne'
  change Geometry.radius x (P.q x t) = _
  rw [Geometry.radius,Geometry.gramDet,det_block F,hu,he,Matrix.det_smul,Matrix.det_one,mul_one]
  change Real.sqrt (Real.sqrt (((a+s)^2)^2)) = a + s
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (by positivity)]

lemma schwarzschild_iff (hr : (H.clock h).Affine a) :
    (H.common h hr).Schwarzschild ↔ P.Schwarzschild a := by
  let I := H.initialGauge
  constructor
  · intro he
    refine ⟨I.speed_pos,?_,?_,?_,?_⟩
    · intro x s hs u v hu hv
      have ht := he.metric x (I.d (pt x)*s) (mul_nonneg (I.positive _).le hs) u v hu hv
      change P.q x (I.normalized x (I.d (pt x)*s)) u ⬝ᵥ v = _ at ht
      rw [I.at_time,I.speed_eq] at ht
      exact ht
    · intro x
      have hp : I.d (pt x) * P.p x = 0 := he.pressure x
      exact (mul_eq_zero.mp hp).resolve_left (I.positive x).ne'
    · intro x
      have hw : P.w x + I.weight x = 0 := he.torsion x
      rw [I.weight_eq,← sub_eq_add_neg] at hw
      exact sub_eq_zero.mp hw
    · intro x t ht
      have he' : P.e x (I.normalized x (I.d (pt x)*t)) = 0 :=
        he.energy x _ (mul_nonneg (I.positive _).le ht)
      rwa [I.at_time] at he'
  · intro he
    refine ⟨?_,?_,?_,?_⟩
    · intro x s hs u v hu hv
      change P.q x (I.normalized x s) u ⬝ᵥ v = _
      rw [he.metric _ (I.normalized x s) (div_nonneg hs (I.positive x).le) u v hu hv,← I.speed_eq,
        Sheet.InitialGauge.normalized,mul_div_cancel₀ _ (I.positive x).ne']
    · intro x
      change I.d (pt x) * P.p x = _
      rw [he.pressure,mul_zero]
    · intro x
      change P.w x + I.weight x = _
      rw [I.weight_eq,he.torsion,add_neg_cancel]
    · intro x t ht
      exact he.energy x _ (div_nonneg ht (I.positive x).le)

include H h in
theorem equality_iff (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O) :
    A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ↔ P.Schwarzschild a := by
  have he (hr : (H.clock h).Affine a) :=
    ((H.common h hr).equality_iff h hn ha ho).trans (H.schwarzschild_iff h hr)
  exact ⟨fun hh => (he (H.affine_of_equality h hn ha ho hh)).mp hh,
    fun hs => (he (H.affine_of_schwarzschild h ha hs)).mpr hs⟩

include H h in
theorem limit_iff (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O) :
    P.Schwarzschild a ↔ SchwarzschildLimit (D.boosted O) a A.nu := by
  have he (hr : (H.clock h).Affine a) :=
    (H.schwarzschild_iff h hr).symm.trans ((H.common h hr).boundary h hn ha ho).2.2.2.2
  exact ⟨fun hs => (he (H.affine_of_schwarzschild h ha hs)).mp hs,
    fun hl => (he (hl.affine (H.clock h) (D.cap_limit O))).mpr hl⟩

include H h in
/-- Full degree-zero and degree-one limits, timelikeness, invariant
mass bound and rigidity in the original affine parameter. The restriction
laws are imposed on the original physical cuts in their individual skies.
The aligned angular estimate is supplied by the FG uniformization. -/
theorem boundary (hn : A.IsNull) (ha : 0 < a) (ho : AtRest A a O) :
    (∀ τ, (∀ᶠ z in 𝓝[>] (0:ℝ), Integrable (B.density τ z) skyMeasure ∧
        Integrable (fun x => B.density τ z x • (x : Fit.E3)) skyMeasure) ∧
      Tendsto (B.energy τ) (𝓝[>] 0) (𝓝 A.boundaryEnergy) ∧
      Tendsto (B.dipole τ) (𝓝[>] 0) (𝓝 A.boundaryDipole)) ∧
    ‖A.boundaryDipole‖ < A.boundaryEnergy ∧
    Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ≤ A.boundaryEnergy ∧
    (A.boundaryEnergy = Real.sqrt (‖A.boundaryDipole‖^2 + mν A.nu a^2) ↔ P.Schwarzschild a) ∧
    (P.Schwarzschild a ↔ SchwarzschildLimit (D.boosted O) a A.nu) := by
  have hν := A.nu_pos
  have hm : 0 < mν A.nu a := by unfold mν; positivity
  have hp := D.penrose hn
  exact ⟨fun τ => ⟨(B.integrable_density hn).mono fun _ hτ => hτ τ,B.boundary_charge hn τ⟩,
    (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (sq_pos_of_pos hm))).trans_le hp,
    hp,H.equality_iff h hn ha ho,H.limit_iff h hn ha ho⟩

end OnSheet
end Exhaustion
end Rest

end NullPenrose.Uniformization.FG
end
