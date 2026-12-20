module

public import NullPenrose.Uniformization.BondiCompleteRigidity

/-!
# The invariant inequality on a complete smooth end

The transported optical data are fitted independently for each observer.
The optimal timelike bound follows by choosing one boost against the
dipole, and equality is tested after passing to the true rest observer.
Every matter component vanishes on and above the initial graph in the
original coordinates.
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

lemma optimize (P : Four) {a : ℝ} (ha : 0 < a)
    (h : ∀ O : Observer, a ≤ 2 * (action O P).1) :
    sqrt (‖P.2‖^2 + (a/2)^2) ≤ P.1 := by
  let m := a/2
  have hm : 0 < m := half_pos ha
  obtain ⟨v,hv,hd⟩ := SkyMomentum.opposite_axis P.2
  let t := arsinh (‖P.2‖ / m)
  have hs : sinh t = ‖P.2‖ / m := sinh_arsinh _
  have hc : cosh t * m = sqrt (‖P.2‖ ^ 2 + m ^ 2) := by
    have he := cosh_sq_sub_sinh_sq t
    rw [hs] at he
    field_simp at he
    have hi : (cosh t * m)^2 = ‖P.2‖^2 + m^2 := by nlinarith
    rw [← hi,Real.sqrt_sq (mul_pos (cosh_pos t) hm).le]
  let O : Observer := ⟨v,t,hv⟩
  have hp : m ≤ cosh t * P.1 + sinh t * inner ℝ (WithLp.toLp 2 v : Fit.E3) P.2 := by
    change a/2 ≤ (action O P).1
    linarith only [h O]
  rw [hd,hs] at hp
  field_simp at hp
  have hn : 0 < ‖P.2‖^2 + m^2 := by positivity
  apply (mul_le_mul_iff_right₀ (sqrt_pos.mpr hn)).mp
  change sqrt (‖P.2‖^2 + m^2) * sqrt (‖P.2‖^2 + m^2) ≤ _
  rw [← _root_.sq,Real.sq_sqrt hn.le,← hc]
  linarith only [hp]

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x))

def AllExact (O : Observer) (ha : ∀ x : Sph, a < C.radius (pt x)) :=
  let R := data C O Y h d ha
  ∃ Z : Test uncharged, R.Matched Z 0 ∧ Z.a = C.areaRadius ∧
    (∀ x : Sph, C.pressure (Y.expansion h) (pt x) = 0) ∧ ∀ ω,
      (R.beam Z ω).moment = 0 ∧ (R.beam Z ω).MatchedJacobi ∧
      ∀ s, 0 < s → (R.X ω).j s = 0 ∧ R.e (s,RN.sky ω) = 0 ∧
        R.mixed ω s = 0 ∧ R.Aligned Z ω s

variable (hc : ∀ O, SkyFamily.LocalCross C O Y h d)
  (hp : ∀ x : Sph, 0 ≤ C.pressure (Y.expansion h) (pt x))

include ha hc hp

theorem observer_bound (O : Observer) : C.areaRadius ≤ 2 * (action O (momentum Y.m)).1 := by
  have hm := Mixed.local_mixed C O Y h d ha
  have hb := (data C O Y h d ha).bound (laws C O Y h d ha (hc O) hm)
    ((initial_pressure C O Y h d ha).mpr hp)
  rw [energy C O Y h d ha (hc O),area] at hb
  exact hb

theorem observer_equality (O : Observer) :
    2 * (action O (momentum Y.m)).1 = C.areaRadius ↔ AllExact C Y h d O ha := by
  have hm := Mixed.local_mixed C O Y h d ha
  have he := (rays_of_fields C O Y h d ha).rigidity (SkyFamily.regular Y h)
    (laws C O Y h d ha (hc O) hm) ((initial_pressure C O Y h d ha).mpr hp)
  unfold AllExact
  dsimp only
  rw [← energy C O Y h d ha (hc O),← area C O Y h d ha,← initial_zero C O Y h d ha]
  exact he

theorem invariant_bound :
    sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2) ≤ (momentum Y.m).1 :=
  optimize _ C.positive_area (observer_bound C Y h d ha hc hp)

theorem future_timelike : ‖(momentum Y.m).2‖ < (momentum Y.m).1 := by
  apply lt_of_lt_of_le _ (invariant_bound C Y h d ha hc hp)
  have ha' := C.positive_area
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (momentum Y.m).2)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))

theorem invariant_equality :
    (momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2) ↔
      ∃ O : Observer, (action O (momentum Y.m)).2 = 0 ∧ AllExact C Y h d O ha := by
  rw [rest_iff _ (future_timelike C Y h d ha hc hp) C.positive_area]
  constructor
  · rintro ⟨O,hO⟩
    refine ⟨O,congrArg Prod.snd hO,(observer_equality C Y h d ha hc hp O).mp ?_⟩
    rw [hO]
    simp
    ring
  rintro ⟨O,hO,hE⟩
  have he := (observer_equality C Y h d ha hc hp O).mpr hE
  exact ⟨O,Prod.ext (show (action O (momentum Y.m)).1 = C.areaRadius/2 by linarith) hO⟩

theorem equality_matter
    (he : (momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖^2 + (C.areaRadius/2)^2)) :
    (∀ x : Sph, C.pressure (Y.expansion h) (pt x) = 0) ∧
      ∀ x : Sph, ∀ r ≥ C.radius (pt x),
        X.j.atPoint r x = 0 ∧ X.e.atPoint r x = 0 ∧ ∀ i, (X.J i).atPoint r x = 0 := by
  obtain ⟨O,_,Z,_,_,hp₀,hZ⟩ := (invariant_equality C Y h d ha hc hp).mp he
  refine ⟨hp₀,fun x r hr => ?_⟩
  have hh := rays_of_fields C O Y h d ha
  have ht : (SkyFamily.affine C O Y h d).tilted O 0 (pt x) ≤ r := by
    exact (C.initial O (S := Y.expansion h) d.toOrders.kappa (pt x)).trans_le hr
  have hm := hh.zero_matter_closed (SkyFamily.regular Y h)
    (fun ω s hs => ⟨((hZ ω).2.2 s hs).1,((hZ ω).2.2 s hs).2.1⟩) x ht
  exact ⟨hm.1,hm.2.1,fun i => congrFun hm.2.2 i⟩

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
