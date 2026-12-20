module

public import NullPenrose.Uniformization.BondiTerminalPressure
public import NullPenrose.Uniformization.BondiRestEnergy
public import NullPenrose.Uniformization.SobolevTerminal

/-!
# Rest energy for a fixed inner cut

Use one and the same inner cut for the finite observations and the
complete affine rays. Its area radius is invariant under the boost.
The energy of the complete rays in a rest sky is the invariant mass
of the luminosity data, with every ray integral converging.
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

open Luminosity NullPenrose.Potential.Schauder

namespace Cut
variable (C : Cut) (O : Observer)

def areaRadius := sqrt (∫ x : Sph, C.radius (pt x) ^ 2 ∂skyMeasure)

lemma integrable : Integrable (fun x : Sph => C.radius (pt x) ^ 2) skyMeasure :=
  integrable_of_cont ((C.smooth.continuous.comp continuous_pt).pow 2)

lemma positive_area : 0 < C.areaRadius := by
  rw [areaRadius]
  apply Real.sqrt_pos.mpr
  have h : ∀ x : Sph, 0 < C.radius (pt x) ^ 2 :=
    fun x => sq_pos_of_pos (C.positive _)
  rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le) C.integrable]
  have he : Function.support (fun x : Sph => C.radius (pt x) ^ 2) = univ := by
    ext x
    exact iff_of_true (h x).ne' (mem_univ x)
  rw [he,measure_univ]
  exact zero_lt_one

lemma area : Avg (fun x : Sph => C.radius (pt x)^2) (C.areaRadius^2) :=
  ⟨C.integrable,(Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).symm⟩

variable {S : Expansion} (hκ : ScaledOrder 3 4 S.κ)

lemma boosted_area : Avg (fun y => (C.gauge O hκ).radius O 0 y ^ 2) (C.areaRadius^2) := by
  rw [weighted_average_iff O]
  refine C.area.congr (fun x => ?_) rfl
  rw [Gauge.radius,Homeomorph.symm_apply_apply,Gauge.R,Bundle.sectionRadius,Ray.radius_zero]
  change C.radius (pt x)^2 = weight O x * (C.origin O (pt x))^2
  rw [origin,weight,factor,mul_pow,inv_mul_cancel_left₀ (sq_pos_of_pos (O.fpos _)).ne']

end Cut

namespace SkyFamily
variable {X : Fields} {p : Ex} {a : ℝ} (C : Cut) (O : Observer)
variable (Y : Smooth.Orders X) (h : X.Solves p a) (d : Differentiated X)

def affine (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a)
    (d : Differentiated X) :=
  C.gauge O (S := Y.expansion h) d.toOrders.kappa

def LocalCross := (affine C O Y h d).Focus O (Y.expansion h) (Radiation.fromFields X)

def energy := (affine C O Y h d).flat O (Y.expansion h) (Radiation.fromFields X)

def flux := (affine C O Y h d).flux O (Y.expansion h) (Radiation.fromFields X)

theorem affine_cross (ha : ∀ x : Sph, a < C.radius (pt x)) (he : LocalCross C O Y h d) :
    (affine C O Y h d).Cross O (Y.expansion h) (Radiation.fromFields X) :=
  cross Y h (C.covers O d.toOrders.kappa ha)
    (fun _ hs => C.levels O d.toOrders.kappa hs) he

theorem energy_eq (ha : ∀ x : Sph, a < C.radius (pt x)) (he : LocalCross C O Y h d) :
    (∀ y, IntegrableOn (fun s => flux C O Y h d s y) (Ioi 0)) ∧
      Avg (energy C O Y h d) (2 * (action O (momentum Y.m)).1) :=
  (affine_cross C O Y h d ha he).complete_balance (regular Y h)
    (d.bounds Y h) (Radiation.decay Y)

theorem rest_criterion (ht : X.Terminal p (fun _ => C.areaRadius)) :
    ‖(momentum Y.m).2‖ < (momentum Y.m).1 ∧
    sqrt (‖(momentum Y.m).2‖ ^ 2 + (C.areaRadius / 2) ^ 2) ≤ (momentum Y.m).1 ∧
    ((momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖ ^ 2 + (C.areaRadius / 2) ^ 2) ↔
      ∃ A : Observer, momentum ((Y.expansion h).boostedMass A) = (C.areaRadius/2, 0)) := by
  obtain ⟨R,hR,hs⟩ := h.exterior
  exact Smooth.rest_criterion Y h hR hs C.positive_area (h.terminal_sheets hR hs ht)

theorem rest_energy (ha : ∀ x : Sph, a < C.radius (pt x))
    (ht : X.Terminal p (fun _ => C.areaRadius))
    (he : ∀ A, LocalCross C A Y h d) :
    ∃ A : Observer,
      momentum ((Y.expansion h).boostedMass A) = (sqrt (invariant (momentum Y.m)),0) ∧
      Avg (fun y => (affine C A Y h d).radius A 0 y ^ 2) (C.areaRadius^2) ∧
      (∀ y, IntegrableOn (fun s => flux C A Y h d s y) (Ioi 0)) ∧
      Avg (energy C A Y h d) (2 * sqrt (invariant (momentum Y.m))) ∧
      ((momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖ ^ 2 + (C.areaRadius/2)^2) ↔
        (∫ y, energy C A Y h d y ∂skyMeasure) = C.areaRadius) := by
  have hp := (rest_criterion C Y h ht).1
  obtain ⟨A,hA⟩ := rest_exists (momentum Y.m) hp
  obtain ⟨hi,he'⟩ := energy_eq C A Y h d ha (he A)
  rw [hA] at he'
  refine ⟨A,((Y.expansion h).momentum_covariant A).2.trans hA,
    C.boosted_area A (S := Y.expansion h) d.toOrders.kappa,hi,he',?_⟩
  rw [he'.eq]
  constructor
  · intro heq
    have hs : invariant (momentum Y.m) = (C.areaRadius/2)^2 := by
      rw [invariant,heq,Real.sq_sqrt (by positivity),add_sub_cancel_left]
    rw [hs,Real.sqrt_sq (div_nonneg C.positive_area.le (by norm_num))]
    dsimp only
    ring
  intro heq
  apply (rest_iff _ hp C.positive_area).mpr
  refine ⟨A,hA.trans (Prod.ext ?_ rfl)⟩
  dsimp only at heq ⊢
  linarith

theorem equality_iff (ha : ∀ x : Sph, a < C.radius (pt x))
    (ht : X.Terminal p (fun _ => C.areaRadius))
    (he : ∀ A, LocalCross C A Y h d) :
    (momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖ ^ 2 + (C.areaRadius/2)^2) ↔
      ∃ A : Observer, (momentum ((Y.expansion h).boostedMass A)).2 = 0 ∧
        Avg (energy C A Y h d) C.areaRadius := by
  rw [(rest_criterion C Y h ht).2.2]
  constructor
  · rintro ⟨A,hA⟩
    have hi := (energy_eq C A Y h d ha (he A)).2
    have h₁ := ((Y.expansion h).momentum_covariant A).2.symm.trans hA
    change action A (momentum Y.m) = _ at h₁
    rw [h₁] at hi
    refine ⟨A,by rw [hA],hi.congr (fun _ => rfl) ?_⟩
    dsimp
    ring
  rintro ⟨A,hA,hi⟩
  have heq := (energy_eq C A Y h d ha (he A)).2.eq
  rw [hi.eq] at heq
  refine ⟨A,Prod.ext ?_ hA⟩
  rw [((Y.expansion h).momentum_covariant A).2]
  change (action A (momentum Y.m)).1 = C.areaRadius/2
  linarith

end SkyFamily

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
