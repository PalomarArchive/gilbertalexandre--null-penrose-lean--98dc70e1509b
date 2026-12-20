module

public import NullPenrose.Uniformization.BondiSmoothOrder

/-!
# Identification of the rest energy with the luminosity charge

Uniform convergence of the pressure coefficient permits integration
of the four-vector on a fixed sky. Uniqueness of the limit identifies
it with each luminosity charge, including the value supplied by the
finite-sheet inequality.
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

open Luminosity NullPenrose.Potential.Schauder

namespace Smooth

def momentumL : C(Sph,ℝ) →L[ℝ] Four :=
  LinearMap.mkContinuous
    ({ toFun := fun m => momentum m
       map_add' := by
         intro m n
         rw [momentum, momentum, momentum, ← integral_add
           (current_integrable (integrable_of_cont m.continuous))
           (current_integrable (integrable_of_cont n.continuous))]
         simp only [current, ContinuousMap.add_apply, add_smul]
       map_smul' := by
         intro c m
         rw [momentum, momentum, ← integral_smul]
         simp only [current, ContinuousMap.smul_apply, RingHom.id_apply, smul_smul,
           smul_eq_mul] } : C(Sph,ℝ) →ₗ[ℝ] Four)
    1 (by
      intro m
      rw [one_mul]
      change ‖∫ x, current m x ∂skyMeasure‖ ≤ _
      have h : ∀ x : Sph, ‖current m x‖ ≤ ‖m‖ := by
        intro x
        rw [current, norm_smul]
        simpa [direction, Prod.norm_def, mem_sphere_zero_iff_norm.mp x.property]
          using m.norm_coe_le_norm x
      simpa using norm_integral_le_of_norm_le_const (μ := skyMeasure) (Eventually.of_forall h))

lemma momentumL_eq (m : C(Sph,ℝ)) : momentumL m = momentum m := rfl

lemma normalized_momentum {m : C(Sph,ℝ)} {P : Four}
    (h : IsCharge (fun _ => 1) (fun x => (x:Fit.E3)) m P) :
    momentumL m = (2:ℝ) • P := by
  rw [momentumL_eq, components (integrable_of_cont m.continuous)]
  ext1
  · simpa using h.time.eq
  · simpa using h.space.eq

variable {X : Fields} {p : Ex} {a : ℝ} (Y : Orders X)

theorem charge_limit {P : ℝ → Four}
    (h : ∀ᶠ r in atTop, IsCharge (fun _ => 1) (fun x => (x:Fit.E3)) (X.z.atPoint r) (P r)) :
    Tendsto P atTop (𝓝 (momentum Y.m)) := by
  have ht := ((momentumL.continuous.continuousAt.tendsto.comp Y.pressure).const_smul
    (2:ℝ)⁻¹)
  rw [map_smul, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at ht
  refine ht.congr' ?_
  filter_upwards [h] with r hr
  change (2:ℝ)⁻¹ • momentumL (X.z.continuousMap r) = P r
  rw [normalized_momentum (m := X.z.continuousMap r) hr, inv_smul_smul₀ (by norm_num)]

theorem charges_of_evolution {Z : EndAt p}
    (hz : @Evolution.Solves (Sobolev.alpha p) (Sobolev.scale p) Z a)
    (he : ∀ᶠ r in atTop, (@Evolution.F (Sobolev.alpha p) (Sobolev.scale p) Z r).z = X.z.atPoint r) :
    momentum Y.m = (@Evolution.energy (Sobolev.alpha p) (Sobolev.scale p) Z,
      @Evolution.dipole (Sobolev.alpha p) (Sobolev.scale p) Z) := by
  let s := Sobolev.scale p
  refine tendsto_nhds_unique (charge_limit Y ?_) hz.normalized_tendsto
  filter_upwards [he] with r hr
  rw [← hr]
  exact Z.normalized_charge r

theorem solved_charges {R : ℝ} (h : X.Solves p a) (hR : a < R)
    (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24) :
    momentum Y.m =
      (@Evolution.energy (Sobolev.alpha p) (Sobolev.scale p) (X.endData p (h.cuts hR hs)),
       @Evolution.dipole (Sobolev.alpha p) (Sobolev.scale p) (X.endData p (h.cuts hR hs))) := by
  refine charges_of_evolution Y (h.evolution hR hs) ?_
  filter_upwards [eventually_ge_atTop R] with r hr
  exact funext (h.represents_cuts hR hs hr).z

theorem rest_criterion {R aC : ℝ} (h : X.Solves p a) (hR : a < R)
    (hs : ∀ t ≥ R, ‖X.g.sky p t - sphereAt p‖ ≤ 1/24)
    (haC : 0 < aC)
    (hf : @Evolution.TerminalSheets (Sobolev.alpha p) (Sobolev.scale p)
      (X.endData p (h.cuts hR hs)) (fun _ => aC)) :
    ‖(momentum Y.m).2‖ < (momentum Y.m).1 ∧
    sqrt (‖(momentum Y.m).2‖ ^ 2 + (aC / 2) ^ 2) ≤ (momentum Y.m).1 ∧
    ((momentum Y.m).1 = sqrt (‖(momentum Y.m).2‖ ^ 2 + (aC / 2) ^ 2) ↔
      ∃ O : Observer, momentum ((Y.expansion h).boostedMass O) = (aC/2, 0)) := by
  let s := Sobolev.scale p
  have hineq : sqrt (‖(momentum Y.m).2‖ ^ 2 + (aC / 2) ^ 2) ≤ (momentum Y.m).1 := by
    rw [solved_charges Y h hR hs]
    exact (h.evolution hR hs).bondi_bound_of_tendsto hf tendsto_const_nhds
  have ht : ‖(momentum Y.m).2‖ < (momentum Y.m).1 := by
    refine lt_of_lt_of_le ?_ hineq
    rw [Real.lt_sqrt (norm_nonneg _)]
    exact lt_add_of_pos_right _ (by positivity)
  exact ⟨ht, hineq, (Y.expansion h).mass_equality_iff ht haC⟩

end Smooth

end Rest

end NullPenrose.Uniformization.Bondi
