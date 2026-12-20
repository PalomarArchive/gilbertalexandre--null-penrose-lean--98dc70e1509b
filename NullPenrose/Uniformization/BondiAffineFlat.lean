module

public import NullPenrose.Uniformization.BondiAffineCross

/-!
# The flat functional in boosted generator coordinates

Use the aberration map to return to round area measure in the new
labels. The connection square and the transformed luminosity radius
carry the same conformal factor. No convergence hypothesis on the
raywise energy occurs in the balance.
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
open Balance

lemma weighted_integrable_iff (O : Observer) {f : Sph → ℝ} :
    Integrable f skyMeasure ↔
      Integrable (fun x => weight O x * f (sky O x)) skyMeasure := by
  have he : Measurable (fun x => ENNReal.ofReal ((factor O x ^ 2)⁻¹)) :=
    ((factor_cont O).measurable.pow_const (2:ℕ)).inv.ennreal_ofReal
  rw [← (sky_measure O).integrable_comp_emb (sky O).measurableEmbedding,
    integrable_withDensity_iff_integrable_smul' he
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),
    smul_eq_mul, weight]

lemma weighted_average_iff (O : Observer) {f : Sph → ℝ} {a : ℝ} :
    Avg f a ↔ Avg (fun x => weight O x * f (sky O x)) a := by
  constructor
  · intro h
    rw [← h.eq]
    exact weighted_change O h.int
  intro h
  have hi := (weighted_integrable_iff O).mpr h.int
  exact ⟨hi,(weighted_change O hi).eq.symm.trans h.eq⟩

namespace Gauge
variable (D : Gauge) (O : Observer) (S : Expansion) (T : Radiation)

/-- Data as functions of the new round sky. -/
def radius (s : ℝ) (y : Sph) := D.R s (pt ((sky O).symm y))
def offset (y : Sph) := D.intercept (pt ((sky O).symm y))
def pressure (s : ℝ) (y : Sph) := Bundle.pressure O S D.rays s (pt ((sky O).symm y))
def matter (s : ℝ) (y : Sph) := D.incoming O S T s (pt ((sky O).symm y))
def connectionSq (s : ℝ) (y : Sph) :=
  let x := (sky O).symm y
  factor O x ^ 2 * Matter.charge (D.cometric O S s (pt x)) (D.connection O S s (pt x))

def flux (s : ℝ) (y : Sph) :=
  D.connectionSq O S s y + D.radius O s y ^ 2 * D.matter O S T s y

def flat (y : Sph) :=
  D.offset O y + D.radius O 0 y ^ 2 * D.pressure O S 0 y + accumulated (D.flux O S T) y

lemma flux_scaled (s : ℝ) (x : Sph) :
    weight O x * D.flux O S T s (sky O x) = D.cost O S T s x := by
  simp only [flux,connectionSq,radius,matter,Homeomorph.symm_apply_apply,weight,factor,cost,
    tilted,level,div_pow]
  field_simp [(O.fpos _).ne']

lemma flat_scaled {x : Sph} :
    weight O x * D.flat O S T (sky O x) = D.energyDensity O S T x := by
  rw [flat, mul_add, mul_add, accumulated, ← integral_const_mul]
  simp only [D.flux_scaled O S T]
  simp only [offset,radius,pressure,Homeomorph.symm_apply_apply,
    energyDensity,pressureDensity,tilted,level,weight,factor,div_eq_mul_inv,accumulated]
  ring

lemma flux_integrable {x : Sph} (h : IntegrableOn (fun s => D.cost O S T s x) (Ioi 0)) :
    IntegrableOn (fun s => D.flux O S T s (sky O x)) (Ioi 0) := by
  refine (h.const_mul (weight O x)⁻¹).congr (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← D.flux_scaled O S T s x,inv_mul_cancel_left₀ (weight_pos O x).ne']

namespace Cross

variable {D O S T} (h : D.Cross O S T)
include h

lemma flux_ae (hs : UniformExpansion S) :
    ∀ᵐ y ∂skyMeasure, IntegrableOn (fun s => D.flux O S T s y) (Ioi 0) := by
  rw [← (sky_measure O).map_eq,(sky O).measurableEmbedding.ae_map_iff]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [(h.integrated hs).1] with x hx
  exact D.flux_integrable O S T hx

theorem flat_energy (hs : UniformExpansion S) :
    Avg (D.flat O S T) (2 * observed O S) := by
  rw [weighted_average_iff O]
  exact (h.balance hs).congr (fun _ => (D.flat_scaled O S T).symm) rfl

end Cross

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
