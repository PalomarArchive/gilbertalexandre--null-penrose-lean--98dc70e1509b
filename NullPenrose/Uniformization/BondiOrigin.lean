module

public import NullPenrose.Uniformization.BondiMixedLaw

/-!
# Expansion at a general first cut

The luminosity graph formula gives one scalar pressure before any
observer is chosen. In the affine rest labels it is multiplied by a
strictly positive lapse. This preserves both weak trappedness and
vanishing on the whole initial cut.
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
namespace Cut

open NullPenrose.ShearedFit
open scoped ContDiff

variable (C : Cut) (S : Expansion)

def slope := tgrad (fun y => log (C.radius y))
def direction (x : V3) := reciprocal (S.A (C.radius x,x)) (C.slope x)

def pressure (x : V3) :=
  let r := C.radius x
  let v := C.direction S x
  S.p (r,x) + divergence (C.direction S) x / r +
    2 * (S.w (r,x) ⬝ᵥ v) / r + S.κ (r,x) * (C.slope x ⬝ᵥ v)

lemma direction_smooth {T : Radiation} (g : RegularFields S T) :
    ContDiff ℝ 1 (C.direction S) := by
  have hl : ContDiff ℝ 2 (fun y => log (C.radius y)) :=
    (C.smooth.of_le (by norm_num)).log (fun y => (C.positive y).ne')
  exact (reciprocal_smooth.comp
    ((g.metric.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 4)).comp
      ((C.smooth.of_le (by norm_num)).prodMk contDiff_id))).clm_apply (contDiff_tgrad hl)

variable (O : Observer) (h : ScaledOrder 3 4 S.κ)

lemma slope_initial (x : Sph) :
    logSlope O (C.gauge O h).R 0 (pt x) = C.slope (pt x) := by
  rw [logSlope_eq O (((C.gauge O h).radius_smooth le_rfl).differentiable (by norm_num) _)
    ((C.gauge O h).radius_positive le_rfl _) (pt_dot_self x)]
  change tgrad (fun y => log ((C.gauge O h).tilted O 0 y)) (pt x) = _
  simp_rw [C.initial O h]
  rfl

lemma flux_initial (x : Sph) :
    flux O S (C.gauge O h).R 0 (pt x) = C.direction S (pt x) := by
  rw [flux,C.slope_initial]
  change reciprocal (S.A ((C.gauge O h).tilted O 0 (pt x),pt x)) _ = _
  rw [C.initial]
  rfl

lemma divergence_initial {T : Radiation} (g : RegularFields S T) (x : Sph) :
    divergence (flux O S (C.gauge O h).R 0) (pt x) = divergence (C.direction S) (pt x) := by
  apply tangentialTrace_congr
  intro v hv
  exact tangent_congr (C.flux_initial S O h)
    ((SectionAt.slice le_rfl ((C.gauge O h).graphFlux_section O le_rfl (pt x) g)).differentiableAt
      one_ne_zero)
    ((C.direction_smooth S g).differentiable one_ne_zero _) hv

lemma pressure_initial {T : Radiation} (g : RegularFields S T) (x : Sph) :
    Bundle.pressure O S (C.gauge O h).rays 0 (pt x) =
      (C.gauge O h).scale O 0 (pt x) * C.pressure S (pt x) := by
  have he : graphPressure O S (C.gauge O h).R 0 (pt x) = C.pressure S (pt x) := by
    dsimp only [graphPressure]
    rw [C.divergence_initial S O h g,C.flux_initial,C.slope_initial,
      show level O ((C.gauge O h).R 0 (pt x)) (pt x) = C.radius (pt x) from C.initial O h _]
    rfl
  rw [Bundle.pressure,← show (C.gauge O h).R = Bundle.sectionRadius (C.gauge O h).rays from rfl,
    he,Gauge.scale]
  ring

end Cut

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
