module

public import NullPenrose.Uniformization.BondiRound
public import NullPenrose.Uniformization.BondiPenrose
public import NullPenrose.Uniformization.BondiGraph
public import NullPenrose.Uniformization.BondiIdentification

/-!
# Finite physical representatives of round luminosity ends

The same radial incoming source produces a finite physical pencil
between the initial and every final section. Vanishing initial
expansion and the mass evolution identify the transverse expansion
of that pencil on the terminal cut.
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

variable {α : Exponent} [S : FunctionScale α]

namespace Round

variable (D : Gradient)

open SphericalSheet

variable {a R : ℝ} {z e : ℝ → ℝ}

structure Profile (a : ℝ) (z e : ℝ → ℝ) : Prop where
  positive : 0 < a
  continuous : Continuous e
  nonneg : ∀ r ∈ Ici a, 0 ≤ e r
  initial : z a = a
  derivative : ∀ r ∈ Ici a, HasDerivAt z (r^2 * e r) r
  energy : IntegrableOn (fun r => r^2 * e r) (Ioi a)

namespace Profile

variable (P : Profile a z e)

include P

lemma continuous_shift : Continuous (fun t => e (t+a)) :=
  P.continuous.comp (continuous_id.add continuous_const)

lemma nonneg_shift : ∀ t ∈ Icc 0 (R-a), 0 ≤ e (t+a) :=
  fun _ ht => P.nonneg _ (le_add_of_nonneg_left ht.1)

lemma deriv_shift : ∀ t ∈ Icc 0 (R-a), HasDerivAt z ((t+a)^2 * e (t+a)) (t+a) :=
  fun _ ht => P.derivative _ (le_add_of_nonneg_left ht.1)

def representation (hR : a < R) : CutRepresentation R 0 (cut (z R)) where
  sheet := physical P.positive hR (fun t => e (t+a)) P.continuous_shift P.nonneg_shift
  generator := skyPt
  direction ω := by
    rw [← direction_apply_map, directionMap_zero]
    rfl
  radial := by
    refine Eventually.of_forall fun ω => ?_
    rw [radius_zero, Scalar.one_apply, mul_one,
      terminal_radius P.positive hR _ P.continuous_shift P.nonneg_shift]
  curvature := by
    refine Eventually.of_forall fun ω => ?_
    rw [graph_gauss P.positive hR _ P.continuous_shift P.nonneg_shift]
    exact (add_zero _).symm
  pressure := by
    refine Eventually.of_forall fun ω => ?_
    rw [radius_zero, Scalar.one_apply, one_mul,
      graph_pressure P.positive hR _ P.continuous_shift P.nonneg_shift ω.1 ω.2 z P.initial
        P.deriv_shift]
    rfl
  divergence := by
    refine Eventually.of_forall fun ω => ?_
    rw [Z_zero P.positive hR _ P.continuous_shift P.nonneg_shift]
    simp [divS, cut]
  square := by
    refine Eventually.of_forall fun ω => ?_
    rw [Z_zero P.positive hR _ P.continuous_shift P.nonneg_shift]
    simp [cut]

lemma area_radius (hR : a < R) : (P.representation hR).sheet.aC = a :=
  area P.positive hR _ P.continuous_shift P.nonneg_shift

theorem terminal_sheets : (endData D z e).TerminalSheets (fun _ => a) := by
  intro K _
  filter_upwards [eventually_gt_atTop a] with r hr
  intro b _ _ hb _
  have hz : ‖b‖ ≤ 0 := by simpa [Evolution.H, endData] using hb
  obtain rfl : b = 0 := norm_le_zero_iff.mp hz
  exact ⟨P.representation hr, P.area_radius hr⟩

theorem evolution (hk : WeakCurvature D round 0) : (endData D z e).Solves a :=
  solves D hk P.positive (fun r hr => P.nonneg r (le_of_lt hr)) P.energy
    (fun r hr => P.derivative r (le_of_lt hr))

theorem invariant (hk : WeakCurvature D round 0) :
    Real.sqrt (‖(endData D z e).dipole‖ ^ 2 + a ^ 2 / 4) ≤ (endData D z e).energy :=
  (P.evolution D hk).bondi_bound (P.terminal_sheets D)

end Profile

/-- Ingoing metric coefficients in unit-lapse coordinates. -/
def sachs (z : ℝ → ℝ) : SachsData where
  Q _ := 1
  U _ := 0
  dU _ := 0
  divU _ _ := 0
  V r _ := r - z r
  p r _ := (z r - r) / r^2
  integrable_div _ := integrable_zero _ _ _
  integrable_V _ := integrable_const _

lemma chart (ha : 0 < a) : (sachs z).Chart (endData D z e) a := by
  refine ⟨?_, fun _ _ => hasDerivAt_const _ _, ?_, fun _ _ => zero_tangent,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r _
    rw [kappa_zero, zero_mul]
    exact hasDerivAt_const _ _
  · intro r _
    refine ⟨zero_tangent, ?_⟩
    simp [sachs, endData, D.constant]
  · intro r _
    simpa only [endData, sachs, zero_density] using zero_divergence D
  · intro r hr
    have hp := ha.trans hr
    exact Eventually.of_forall fun _ => by
      simp [sachs, endData, cut, mul_div_cancel₀, hp.ne']
  · intro r _
    exact Eventually.of_forall fun _ => by simp [sachs]; ring
  · simp [sachs]
  · simp [sachs]

lemma mass_limit {m : ℝ} (hz : Tendsto z atTop (𝓝 (2*m))) :
    Tendsto (fun r => ∫ x, ‖(sachs z).doubledMass r x / 2 - m‖ ∂skyMeasure)
      atTop (𝓝 0) := by
  simpa [SachsData.doubledMass, sachs] using ((hz.div_const 2).sub_const m).norm

end Round

end NullPenrose.Uniformization.Bondi
