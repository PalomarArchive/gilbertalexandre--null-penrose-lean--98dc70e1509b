module

public import NullPenrose.Uniformization.BondiRetraction

/-!
# Terminal pressure without transverse asymptotic assumptions

Changing an extension in the angular normal direction preserves the
tangential tensor divergence and all the graph pressures on the sky.
This lets us compute the pressure integral using the radial
retraction, while keeping the original fields in the cross law.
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

lemma tangentialTrace_congr {x : Sph} {A B : End3}
    (h : ∀ v, v ⬝ᵥ pt x = 0 → A v = B v) :
    tangentialTrace (pt x) A = tangentialTrace (pt x) B := by
  unfold tangentialTrace
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  exact h _ ((dotProduct_comm _ _).trans (project_tan x v))

lemma tensorDiv_retracted {H : V3 → End3} {x : Sph}
    (h : DifferentiableAt ℝ H (pt x)) (u : V3) :
    tensorDiv (H ∘ retract) (pt x) u = tensorDiv H (pt x) u := by
  have he : DifferentiableAt ℝ H (retract (pt x)) := by rwa [retract_pt]
  have hd := (smooth_retract (k := 1)).differentiable (by simp) (pt x)
  apply tangentialTrace_congr
  intro v hv
  simp only [ContinuousLinearMap.flip_apply,fderiv_comp _ he hd,
    ContinuousLinearMap.comp_apply,retract_pt,retract_derivative,
    project_eq ((dotProduct_comm _ _).trans hv)]

structure Bounds (S : Expansion) : Prop where
  metric : ScaledOrder 1 2 S.A
  connection : ScaledOrder 1 1 S.w
  pressure : ScaledOrder 0 1 (fun z => z.1 ^ 2 * S.p z + z.1)
  lapse : ScaledOrder 3 1 S.κ

namespace Bounds
variable {S : Expansion} (h : Bounds S)

def lifted (h : Bounds S) : Expansion where
  A := S.A ∘ retractSky
  H := S.H ∘ retract
  w := S.w
  W := S.W
  κ := S.κ
  p := S.p
  m := S.m
  tensor x := (angular_joint (S.tensor x) h.metric.radius).ordinary
  tangent x := by simpa [retract_pt] using S.tangent x
  tf x := by simpa [retract_pt] using S.tf x
  connection := S.connection
  mixed x u hu := (S.mixed x u hu).trans
    (tensorDiv_retracted (S.tensor x).limit_regular u).symm
  lapse := S.lapse
  pressure := S.pressure
  integrable := S.integrable

theorem uniform : UniformExpansion h.lifted := by
  refine ⟨fun x => angular_joint (S.tensor x) h.metric.radius,
    fun x => h.connection.radius.joint (S.connection x),?_,
    fun x => h.pressure.joint (S.pressure x)⟩
  intro x
  have hk := h.lapse.radius.radius.value.zero (pt x)
  refine hk.congr fun z => ?_
  simp only [smul_eq_mul, lifted, sq, mul_assoc]

lemma regular {T : Radiation} (g : RegularFields S T) : RegularFields h.lifted T :=
  ⟨g.metric.comp (retractSky_smooth (k := 4)),g.connection,g.nonaffine,
    g.pressure,g.outgoing,g.incoming,g.mixed⟩

variable (D : Gauge) (O : Observer)

lemma flux_eq (s : ℝ) (x : Sph) :
    flux O h.lifted D.R s (pt x) = flux O S D.R s (pt x) := by
  simp only [flux,follows,lifted,Function.comp_apply,retractSky,retract_pt]

lemma divergence_eq {T : Radiation} (g : RegularFields S T) {s : ℝ} (hs : 0 ≤ s) (x : Sph) :
    divergence (flux O h.lifted D.R s) (pt x) =
      divergence (flux O S D.R s) (pt x) := by
  apply tangentialTrace_congr
  intro v hv
  exact tangent_congr (h.flux_eq D O s)
    ((SectionAt.slice hs (D.graphFlux_section O hs (pt x) (h.regular g))).differentiableAt
      one_ne_zero)
    ((SectionAt.slice hs (D.graphFlux_section O hs (pt x) g)).differentiableAt one_ne_zero) hv

lemma measured_eq {T : Radiation} (g : RegularFields S T) {s : ℝ} (hs : 0 ≤ s) :
    D.measured O h.lifted s = D.measured O S s := by
  funext x
  simp only [Gauge.measured,Bundle.mass,Bundle.pressure,graphPressure]
  rw [← show D.R = Bundle.sectionRadius D.rays from rfl,h.divergence_eq D O g hs,h.flux_eq D O]
  rfl

end Bounds

namespace Gauge.Cross
open Balance
variable {D : Gauge} {O : Observer} {S : Expansion} {T : Radiation}
variable (hc : D.Cross O S T) (g : RegularFields S T) (h : Bounds S)
include hc g h

lemma terminal :
    Tendsto (D.charge O S) atTop (𝓝 (2 * observed O S - D.meanIntercept O)) := by
  have hm : ∀ᶠ s in atTop, AEStronglyMeasurable (D.measured O h.lifted s) skyMeasure := by
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [h.measured_eq D O g hs]
    exact (hc.measured_regular.integrable hs).aestronglyMeasurable
  refine (D.charge_limit O h.uniform hm).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [charge,charge,h.measured_eq D O g hs]

theorem complete_balance (ht : T.Decay) :
    (∀ y, IntegrableOn (fun s => D.flux O S T s y) (Ioi 0)) ∧
      Avg (D.flat O S T) (2 * observed O S) := by
  have hC := Balance.complete hc.measured_regular hc.variation hc.source hc.derivative
    (fun _ hs => (hc.average hs).eq)
    (fun s hs => D.cost_nonneg O S T hs.le (hc.metric s hs.le) (hc.matter s hs.le))
    (hc.terminal g h)
  refine ⟨hc.flux_integrable ht,?_⟩
  rw [weighted_average_iff O]
  have hi := Avg.of_int (D.intercept_integrable O)
  have hp := Avg.of_int (hc.measured_regular.integrable (t := 0) le_rfl)
  refine ((hi.add hp).add hC.2).congr (fun x => ?_) ?_
  · rw [D.flat_scaled O S T]
    simp only [D.measured_eq O S,mul_zero,add_zero,energyDensity]
  rw [meanIntercept,mean]
  ring

end Gauge.Cross

namespace SkyFamily
open Luminosity

structure Differentiated (X : Fields) : Prop extends Orders X where
  connection : ∀ i, ScaledOrder 1 1 (X.w i).val
  pressure : ScaledOrder 0 1 X.z.val

variable {X : Fields} {p : Ex} {a : ℝ}

lemma Differentiated.bounds (h : Differentiated X) (Y : Smooth.Orders X)
    (g : X.Solves p a) : Bounds (Y.expansion g) := by
  refine ⟨?_,?_,h.pressure,h.toOrders.kappa.lower.lower.lower⟩
  · have hm : ScaledOrder 1 2 (fun z => fun i j => perturb X i j z) :=
      ScaledOrder.pi fun i => ScaledOrder.pi fun j => (h.metric i j).lower.lower.lower
    exact hm.linear Smooth.matrix
  exact ScaledOrder.pi h.connection

end SkyFamily

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
