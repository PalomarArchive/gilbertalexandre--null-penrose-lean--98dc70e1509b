module

public import NullPenrose.Uniformization.BondiFalloffCurvature
public import NullPenrose.Uniformization.BondiFalloffDivergence
public import NullPenrose.Uniformization.BondiAffineIntegral

/-!
# Convergence of the pressure aspect from the constraints

The first curvature coefficient and the first divergence coefficient
are the only possible source of logarithmic drift. The assumed
boundedness excludes that drift and leaves an integrable radial
derivative. Joint convergence and compactness give a continuous mass
aspect and uniform convergence to it.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine

open MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient
open scoped ContDiff ENNReal

namespace Falloff

variable {X : Fields} {p : Ex} {a : ℝ} (P : Falloff X)

def drift (x : Sph) :=
  Sobolev.roundDiv (fun i y => P.W y i) x - P.gaussFirst (pt x)

variable (s : X.Solves p a)
include P s

lemma pressure_derivative (x : Sph) :
    Quarter (fun r => r * X.z.dot.atPoint r x - P.drift x) := by
  have hk := P.differentiated.toOrders.kappa
  have hw : Quarter (fun r => r * X.square X.w r x) :=
    Quarter.of_power (P.square_order.radius.value.along (pt x))
  have ht : Quarter (fun r => r * (r * X.kappa r (pt x))) :=
    Quarter.of_power (hk.radius.radius.value.along (pt x))
  have he : Quarter (fun r => r * (r * (r * X.e.atPoint r x))) :=
    Quarter.of_power (P.incoming.radius.radius.radius.along (pt x))
  have hz : Quarter (fun r => r * (X.kappa r (pt x) * X.z.atPoint r x)) :=
    Quarter.of_power (((hk.lower.lower.lower.mul P.pressure).weaken
      (by norm_num : 2 ≤ 3+0)).radius.value.along (pt x))
  refine (((((P.div_limit s x).sub (Quarter.of_power (P.curvature x))).add hw).add ht).add he
    |>.sub hz).congr ?_
  filter_upwards [eventually_gt_atTop a] with r hr
  have hh := s.luminosity r hr x
  unfold drift
  rw [eq_sub_of_add_eq hh]
  ring

lemma pressure_limit (x : Sph) :
    P.drift x = 0 ∧ ∃ b, Tendsto (fun r => X.z.atPoint r x) atTop (𝓝 b) := by
  have hg : Continuous (fun r => X.z.dot.atPoint r x) :=
    X.z.dot.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact (P.pressure_derivative s x).bounded_primitive hg (fun r => X.z.point_deriv r x)
    (P.pressure.value.along (pt x))

lemma pressure_integrable (x : Sph) (R : ℝ) :
    IntegrableOn (fun r => X.z.dot.atPoint r x) (Ioi R) := by
  have hd := P.pressure_derivative s x
  rw [(P.pressure_limit s x).1] at hd
  have hg : Continuous (fun r => X.z.dot.atPoint r x) :=
    X.z.dot.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨T,_,ht⟩ := hd.integrable hg
  simp only [zero_div,sub_zero] at ht
  have hi := (hg.integrableOn_Icc (a := R) (b := T)).union ht
  exact hi.mono_set (fun r hr => (le_or_gt r T).imp (fun h => ⟨le_of_lt hr,h⟩) id)

theorem convergence :
    ∃ m : C(Sph,ℝ), Tendsto X.z.continuousMap atTop (𝓝 ((2:ℝ) • m)) := by
  choose f hf using fun x => (P.pressure_limit s x).2
  have hj (x : Sph) : Tendsto (fun z : ℝ × Sph => X.z.atPoint z.1 z.2)
      (Gauge.atSky x) (𝓝 (f x)) :=
    (P.pressure.joint (x := pt x) (hf x)).comp (Gauge.skyEnd_pt x)
  let F : C(Sph,ℝ) := ⟨f,Gauge.continuous_of_joint hj⟩
  refine ⟨(2:ℝ)⁻¹ • F,?_⟩
  rw [smul_inv_smul₀ (two_ne_zero' ℝ)]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mpr (Gauge.uniform_of_joint hj)

def mass (s : X.Solves p a) := (P.convergence s).choose

lemma mass_limit : Tendsto X.z.continuousMap atTop (𝓝 ((2:ℝ) • P.mass s)) :=
  (P.convergence s).choose_spec

def orders (s : X.Solves p a) : Smooth.Orders X where
  H := P.leading
  W := P.W
  m := P.mass s
  smooth := fun _ => P.regular.differentiable (by norm_num) _
  metric := P.metric_limit
  angular := fun x u _ => P.angular x u
  radial := P.radial
  connection_order := P.connection_order s
  mixed := P.mixed s
  pressure := P.mass_limit s
  matter_out := fun x => P.outgoing.value.along (pt x)
  matter_in := fun x => P.incoming.along (pt x)

end Falloff

end NullPenrose.Uniformization.Bondi.Rest.Affine
end
