module

public import NullPenrose.Uniformization.BondiSpacetimeConverse
public import NullPenrose.Uniformization.BondiCoulombReading

/-!
# The static dyonic family in luminosity gauge

Construct the metric and profiles for arbitrary mass and signed
charge. Smooth extensions inside the working collar keep derivatives
and asymptotic comparisons on their stated domains.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff

namespace Sachs
namespace Coulomb

open Real Rest Rest.Affine


structure Model where
  m : ℝ
  Q : ℝ
  a : ℝ
  positive : 0 < a

namespace Model

variable (D : Model)

def radius := Metric.Canonical.keep (D.a/2) D.a

lemma radius_smooth : ContDiff ℝ ∞ D.radius := Metric.Canonical.keep_smooth _ _

lemma radius_pos (r : ℝ) : 0 < D.radius r :=
  (half_pos D.positive).trans (Metric.Canonical.keep_gt (half_lt_self D.positive) r)

lemma radius_eq {r : ℝ} (hr : D.a ≤ r) : D.radius r = r :=
  Metric.Canonical.keep_eq (half_lt_self D.positive) hr

def pressure (r : ℝ) := -1/D.radius r + (2*D.m-D.Q^2/D.radius r)/D.radius r^2
def energy (r : ℝ) := D.Q^2 / D.radius r^4
def V (r : ℝ) := r - 2*D.m + D.Q^2/D.radius r

lemma pressure_smooth : ContDiff ℝ ∞ D.pressure :=
  (contDiff_const.div D.radius_smooth (fun r => (D.radius_pos r).ne')).add
    ((contDiff_const.sub (contDiff_const.div D.radius_smooth fun r => (D.radius_pos r).ne')).div
      (D.radius_smooth.pow 2) fun r => pow_ne_zero 2 (D.radius_pos r).ne')

lemma energy_smooth : ContDiff ℝ ∞ D.energy :=
  contDiff_const.div (D.radius_smooth.pow 4) fun r => pow_ne_zero 4 (D.radius_pos r).ne'

lemma V_smooth : ContDiff ℝ ∞ D.V :=
  (contDiff_id.sub contDiff_const).add
    (contDiff_const.div D.radius_smooth fun r => (D.radius_pos r).ne')


def metric : Metric where
  h i j := ⟨fun z => Ambient.sphere i j z.2.2,by unfold Ambient.sphere; fun_prop⟩
  Q := ⟨fun _ => 1,contDiff_const⟩
  U _ := ⟨fun _ => 0,contDiff_const⟩
  V := ⟨fun z => D.V z.1,D.V_smooth.comp contDiff_fst⟩

def zero : Coeff := ⟨fun _ => 0,contDiff_const⟩

def fields : Fields where
  g := D.metric.slice
  w _ := zero
  pressure := ⟨fun z => D.pressure z.1,D.pressure_smooth.comp contDiff_fst⟩
  j := zero
  e := ⟨fun z => D.energy z.1,D.energy_smooth.comp contDiff_fst⟩
  J _ := zero

lemma z_eq {r : ℝ} (hr : D.a ≤ r) (x : V3) :
    D.fields.z.val (r,x) = 2*D.m - D.Q^2/r := by
  change r^2 * D.pressure r + r = _
  rw [pressure,D.radius_eq hr]
  have ht := D.positive.trans_le hr
  field_simp
  ring


lemma constant_zero {n : ℕ} : Compact.Profile n (fun _ => (0:ℝ)) (fun _ => 0) :=
  ⟨contDiff_const,contDiff_const,Eventually.of_forall fun _ _ => (smul_zero _).symm⟩

lemma perturb (i j : Idx) : SkyFamily.perturb D.fields i j = fun _ => 0 :=
  funext fun _ => sub_self _

def profiles : Compact.Profiles D.fields where
  H _ _ _ := 0
  W _ _ := 0
  M z := 2*D.m - D.Q^2*z.1
  j _ := 0
  e _ := D.Q^2
  metric i j := by rw [D.perturb]; exact constant_zero
  connection _ := constant_zero
  pressure := by
    refine ⟨D.fields.z.smooth,by fun_prop,?_⟩
    filter_upwards [eventually_ge_atTop D.a] with r hr x
    rw [D.z_eq hr,pow_zero,one_smul,div_eq_mul_inv]
  outgoing := constant_zero
  incoming := by
    refine ⟨D.fields.e.smooth,contDiff_const,?_⟩
    filter_upwards [eventually_ge_atTop D.a] with r hr x
    change D.energy r = (r⁻¹)^4 • D.Q^2
    rw [energy,D.radius_eq hr,smul_eq_mul,inv_pow,div_eq_mul_inv,mul_comm]

lemma hForm (z : Event) (u v : V3) :
    D.metric.hForm z u v = u ⬝ᵥ v - (z.2.2 ⬝ᵥ u)*(z.2.2 ⬝ᵥ v) := by
  simp [Metric.hForm,metric,Ambient.sphere,dotProduct,Fin.sum_univ_three]
  ring

lemma valid {z : Event} (hr : 0 < z.1) (hx : z.2.2 ⬝ᵥ z.2.2 = 1) : D.metric.Valid z := by
  refine ⟨hr,one_pos,show z.2.2 ⬝ᵥ (0:V3) = 0 from dotProduct_zero _,?_,?_,?_,?_⟩
  · intro i j
    change Ambient.sphere i j _ = Ambient.sphere j i _
    simp only [Ambient.sphere,eq_comm (a := j) (b := i),mul_comm (z.2.2 j)]
  · intro j
    unfold dotProduct at hx
    simp only [metric,Ambient.sphere,mul_sub,Finset.sum_sub_distrib,
      ←mul_assoc,←Finset.sum_mul,hx]
    simp
  · simp [metric,Ambient.sphere,Fin.sum_univ_three]
    simp only [dotProduct,Fin.sum_univ_three] at hx
    linear_combination -4*hx
  intro v hv hn
  rw [D.hForm,hv,zero_mul,sub_zero]
  exact lt_of_le_of_ne (dot_self_nonneg' _) (Ne.symm (fun he => hn (dotProduct_self_eq_zero.mp he)))

lemma regular : D.metric.Regular D.a := by
  refine ⟨D.positive,fun r hr x => ?_⟩
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (D.positive.trans hr))] with z hz
  exact D.valid hz

/-- In area radius and retarded time the metric has the usual static coefficients. -/
theorem metric_eq {z : Event} (hr : D.a ≤ z.1) (u v : Event) (ht : z.2.2 ⬝ᵥ u.2.2 = 0) :
    D.metric.g z u v =
      -(1-2*D.m/z.1 + D.Q^2/z.1^2)*u.2.1*v.2.1 - u.1*v.2.1 - u.2.1*v.1 +
        z.1^2*(u.2.2 ⬝ᵥ v.2.2) := by
  have he (w : Event) : D.metric.screenPart z w = w.2.2 := by
    rw [Metric.screenPart,show D.metric.shift z = 0 from rfl,smul_zero,sub_zero]
  rw [Metric.g,he,he,D.hForm,ht,zero_mul,sub_zero]
  change -1 * (D.V z.1 / z.1 * _ * _ + _ + _) + _ = _
  rw [V,D.radius_eq hr]
  have hp := D.positive.trans_le hr
  field_simp
  ring

end Model

end Coulomb
end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
