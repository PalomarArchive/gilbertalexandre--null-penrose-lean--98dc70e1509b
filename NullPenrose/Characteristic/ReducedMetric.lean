module

public import NullPenrose.Characteristic.ReducedDerivatives

/-!
# Cancellation in the principal part of the metric equation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

/-- Coordinate wave operator written against the two-jet. -/
def boxMetric (I : Mat) (H : Index → Index → Mat) (i j : Index) :=
  ∑ k, ∑ l, I k l * H k l i j

def ricciSecond (I : Mat) (H : Index → Index → Mat) (i j : Index) :=
  (∑ k, gamma I (H k) k i j) - ∑ k, gamma I (H j) k k i

theorem ricci_split (J : MetricJet) (i j : Index) :
    J.Ricci i j = ricciFirst J.value⁻¹ J.first i j + ricciSecond J.value⁻¹ J.second i j := by
  have hd (d k i j : Index) : J.gammaDiff d k i j =
      gamma (dInv J.value⁻¹ J.first d) J.first k i j + gamma J.value⁻¹ (J.second d) k i j := by
    simp only [MetricJet.gammaDiff, Matrix.of_apply, Finset.sum_add_distrib, add_div]
    rfl
  simp only [MetricJet.Ricci, Matrix.add_apply, MetricJet.principal, Matrix.of_apply, hd,
    Finset.sum_add_distrib]
  rw [ricciFirst, ricciSecond]
  change _ - _ + quadratic (gamma J.value⁻¹ J.first) i j = _
  ring

lemma gamma_trace {I : Mat} (hs : I.IsSymm) (H : Index → Mat) (i : Index) :
    (∑ k, gamma I H k k i) = ∑ k, ∑ l, I k l * H i k l / 2 := by
  have swap (f : Index → Index → ℝ) :
      (∑ k, ∑ l, I k l * f l k / 2) = ∑ k, ∑ l, I k l * f k l / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by rw [hs.apply k l]
  simp only [gamma, Matrix.of_apply, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sub_div, add_div, Finset.sum_div]
  have hs₁ := swap (fun k l => H k l i)
  have hs₂ := swap (fun k l => H i k l)
  rw [← hs₁, hs₂]
  ring

/-- The inverse-metric symmetry and the interchange of coordinate derivatives
are precisely what cancels the mixed terms. -/
lemma principal_cancel {I : Mat} (hs : I.IsSymm) {H : Index → Index → Mat}
    (hc : ∀ i j, H i j = H j i) (i j : Index) :
    2 * ricciSecond I H i j - waveSecond I H i j - waveSecond I H j i =
      -boxMetric I H i j := by
  rw [ricciSecond, gamma_trace hs, waveSecond, waveSecond, boxMetric]
  simp only [gamma, Matrix.of_apply, Finset.sum_div, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hc k i, hc k j, hc j i]
  ring

lemma second_commute {g : Coord → Mat} {p : Coord} (hg : Gauge.Ctwo g p) (i j : Index) :
    (metricJet g p).second i j = (metricJet g p).second j i := by
  ext k l
  exact Directional.commute (hg k l) i j

theorem einstein_iff (B : GaugeData) (ν : ℝ) {g : Coord → Mat} (a : Coord → Coord)
    {p : Coord} (hg : Gauge.Ctwo g p) (hu : IsUnit (g p)) (hs : (g p).IsSymm) (i j : Index) :
    ricci g p i j = -(3*ν) * g p i j + stress (g p) (exterior a p) i j +
      (covDeriv g (B.C g) p i j + covDeriv g (B.C g) p j i) / 2 ↔
    ∑ x, ∑ y, (g p)⁻¹ x y * pd x (pd y (fun z => g z i j)) p =
      B.rhsG ν p (g p) (g p)⁻¹ (a p) (pdM g p) (pdA a p) i j := by
  rw [ricci_jet hg hu, ricci_split, B.differentiating_cov hg hu, B.differentiating_cov hg hu,
    rhsG, exterior_eq]
  change ricciFirst (g p)⁻¹ (pdM g p) i j + ricciSecond (g p)⁻¹ (metricJet g p).second i j =
    -(3*ν) * g p i j + stressFirst (g p) (g p)⁻¹ (pdA a p - (pdA a p)ᵀ) i j + _ ↔
      boxMetric (g p)⁻¹ (metricJet g p).second i j = _
  have h := principal_cancel hs.inv (second_commute hg) i j
  constructor <;> intro he <;> linarith only [he,h]

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
