module

public import NullPenrose.Characteristic.ReducedJets

/-!
# Gauges differentiated using only pointwise C² regularity
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

abbrev ddA (a : Coord → Coord) (p : Coord) (x : Index) : Mat := pdM (pdA a) p x

def waveSecond (I : Mat) (ddG : Index → Index → Mat) (x i : Index) :=
  ∑ k, ∑ l, I k l * (ddG x k l i - ddG x i k l / 2)

def lorenzSecond (I : Mat) (dd : Index → Mat) (x : Index) :=
  ∑ k, ∑ l, I k l * dd x k l

variable (B : GaugeData) {p : Coord} {g : Coord → Mat} {a : Coord → Coord}

lemma Dg_pd (hg : Gauge.Ctwo g p) (x k l i : Index) :
    Directional p x (fun z => B.Dg z (g z) (pdM g z) k l i)
      ((metricJet g p).second x k l i + B.connectionG p (g p) (pdM g p) x k l i) := by
  have hd (a b c : Index) := Directional.of_smooth (p := p) (B.hD a b c) x
  have he (a b : Index) := Directional.first (hg a b) x
  rw [connectionG, ← sub_eq_add_neg]
  exact (Directional.second (hg l i) x k).sub (Directional.sum (fun m =>
    ((hd m k l).mul (he m i)).add ((hd m k i).mul (he l m))))

lemma Da_pd (ha : ContDiffAt ℝ 2 a p) (x k l : Index) :
    Directional p x (fun z => B.Da z (a z) (pdA a z) k l)
      (ddA a p x k l + B.connectionA p (a p) (pdA a p) x k l) := by
  have hd (r : Index) := Directional.of_smooth (p := p) (B.hD r k l) x
  have he (r : Index) := contDiffAt_pi.mp ha r
  rw [connectionA, ← sub_eq_add_neg]
  exact (Directional.second (he l) x k).sub (Directional.sum (fun m =>
    (hd m).mul (Directional.first (he m) x)))

/-- Separate the two derivatives falling on the unknown metric from the
terms containing a derivative of the gauge source or background connection. -/
lemma differentiating_wave (hg : Gauge.Ctwo g p) (hu : IsUnit (g p)) (x i : Index) :
    pd x (fun z => B.C g z i) p =
      B.waveFirst p (g p) (g p)⁻¹ (pdM g p) x i +
      waveSecond (g p)⁻¹ (metricJet g p).second x i := by
  have hd (k l : Index) := (inverse_pd hg hu x k l).mul
    ((B.Dg_pd hg x k l i).sub ((B.Dg_pd hg x i k l).div_const 2))
  have hh := Directional.of_smooth (p := p) (contDiff_pi.mp B.hh i) x
  have he := ((Directional.sum fun k => Directional.sum (hd k)).sub hh).pd_eq
  unfold C waveGauge
  rw [he, waveFirst, waveSecond, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma differentiating_lorenz (hg : Gauge.Ctwo g p) (ha : ContDiffAt ℝ 2 a p)
    (hu : IsUnit (g p)) (x : Index) :
    pd x (B.Υ g a) p =
      B.lorenzFirst p (g p)⁻¹ (a p) (pdM g p) (pdA a p) x +
      lorenzSecond (g p)⁻¹ (ddA a p) x := by
  have hd (k l : Index) := (inverse_pd hg hu x k l).mul (B.Da_pd ha x k l)
  have hh := Directional.of_smooth (p := p) B.hψ x
  have he := ((Directional.sum fun k => Directional.sum (hd k)).sub hh).pd_eq
  unfold Υ lorenzGauge
  rw [he, lorenzFirst, lorenzSecond, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

lemma differentiating_cov (hg : Gauge.Ctwo g p) (hu : IsUnit (g p)) (x i : Index) :
    covDeriv g (B.C g) p x i =
      B.covFirst p (g p) (g p)⁻¹ (pdM g p) x i +
      waveSecond (g p)⁻¹ (metricJet g p).second x i := by
  rw [covDeriv, B.differentiating_wave hg hu, covFirst, sub_add_eq_add_sub]
  rfl

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
