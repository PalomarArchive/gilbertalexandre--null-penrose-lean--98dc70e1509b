module

public import NullPenrose.Restart.CornerStereoAxes
public import NullPenrose.Characteristic.LegGauge

/-!
# Angular contraction of the product covariant derivative

On a null block the full trace decomposes into the angular trace and
two null components. The latter are fixed by angular coordinate changes,
giving the naturality of both angular expressions in (E3).
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


open GaugeData.Leg
open Finset

variable {u v : Index} {g g' : Spacetime → Mat} {a a' : Spacetime → Spacetime}

variable {G G' : Mat}

theorem pull_dual {J : Mat} (hj : IsUnit J) (he : G = Rechart.pull J G') :
    J * G⁻¹ * Jᵀ = G'⁻¹ := by
  rw [he,Rechart.pull,Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hj),Matrix.one_mul,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ _]
  · simp
  · simpa using (Matrix.isUnit_iff_isUnit_det J).mp hj

theorem full_trace (G A : Mat) :
    (∑ i, ∑ j, G⁻¹ i j * A i j) = Matrix.trace (G⁻¹ * Aᵀ) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]

theorem pull_trace {J : Mat} (hj : IsUnit J) (he : G = Rechart.pull J G') (A : Mat) :
    (∑ i, ∑ j, G⁻¹ i j * Rechart.pull J A i j) = ∑ i, ∑ j, G'⁻¹ i j * A i j := by
  rw [full_trace,full_trace,Rechart.pull,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc,pull_dual hj he]

theorem Axes.trace (hx : Axes u v) (h : p ∈ domain i j)
    (hg : NullBlock u v G) (hg' : NullBlock u v G')
    (he : G = Rechart.pull (jacMat (Φ i j) p) G') (A : Mat) :
    angularTrace u v G (Rechart.pull (jacMat (Φ i j) p) A) = angularTrace u v G' A := by
  have ht := pull_trace (jac_unit h) he A
  rw [hg.contract (Rechart.pull (jacMat (Φ i j) p) A),hg'.contract A,hx.pull_both h,hx.flip.pull_both h] at ht
  exact add_left_cancel ht

theorem Axes.contract_last (hx : Axes u v) (h : p ∈ domain i j)
    (hg : NullBlock u v G) (hg' : NullBlock u v G')
    (he : G = Rechart.pull (jacMat (Φ i j) p) G')
    {T T' : Index → Mat} (ht : Rechart.Third (jacMat (Φ i j) p) T T') (r : Index) :
    angularTrace u v G (T r) =
      ∑ l, jacMat (Φ i j) p l r * angularTrace u v G' (T' l) := by
  rw [ht r,hx.trace h hg hg' he]
  simp only [angularTrace,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Axes.contract_first (hx : Axes u v) (h : p ∈ domain i j)
    (hg : NullBlock u v G) (hg' : NullBlock u v G')
    (he : G = Rechart.pull (jacMat (Φ i j) p) G')
    {T T' : Index → Mat} (ht : Rechart.Third (jacMat (Φ i j) p) T T') (r : Index) :
    angularTrace u v G (fun a b => T a b r) =
      ∑ l, jacMat (Φ i j) p l r * angularTrace u v G' (fun a b => T' a b l) :=
  hx.contract_last h hg hg' he ht.rotate r

theorem Axes.angular_gauge (hx : Axes u v) (h : p ∈ domain i j)
    (hg : NullBlock u v (g p)) (hg' : NullBlock u v (g' (Φ i j p)))
    (hd : Gauge.C1 g p) (hd' : Gauge.C1 g' (Φ i j p))
    (he : g =ᶠ[𝓝 p] pullMetric (Φ i j) g')
    {B B' : GaugeData} (hB : B.D p = RadialChart.christoffel background p)
    (hB' : B'.D (Φ i j p) = RadialChart.christoffel background (Φ i j p)) (r : Index) :
    angularGauge u v B p (g p) (pdM g p) r =
      ∑ l, jacMat (Φ i j) p l r *
        angularGauge u v B' (Φ i j p) (g' (Φ i j p)) (pdM g' (Φ i j p)) l := by
  have ht : Rechart.Third (jacMat (Φ i j) p) (fun k => Gauge.D background g k p)
      (fun k => Gauge.D background g' k (Φ i j p)) := (change h).D_pull hd' he
  have hp : g p = Rechart.pull (jacMat (Φ i j) p) (g' (Φ i j p)) := he.self_of_nhds
  simp only [angularGauge,Rechart.Dg_eq (change h).source hB hd,
    Rechart.Dg_eq (change h).target hB' hd',trace_sub]
  simp only [angularTrace,mul_sub,← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div]
  exact congrArg₂ (· - ·) (hx.contract_first h hg hg' hp ht r)
    (congrArg (· / 2) (hx.contract_last h hg hg' hp ht r))

theorem Axes.angular_divergence (hx : Axes u v) (h : p ∈ domain i j)
    (hg : NullBlock u v G) (hg' : NullBlock u v G')
    (he : G = Rechart.pull (jacMat (Φ i j) p) G')
    (ha : ∀ k, DifferentiableAt ℝ (fun z => a z k) p)
    (ha' : ∀ k, DifferentiableAt ℝ (fun z => a' z k) (Φ i j p))
    (hae : a =ᶠ[𝓝 p] Rechart.pullOne (Φ i j) a')
    {B B' : GaugeData} (hB : B.D p = RadialChart.christoffel background p)
    (hB' : B'.D (Φ i j p) = RadialChart.christoffel background (Φ i j p)) :
    angularDivergence u v B p G (a p) (pdA a p) =
      angularDivergence u v B' (Φ i j p) G' (a' (Φ i j p)) (pdA a' (Φ i j p)) := by
  have h₁ : B.Da p (a p) (pdA a p) = Gauge.G background a p :=
    funext fun r => funext fun s => Rechart.Da_eq (change h).source hB ha r s
  have h₂ : B'.Da (Φ i j p) (a' (Φ i j p)) (pdA a' (Φ i j p)) =
      Gauge.G background a' (Φ i j p) :=
    funext fun r => funext fun s => Rechart.Da_eq (change h).target hB' ha' r s
  rw [angularDivergence,angularDivergence,h₁,h₂,(change h).G_pull ha' hae]
  exact hx.trace h hg hg' he _

end NullPenrose.Characteristic.Goursat.Chart.Stereo
