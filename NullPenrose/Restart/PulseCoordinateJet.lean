module

public import NullPenrose.Restart.RadialMaxwell
public import NullPenrose.Restart.PulseTransport

/-!
# Coordinate jets for the complete spacetime equations
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

abbrev Coord := RadialChart.Point

/-- A two-jet of covariant metric components. -/
structure MetricJet where
  value : Mat
  first : Index → Mat
  second : Index → Index → Mat

def pdM (g : Coord → Mat) (p : Coord) (i : Index) : Mat :=
  Matrix.of fun j k => pd i (fun z => g z j k) p

def metricJet (g : Coord → Mat) (p : Coord) : MetricJet where
  value := g p
  first := pdM g p
  second i j := pdM (fun z => pdM g z j) p i

def matrixSmooth (g : Coord → Mat) : Prop :=
  ∀ i j, ContDiff ℝ ∞ (fun z => g z i j)

section

variable {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f)
include hf

theorem pd_spec (p : Coord) (i : Index) :
    HasDerivAt (fun t => f (update p i t)) (pd i f p) (p i) :=
  (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    (hasDerivAt_update p i (p i))).differentiableAt).hasDerivAt

theorem pd_formula (p : Coord) (i : Index) :
    pd i f p = fderiv ℝ f p (Pi.single i 1) := by
  have h := (pd_spec hf p i).unique
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_update p i (p i)))
  simpa only [update_eq_self] using h

theorem pd_smooth (i : Index) : ContDiff ℝ ∞ (pd i f) := by
  rw [show pd i f = fun p => fderiv ℝ f p (Pi.single i 1) from
    funext (fun p => pd_formula hf p i)]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

end

theorem pdM_smooth {g : Coord → Mat} (h : matrixSmooth g) (i : Index) :
    matrixSmooth (fun p => pdM g p i) :=
  fun j k => pd_smooth (h j k) i

open scoped Matrix.Norms.Operator

theorem pdM_spec {g : Coord → Mat} (hg : matrixSmooth g) (p : Coord) (i : Index) :
    HasDerivAt (fun t => g (update p i t)) (pdM g p i) (p i) := by
  refine hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => ?_
  exact pd_spec (hg j k) p i

theorem inv_diff {g : Coord → Mat} (hg : matrixSmooth g) {p : Coord}
    (h : IsUnit (g p)) (i : Index) :
    HasDerivAt (fun t => (g (update p i t))⁻¹)
      (-((g p)⁻¹ * pdM g p i * (g p)⁻¹)) (p i) := by
  have hi : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ Mat (Ring.inverse (g p)) (Ring.inverse (g p))))
      (g p) := by
    obtain ⟨u,hu⟩ := h
    rw [← hu,Ring.inverse_unit]
    exact hasFDerivAt_ringInverse u
  have hj := hi
  rw [← update_eq_self i p] at hj
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  simpa only [update_eq_self,Function.comp_def] using! hj.comp_hasDerivAt _ (pdM_spec hg p i)


namespace MetricJet

variable (J : MetricJet)

def gamma (k : Index) : Mat := Matrix.of fun i j =>
  (∑ l, J.value⁻¹ k l *
    (J.first i l j + J.first j l i - J.first l i j)) / 2

def variation (d : Index) := -(J.value⁻¹ * J.first d * J.value⁻¹)

def gammaDiff (d k : Index) : Mat := Matrix.of fun i j =>
  (∑ l, (J.variation d k l * (J.first i l j + J.first j l i - J.first l i j) +
    J.value⁻¹ k l * (J.second d i l j + J.second d j l i - J.second d l i j))) / 2

def principal : Mat := Matrix.of fun i j =>
  (∑ k, J.gammaDiff k k i j) - ∑ k, J.gammaDiff j k k i

def Ricci : Mat := J.principal + quadratic J.gamma

end MetricJet

theorem jet_gamma (g : Coord → Mat) (p : Coord) :
    (metricJet g p).gamma = christoffel g p := rfl

theorem gamma_diff {g : Coord → Mat} (hg : matrixSmooth g) {p : Coord} (h : IsUnit (g p))
    (d k i j : Index) :
    HasDerivAt (fun t => christoffel g (update p d t) k i j)
      ((metricJet g p).gammaDiff d k i j) (p d) := by
  have hi (l : Index) := hasDerivAt_pi.mp (hasDerivAt_pi.mp (inv_diff hg h d) k) l
  have hh (a b c : Index) := pd_spec (pd_smooth (hg b c) a) p d
  have ht (l : Index) := (hi l).fun_mul
    (((hh i l j).fun_add (hh j l i)).fun_sub (hh l i j))
  have he := (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => ht l)).div_const 2
  simp only [update_eq_self] at he
  exact he

theorem jet_ricci {g : Coord → Mat} (hg : matrixSmooth g) {p : Coord} (h : IsUnit (g p)) :
    ricci g p = (metricJet g p).Ricci := by
  have hd : RadialChart.divergence (christoffel g) p - gradient (christoffel g) p =
      (metricJet g p).principal := by
    ext i j
    have h₁ (k : Index) := (gamma_diff hg h k k i j).deriv
    have h₂ := (HasDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => gamma_diff hg h j k k i)).deriv
    simp only [RadialChart.divergence,RadialChart.gradient,RadialChart.contraction,pd,Matrix.sub_apply,
      Matrix.of_apply,h₁,h₂,MetricJet.principal]
  rw [ricci,hd,MetricJet.Ricci,jet_gamma]


/-- Electric Maxwell current as a covector, using the metric connection. -/
def current4 (g F : Coord → Mat) (p : Coord) : Coord := fun j =>
  ∑ a, ∑ b, (g p)⁻¹ a b * (pd a (fun z => F z b j) p -
    ∑ m, (christoffel g p m a b * F p m j + christoffel g p m a j * F p b m))

def MetricJet.current (J : MetricJet) (F : Mat) (dF : Index → Mat) : Coord := fun j =>
  ∑ a, ∑ b, J.value⁻¹ a b * (dF a b j -
    ∑ m, (J.gamma m a b * F m j + J.gamma m a j * F b m))

theorem jet_current (g F : Coord → Mat) (p : Coord) :
    current4 g F p = (metricJet g p).current (F p) (pdM F p) := rfl

/-- Closure at a point of the full four-dimensional field. -/
def ClosedAt (F : Coord → Mat) (p : Coord) : Prop :=
  ∀ i j k, pd i (fun z => F z j k) p + pd j (fun z => F z k i) p +
    pd k (fun z => F z i j) p = 0

/-- The complete source-free equations at one point of spacetime. -/
structure EinsteinMaxwellAt (g F : Coord → Mat) (ν : ℝ) (p : Coord) : Prop where
  nonsingular : IsUnit (g p)
  symmetric : (g p)ᵀ = g p
  alternating : (F p)ᵀ = -F p
  magnetic : ClosedAt F p
  electric : current4 g F p = 0
  einstein : RadialChart.einstein g ν p = stress (g p) (F p)

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
