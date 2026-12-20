module

public import NullPenrose.Uniformization.SachsLowered

/-!
# The induced connection on the null hypersurface

Upper components are obtained by raising the actual lower
Christoffel symbols in the null pair and the inverse screen metric.
The coefficients describe covariant derivatives of all four frame
directions along the generator and along the projected coordinate
fields.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


namespace Sachs


namespace Metric


abbrev Dir := Option Idx

def dir (x : Sph) : Dir → Event
  | none => ell
  | some i => screen x i

variable (M : Metric)

def qInv (r : ℝ) (x : Sph) (i j : Idx) := co M.slice r x i j / r ^ 2

def liftForm (r : ℝ) (x : Sph) (u : V3) : V3 := fun l =>
  ∑ k, M.qInv r x l k * u k

/-- Coefficients in the order generator, inward normal and angular part. -/
def move (A : Dir) (B : Label) (r : ℝ) (x : Sph) : Event :=
  let L := M.lowered (point r x) (dir x A) B
  (-L .inward,-L .out,M.liftForm r x (fun k => L (.axis k)))

def B (r : ℝ) (x : Sph) (i : Idx) := M.liftForm r x (M.outgoing r x i)

def C (r : ℝ) (x : Sph) (i : Idx) := M.liftForm r x (M.second r x i)

def W (r : ℝ) (x : Sph) := M.liftForm r x (M.connection r x)

def Γ (r : ℝ) (x : Sph) (i j : Idx) : V3 := fun l =>
  gamma (M.slice.atRadius r - sphere) l i j (pt x)

def L (r : ℝ) (x : Sph) (i j : Idx) :=
  M.Γ r x i j - pt x j • project (pt x) (basis i)

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma lift_tangent (x : Sph) (v : V3) : pt x ⬝ᵥ M.liftForm r x v = 0 := by
  simp only [dotProduct,liftForm,qInv,Finset.mul_sum,← mul_assoc,← mul_div_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← Finset.sum_div,h.metric.co_normal hr,zero_div,zero_mul,
    Finset.sum_const_zero]

lemma Γ_lower (x : Sph) (i j l : Idx) :
    ∑ k, co M.slice r x l k *
      Ambient.lower (M.slice.atRadius r-sphere) k i j (pt x) = M.Γ r x i j l := by
  let s := Sobolev.scale exponent
  have ht := lower_normal_first (classical_sobolev exponent)
    ((M.slice.sky_extends exponent r).sub extends_sphere)
    (perturbation (h.metric.covariant hr exponent)) x i j
  simp only [Γ,gamma,RegularMetric.inverse_eq,add_mul,Finset.sum_add_distrib,mul_assoc,
    ← Finset.mul_sum,ht,mul_zero,add_zero]

lemma Γ_tangent (x : Sph) (i j : Idx) : pt x ⬝ᵥ M.Γ r x i j = 0 := by
  let s := Sobolev.scale exponent
  exact gamma_normal_first (classical_sobolev exponent)
    ((M.slice.sky_extends exponent r).sub extends_sphere)
    (perturbation (h.metric.covariant hr exponent)) x i j

lemma Γ_symm (x : Sph) (i j : Idx) : M.Γ r x i j = M.Γ r x j i := by
  let s := Sobolev.scale exponent
  exact funext fun l => gamma_symm (classical_sobolev exponent)
    ((M.slice.sky_extends exponent r).sub extends_sphere)
    (perturbation (h.metric.covariant hr exponent)) x l i j

lemma L_tangent (x : Sph) (i j : Idx) : pt x ⬝ᵥ M.L r x i j = 0 := by
  rw [L,dotProduct_sub,h.Γ_tangent hr,dotProduct_smul,project_tan,smul_zero,sub_zero]

lemma lift_angular (x : Sph) (i j : Idx) :
    M.liftForm r x (fun k => M.lowered (point r x) (screen x i) (.axis j) (.axis k)) =
      M.L r x i j := by
  have hpos := h.start.trans hr
  have he (a b c d : ℝ) : a / r ^ 2 * (r ^ 2 * b - c * (r ^ 2 * d)) =
      a * b - c * (a * d) := by field_simp
  funext l
  have hs : sphere i l (pt x) = project (pt x) (basis i) l := by
    rw [project_apply,Sobolev.ContinuousGradient.coordinate_dot]
    simp [sphere,basis,Pi.single_apply,eq_comm]
  simp only [liftForm,qInv,h.lowered_angular hr,he,Finset.sum_sub_distrib,
    ← Finset.mul_sum,h.Γ_lower hr,h.metric.co_metric hr,hs,L,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

lemma move_ee (x : Sph) :
    M.move none .out r x = (M.nonaffinity r x,0,0) := by
  simp only [move,dir,lowered_kappa,h.lowered_oo hr (ell_tangent r x),
    h.lowered_acceleration hr,neg_neg,neg_zero]
  congr 2
  funext i
  simp [liftForm]

lemma move_ie (x : Sph) (i : Idx) :
    M.move (some i) .out r x = (M.connection r x i,0,M.B r x i) := by
  simp only [move,dir,lowered_w,h.lowered_oo hr (screen_tangent r x i),
    h.lowered_outgoing hr,neg_neg,neg_zero,B]

lemma move_ei (x : Sph) (i : Idx) :
    M.move none (.axis i) r x = (M.connection r x i,0,M.B r x i) := by
  rw [← h.move_ie hr]
  simp only [move,dir,h.lowered_torsion hr]

lemma move_en (x : Sph) :
    M.move none .inward r x = (0,-M.nonaffinity r x,M.W r x) := by
  simp only [move,dir,h.lowered_in_swap hr (ell_tangent r x) .out,
    h.lowered_nn hr (ell_tangent r x),h.lowered_in_swap hr (ell_tangent r x) (.axis _),
    h.lowered_torsion hr,lowered_w,lowered_kappa,neg_zero,neg_neg,W]

lemma move_in (x : Sph) (i : Idx) :
    M.move (some i) .inward r x = (0,-M.connection r x i,M.C r x i) := by
  simp only [move,dir,h.lowered_in_swap hr (screen_tangent r x i) .out,
    h.lowered_nn hr (screen_tangent r x i),
    h.lowered_in_swap hr (screen_tangent r x i) (.axis _),
    h.lowered_incoming hr,lowered_w,neg_zero,neg_neg,C]

lemma move_ij (x : Sph) (i j : Idx) :
    M.move (some i) (.axis j) r x =
      (M.second r x i j,M.outgoing r x i j,M.L r x i j) := by
  simp only [move,dir,h.lowered_incoming hr,h.lowered_out_swap hr (screen_tangent r x i),
    h.lowered_outgoing hr,h.lift_angular hr,neg_neg]

end Regular

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
