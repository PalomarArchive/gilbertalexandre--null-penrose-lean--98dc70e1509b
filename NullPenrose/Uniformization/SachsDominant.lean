module

public import NullPenrose.Uniformization.SachsTangency

/-!
# Dominant energy on the null row

The current is the negative metric dual of the outgoing Einstein
row. Causality and a choice of time orientation give the signs and
the full mixed component inequality required by the energy argument.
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


variable (M : Metric)

def transverseCurrent (r : ℝ) (x : Sph) :=
  M.liftForm r x (M.ricciLA r x)

def current (r : ℝ) (x : Sph) :=
  M.einsteinLN r x • ell + M.ricciLL r x • M.n (point r x) +
    (-1:ℝ) • angular (M.transverseCurrent r x)

structure Dominant (a : ℝ) : Prop where
  causal : ∀ r > a, ∀ x, M.g (point r x) (M.current r x) (M.current r x) ≤ 0
  future : ∀ r > a, ∀ x, M.g (point r x) (M.current r x) (ell + M.n (point r x)) ≤ 0

namespace Regular

variable {M : Metric} {a r : ℝ} (h : M.Regular a) (hr : a < r)
include h hr

lemma lift_screen {x : Sph} {u : V3} (hu : pt x ⬝ᵥ u = 0) (v : V3) :
    M.g (point r x) (angular v) (angular (M.liftForm r x u)) = u ⬝ᵥ v := by
  have hs (i : Idx) : ∑ j, (M.h i j).val (point r x) * M.liftForm r x u j =
      u i / r ^ 2 := by
    simp only [liftForm,qInv,Finset.mul_sum,← mul_assoc,← mul_div_assoc,div_mul_eq_mul_div]
    rw [Finset.sum_comm]
    have hd (j k : Idx) : (M.h i j).val (point r x) * co M.slice r x j k =
        co M.slice r x k j * (M.slice i j).atPoint r x := by
      rw [h.metric.co_symm hr,mul_comm]
      rfl
    simp only [hd,← Finset.sum_div,← Finset.sum_mul,h.metric.co_metric hr]
    have hh : ∑ j, pt x j * u j = 0 := hu
    simp only [sphere,sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,hh,mul_zero,sub_zero]
  rw [g_angular,hForm,show (point r x).1 = r from rfl,Finset.mul_sum]
  have hr' := h.start.trans hr
  exact Finset.sum_congr rfl fun i _ => by
    simp only [mul_right_comm ((M.h i _).val _) (v i),← Finset.sum_mul,hs]
    field_simp

lemma current_null_pair (x : Sph) :
    M.g (point r x) (M.current r x) ell = -M.ricciLL r x ∧
    M.g (point r x) (M.current r x) (M.n (point r x)) = -M.einsteinLN r x := by
  have hz := h.cut hr x
  obtain ⟨he,hn,hp,ha⟩ := hz.null
  constructor
  · rw [hz.symm]
    simp only [current,g_add',g_smul',he,hp,(ha _).2,mul_zero,zero_add,add_zero,mul_neg_one]
  rw [hz.symm]
  have ht := (hz.symm (M.n _) ell).trans hp
  simp only [current,g_add',g_smul',hn,ht,(ha _).1,mul_zero,add_zero,mul_neg_one]

lemma current_screen (x : Sph) (v : V3) :
    M.g (point r x) (M.current r x) (angular v) =
      -M.g (point r x) (angular v) (angular (M.transverseCurrent r x)) := by
  have hz := h.cut hr x
  have ha := hz.null.2.2.2 v
  rw [current,g_add,g_add,g_smul,g_smul,g_smul,ha.1,ha.2,mul_zero,mul_zero,zero_add,
    zero_add,neg_one_mul,hz.symm]

lemma transverse_nonneg (x : Sph) :
    0 ≤ M.g (point r x) (angular (M.transverseCurrent r x)) (angular (M.transverseCurrent r x)) := by
  by_cases he : M.transverseCurrent r x = 0
  · simp [he,g_angular,hForm]
  exact ((h.cut hr x).positive_screen (h.lift_tangent hr x (M.ricciLA r x)) he).le

lemma current_norm (x : Sph) :
    M.g (point r x) (M.current r x) (M.current r x) =
      M.g (point r x) (angular (M.transverseCurrent r x)) (angular (M.transverseCurrent r x)) -
        2 * M.ricciLL r x * M.einsteinLN r x := by
  conv_lhs => rhs; rw [current]
  rw [g_add',g_add',g_smul',g_smul',g_smul',(h.current_null_pair hr x).1,
    (h.current_null_pair hr x).2,h.current_screen hr]
  ring

theorem signs (hd : M.Dominant a) (x : Sph) :
    0 ≤ M.ricciLL r x ∧ 0 ≤ M.einsteinLN r x := by
  have ht := hd.future r hr x
  rw [g_add',(h.current_null_pair hr x).1,(h.current_null_pair hr x).2] at ht
  have hc := hd.causal r hr x
  rw [h.current_norm hr] at hc
  have hp : 0 ≤ M.ricciLL r x * M.einsteinLN r x := by
    linarith only [hc,h.transverse_nonneg hr x]
  rcases mul_nonneg_iff.mp hp with h | h
  · exact h
  constructor <;> linarith

end Regular

namespace Restriction

variable {M : Metric} {X : Fields} {a r : ℝ} (h : M.Restriction X a) (hr : a < r)
include h hr

lemma current_pair (x : Sph) (v : V3) :
    M.g (point r x) (M.current r x) (angular v) = -(M.ricciLA r x ⬝ᵥ v) := by
  rw [h.regular.current_screen hr,transverseCurrent,
    h.regular.lift_screen hr (u := M.ricciLA r x) (x := x) (h.ricci_normal hr x)]

lemma transverse_norm (x : Sph) :
    M.g (point r x) (angular (M.transverseCurrent r x)) (angular (M.transverseCurrent r x)) =
      X.square X.J r x / r ^ 2 := by
  have he : M.ricciLA r x = fun i => X.J.atRadius r i (pt x) :=
    funext fun i => (h.mixed r hr x i).symm
  rw [transverseCurrent,h.regular.lift_screen hr (u := M.ricciLA r x) (x := x)
    (h.ricci_normal hr x),he,Fields.square,h.metric]
  simp only [dotProduct,M.liftForm_eq r x (X.J.atRadius r) _ (h.mixed_tangent hr x),mul_div_assoc,Finset.sum_div]
  rfl

theorem cone (hd : M.Dominant a) (x : Sph) :
    0 ≤ X.j.atPoint r x ∧ 0 ≤ X.e.atPoint r x ∧
      X.square X.J r x ≤ 4 * r ^ 2 * (X.j.atPoint r x * X.e.atPoint r x) := by
  obtain ⟨h₁,h₂⟩ := h.regular.signs hr hd x
  refine ⟨by linarith only [h₁,h.outgoing r hr x],(h.incoming r hr x).symm ▸ h₂,?_⟩
  have hh := hd.causal r hr x
  rw [h.regular.current_norm hr,h.transverse_norm hr,← h.outgoing r hr,← h.incoming r hr] at hh
  have hp := h.regular.start.trans hr
  field_simp at hh
  linarith only [hh]

end Restriction

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
