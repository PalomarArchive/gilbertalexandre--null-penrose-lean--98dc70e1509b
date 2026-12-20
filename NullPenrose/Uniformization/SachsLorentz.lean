module

public import NullPenrose.Uniformization.SachsRegular

/-!
# Lorentzian signature in the collar

The tangent space splits into a null pair of mutual product −1
and a positive two-dimensional screen. The splitting is computed
from the spacetime metric and yields nondegeneracy.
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


def tangent (z a : Event) : Prop := z.2.2 ⬝ᵥ a.2.2 = 0

namespace Valid

variable {M : Metric} {z : Event} (h : M.Valid z)
include h

lemma symm (a b : Event) : M.g z a b = M.g z b a := by
  have he (v w : V3) : M.hForm z v w = M.hForm z w v := by
    rw [hForm,Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      by rw [h.symmetric j i]; ring
  rw [g,g,he]
  ring

lemma kernel (a : Event) : M.g z (angular z.2.2) a = 0 := by
  have he (v : V3) : M.hForm z z.2.2 v = 0 := by
    rw [hForm,Finset.sum_comm]
    simp only [mul_comm ((M.h _ _).val z) (z.2.2 _),← Finset.sum_mul,h.normal,zero_mul,
      Finset.sum_const_zero]
  simp only [g,angular,screenPart,zero_smul,sub_zero,he,mul_zero,zero_mul,add_zero]

lemma screen_tan {a : Event} (ha : Metric.tangent z a) : z.2.2 ⬝ᵥ M.screenPart z a = 0 := by
  rw [screenPart,dotProduct_sub,dotProduct_smul,h.tangent,smul_zero,sub_zero]
  exact ha

lemma null : M.g z ell ell = 0 ∧ M.g z (M.n z) (M.n z) = 0 ∧ M.g z ell (M.n z) = -1 ∧
    ∀ v, M.g z (M.n z) (angular v) = 0 ∧ M.g z ell (angular v) = 0 :=
  M.null_pair z h.radius.ne' h.lapse.ne'

lemma split (a : Event) : a = (-(M.g z a (M.n z))) • ell +
    (-(M.g z a ell)) • M.n z + angular (M.screenPart z a) := by
  rw [n,g_smul',M.g_N _ _ h.radius.ne',M.g_ell']
  have hq := h.lapse.ne'
  have hr := h.radius.ne'
  ext i
  · simp [ell,N,angular]
    field_simp
    ring
  · simp [ell,N,angular]
    field_simp
  simp [ell,N,angular,screenPart]
  field_simp
  ring

lemma split_pair (a b : Event) :
    M.g z a b = z.1 ^ 2 * M.hForm z (M.screenPart z a) (M.screenPart z b) -
      M.g z a ell * M.g z b (M.n z) - M.g z a (M.n z) * M.g z b ell := by
  have hw (v : V3) : M.g z a (angular v) = z.1 ^ 2 * M.hForm z (M.screenPart z a) v := by
    simp [g,screenPart,angular]
  conv_lhs => rhs; rw [h.split b]
  rw [g_add',g_add',g_smul',g_smul',hw]
  ring

lemma positive_screen {v : V3} (hv : z.2.2 ⬝ᵥ v = 0) (hne : v ≠ 0) :
    0 < M.g z (angular v) (angular v) := by
  rw [g_angular]
  exact mul_pos (sq_pos_of_pos h.radius) (h.positive v hv hne)

theorem nondegenerate {a : Event} (ha : Metric.tangent z a)
    (hz : ∀ b, Metric.tangent z b → M.g z a b = 0) : a = 0 := by
  have hℓ : M.g z a ell = 0 := hz ell (by simp [Metric.tangent,ell])
  have hn : M.g z a (M.n z) = 0 := hz _ (by
    simp only [Metric.tangent,n,N,Prod.smul_snd,dotProduct_smul,h.tangent,smul_zero])
  have he := h.split a
  simp only [hℓ,hn,neg_zero,zero_smul,zero_add] at he
  have ht : M.g z (angular (M.screenPart z a)) (angular (M.screenPart z a)) = 0 := by
    rw [← he,hz a ha]
  by_cases hh : M.screenPart z a = 0
  · rw [he,hh]
    rfl
  exact False.elim ((h.positive_screen (h.screen_tan ha) hh).ne' ht)

end Valid

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
