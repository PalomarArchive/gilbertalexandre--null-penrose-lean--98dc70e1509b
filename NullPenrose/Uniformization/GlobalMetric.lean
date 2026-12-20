module

public import NullPenrose.Uniformization.GlobalDifferential

/-!
# Metric coefficients on the stereographic plane

For an arbitrary positive symmetric tangent metric, the triangular
coframe is obtained by taking a positive square root of its Schur
complement. If the metric is conformally round near the pole, this
coframe is Euclidean outside a compact set.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Global

noncomputable section

open MeasureTheory Filter Topology Set Function
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open Calderon Sobolev CK
open scoped ContDiff RealInnerProductSpace



open Complex Bornology
open CK.Chart (point point_unit den B C speed)

/-- Positivity and symmetry are required only on the tangent two-plane. -/
structure Riemannian (q : V3 → End3) : Prop where
  symm : ∀ x, x ⬝ᵥ x = 1 → ∀ u v, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 → q x u ⬝ᵥ v = q x v ⬝ᵥ u
  positive : ∀ x, x ⬝ᵥ x = 1 → ∀ u, u ⬝ᵥ x = 0 → u ≠ 0 → 0 < q x u ⬝ᵥ u

def RoundAt (q : V3 → End3) (x : V3) : Prop :=
  ∃ c > 0, ∀ u v, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 → q x u ⬝ᵥ v = c*(u ⬝ᵥ v)

def RoundCap (q : V3 → End3) : Prop :=
  ∀ᶠ x in 𝓝 (pt north), x ⬝ᵥ x = 1 → RoundAt q x

def E (q : V3 → End3) (z : ℂ) := q (point z) (B z) ⬝ᵥ B z
def F (q : V3 → End3) (z : ℂ) := q (point z) (B z) ⬝ᵥ C z
def G (q : V3 → End3) (z : ℂ) := q (point z) (C z) ⬝ᵥ C z

def shear (q : V3 → End3) (z : ℂ) := F q z / E q z
def widthSq (q : V3 → End3) (z : ℂ) := G q z / E q z - shear q z ^ 2


namespace Riemannian

variable {q : V3 → End3} (h : Riemannian q)
include h

lemma e_pos (z : ℂ) : 0 < E q z := by
  refine h.positive _ (point_unit z) _ (by rw [dotProduct_comm]; exact Chart.B_tan z) ?_
  intro he
  have hb := Chart.B_sq z
  have hd := Chart.den_pos z
  rw [he,zero_dotProduct] at hb
  exact (show 0 < (den z/2)^2 by positivity).ne hb

lemma cross_coeff (z : ℂ) : q (point z) (C z) ⬝ᵥ B z = F q z :=
  h.symm _ (point_unit _) _ _ (by rw [dotProduct_comm]; exact Chart.C_tan z)
    (by rw [dotProduct_comm]; exact Chart.B_tan z)

lemma width_pos (z : ℂ) : 0 < widthSq q z := by
  let v := C z - shear q z • B z
  have hv : v ⬝ᵥ point z = 0 := by
    unfold v
    rw [dotProduct_comm,dotProduct_sub,dotProduct_smul,Chart.C_tan,Chart.B_tan,
      smul_zero,sub_zero]
  have hn : v ≠ 0 := by
    intro he
    have hc : v ⬝ᵥ C z = (den z/2)^2 := by
      unfold v
      rw [sub_dotProduct,smul_dotProduct,Chart.C_sq,Chart.BC,
        smul_zero,sub_zero]
    have hd := Chart.den_pos z
    rw [he,zero_dotProduct] at hc
    exact (show 0 < (den z/2)^2 by positivity).ne hc
  have ht := h.positive _ (point_unit z) v hv hn
  have he : q (point z) v ⬝ᵥ v = E q z * widthSq q z := by
    have eh := h.e_pos z
    simp only [v,map_sub,map_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,h.cross_coeff,← E.eq_def,← F.eq_def,← G.eq_def]
    unfold widthSq shear
    field_simp
    ring
  rw [he] at ht
  exact pos_of_mul_pos_right ht (h.e_pos z).le

end Riemannian

variable {q : V3 → End3} {m : ℕ}

lemma entries_smooth (hq : ContDiff ℝ m q) :
    ContDiff ℝ m (E q) ∧ ContDiff ℝ m (F q) ∧ ContDiff ℝ m (G q) := by
  have hp := hq.comp (point_smooth.of_le (by simp))
  have hb : ContDiff ℝ m B := b_smooth.of_le (by simp)
  have hc : ContDiff ℝ m C := c_smooth.of_le (by simp)
  exact ⟨(lower.contDiff.comp (hp.clm_apply hb)).clm_apply hb,
    (lower.contDiff.comp (hp.clm_apply hb)).clm_apply hc,
    (lower.contDiff.comp (hp.clm_apply hc)).clm_apply hc⟩

lemma cap_trivial (h : Riemannian q) (hc : RoundCap q) :
    ∀ᶠ z in cobounded ℂ, shear q z = 0 ∧ Real.sqrt (widthSq q z) = 1 := by
  filter_upwards [point_limit.eventually hc] with z hz
  obtain ⟨c,_,he⟩ := hz (point_unit z)
  have hb : B z ⬝ᵥ point z = 0 := by rw [dotProduct_comm,Chart.B_tan]
  have hd : C z ⬝ᵥ point z = 0 := by rw [dotProduct_comm,Chart.C_tan]
  have hf : F q z = 0 := by rw [F,he _ _ hb hd,Chart.BC,mul_zero]
  have hg : G q z = E q z := by rw [G,E,he _ _ hd hd,he _ _ hb hb,Chart.B_sq,Chart.C_sq]
  simp [widthSq,shear,hf,hg,(h.e_pos z).ne']

def Riemannian.plane (h : Riemannian q) (hq : ContDiff ℝ m q) (hc : RoundCap q) : Plane m where
  a := shear q
  b z := Real.sqrt (widthSq q z)
  ha := (entries_smooth hq).2.1.div (entries_smooth hq).1 (fun z => (h.e_pos z).ne')
  hb := by
    obtain ⟨he,hf,hg⟩ := entries_smooth hq
    have hn := fun z => (h.e_pos z).ne'
    exact ((hg.div he hn).sub ((hf.div he hn).pow 2)).sqrt (fun z => (h.width_pos z).ne')
  pos z := Real.sqrt_pos.mpr (h.width_pos z)
  outside := cap_trivial h hc

end

end NullPenrose.Uniformization.Global
