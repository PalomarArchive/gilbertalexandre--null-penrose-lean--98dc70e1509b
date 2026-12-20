module

public import NullPenrose.Uniformization.GlobalMetric

/-!
# Conformal identification in the triangular frame

The true differential of the developing map realizes the metric
in the finite chart. Inverting it gives the isothermal angular
map with the metric evaluated at the old angular labels.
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



open Complex
open CK.Chart (point point_unit B C speed)

def planeMetric (q : V3 → End3) (z u v : ℂ) :=
  q (point z) (fderiv ℝ point z u) ⬝ᵥ fderiv ℝ point z v

def triMetric (a b : ℝ) (u v : ℂ) :=
  u.re*v.re + a*(u.re*v.im + u.im*v.re) + (a^2 + b^2)*u.im*v.im

lemma row_dot (a b : ℝ) (τ : ℂ) (ha : τ.re = a) (hb : τ.im = b) (u v : ℂ) :
    planeDot (↑u.re + ↑u.im*τ) (↑v.re + ↑v.im*τ) = triMetric a b u v := by
  simp only [planeDot,triMetric,add_re,add_im,mul_re,mul_im,
    ofReal_re,ofReal_im,ha,hb]
  ring

lemma Coordinate.df_dot {m k : ℕ} {D : Plane m} (P : Coordinate D k) (z u v : ℂ) :
    planeDot (fderiv ℝ P.f z u) (fderiv ℝ P.f z v) =
      ‖P.A z‖^2 * triMetric (D.a z) (D.b z) u v := by
  rw [P.value,P.value,dot_mul,row_dot (D.a z) (D.b z) (D.tau z)
    (combine_re _ _ _) (combine_im _ _ _)]


variable {m k : ℕ} {q : V3 → End3}

lemma Riemannian.entries (h : Riemannian q) (z u v : ℂ) :
    planeMetric q z u v = speed z^2 *
      (E q z * u.re*v.re + F q z * (u.re*v.im + u.im*v.re) + G q z * u.im*v.im) := by
  simp only [planeMetric,dpoint,map_add,map_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,h.cross_coeff,← E.eq_def,← F.eq_def,← G.eq_def]
  ring

lemma Riemannian.triangle (h : Riemannian q) (hq : ContDiff ℝ m q) (hc : RoundCap q)
    (z u v : ℂ) :
    planeMetric q z u v = speed z^2 * E q z *
      triMetric ((h.plane hq hc).a z) ((h.plane hq hc).b z) u v := by
  have hp := h.e_pos z
  rw [h.entries]
  simp only [plane,triMetric,Real.sq_sqrt (h.width_pos z).le]
  unfold widthSq shear
  field_simp
  ring

lemma Riemannian.mapped (h : Riemannian q) (hq : ContDiff ℝ m q) (hc : RoundCap q)
    (P : Coordinate (h.plane hq hc) k) (z u v : ℂ) :
    planeMetric q z u v = (speed z^2 * E q z / ‖P.A z‖^2) *
      planeDot (fderiv ℝ P.f z u) (fderiv ℝ P.f z v) := by
  have hp := norm_pos_iff.mpr (P.nonzero z)
  rw [h.triangle hq hc,P.df_dot]
  field_simp

/-- Conformality is tested only on actual tangent vectors at the new label. -/
def IsothermalAt (q : V3 → End3) (φ : V3 → V3) (x : V3) : Prop :=
  ∃ c > 0, ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
    q (φ x) (fderiv ℝ φ x u) ⬝ᵥ fderiv ℝ φ x v = c * (u ⬝ᵥ v)

lemma Riemannian.finite (h : Riemannian q) (hq : ContDiff ℝ m q) (hc : RoundCap q)
    (P : Coordinate (h.plane hq hc) k) (hk : 1 ≤ k) (y : ℂ) :
    IsothermalAt q (P.relabel hk) (point y) := by
  let z := (P.homeomorph hk).symm y
  have hs := speed_pos z
  have hy := speed_pos y
  have ha := norm_pos_iff.mpr (P.nonzero z)
  have he := h.e_pos z
  refine ⟨(speed z^2 * E q z / ‖P.A z‖^2) / speed y, by positivity, fun u v hu hv => ?_⟩
  obtain ⟨r,rfl⟩ := dpoint_onto y hu
  obtain ⟨s,rfl⟩ := dpoint_onto y hv
  rw [P.relabel_point,P.relabel_dpoint,P.relabel_dpoint,dot_dpoint,← planeMetric.eq_def,
    h.mapped hq hc P,P.inverse_deriv,P.inverse_deriv]
  rw [← mul_assoc,div_mul_cancel₀ _ hy.ne']

lemma Coordinate.pole {D : Plane m} (P : Coordinate D k) (hk : 1 ≤ k)
    (hc : RoundCap q) : IsothermalAt q (P.relabel hk) (pt north) := by
  obtain ⟨c,hc',he⟩ := hc.self_of_nhds (pt_dot_self north)
  have ha := norm_pos_iff.mpr P.regular
  refine ⟨c * ‖P.a‖^2,by positivity,fun u v hu hv => ?_⟩
  obtain ⟨r,rfl⟩ := dother_onto hu
  obtain ⟨s,rfl⟩ := dother_onto hv
  have ht (w : ℂ) : fderiv ℝ other 0 w ⬝ᵥ pt north = 0 := by
    rw [← other_zero]
    exact unit_derivative other_smooth other_unit _ _
  rw [P.relabel_north,P.relabel_dother,P.relabel_dother,he _ _ (ht _) (ht _),dot_dother,
    dot_dother,mul_comm r P.a,mul_comm s P.a,dot_mul]
  ring

/-- Isothermal labels for every smooth positive sphere metric that is
conformally round on *some* neighborhood of the omitted pole. The
coframe may have arbitrarily large distortion on the complementary set. -/
theorem uniformize_cap {k : ℕ} (hk : 1 ≤ k) (h : Riemannian q)
    (hq : ContDiff ℝ (k+3 : ℕ) q) (hc : RoundCap q) :
    ∃ φ : V3 → V3, ContDiff ℝ (k+2 : ℕ) φ ∧ BijOn φ S2 S2 ∧
      ∀ x, x ⬝ᵥ x = 1 → IsothermalAt q φ x := by
  obtain ⟨P⟩ := (h.plane hq hc).coordinate hk
  have hn : 1 ≤ k+2 := by omega
  refine ⟨P.relabel hn,P.relabel_smooth hn,P.relabel_bij hn,fun x hx => ?_⟩
  by_cases he : x = pt north
  · rw [he]
    exact P.pole hn hc
  rw [← point_label hx ((away_iff hx).mpr he)]
  exact h.finite hq hc P hn _

end

end NullPenrose.Uniformization.Global
