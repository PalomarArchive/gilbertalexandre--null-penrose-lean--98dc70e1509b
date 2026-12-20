module

public import NullPenrose.Uniformization.BondiAffineBalance
public import NullPenrose.Uniformization.BondiTiltedMatter

/-!
# Area and positivity on affine screens

The determinant in a round orthonormal frame identifies the metric
volume, in the original angular coordinates, as the square of the
tilted luminosity radius. We also identify the dual metric on every
screen, including those outside the asymptotic small-data regime.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

open Momentum (block block_smul)
open Tensor NullPenrose.ShearedFit.Horizon.Gaussian

def angular (x : V3) (B : End3) := project x + B

structure Riemannian (x : Sph) (B : End3) : Prop where
  normal : B (pt x) = 0
  symm : ∀ u v, B u ⬝ᵥ v = B v ⬝ᵥ u
  area : ∀ {u v}, Frame u v (pt x) →
    (angular (pt x) B u ⬝ᵥ u) * (angular (pt x) B v ⬝ᵥ v) -
      (angular (pt x) B u ⬝ᵥ v) ^ 2 = 1
  strict : ∀ u, u ⬝ᵥ pt x = 0 → u ≠ 0 → 0 < angular (pt x) B u ⬝ᵥ u

namespace Riemannian

variable {x : Sph} {B : End3} (h : Riemannian x B)
include h

lemma tangent (v : V3) : angular (pt x) B v ⬝ᵥ pt x = 0 := by
  rw [angular,add_apply,add_dotProduct,h.symm,h.normal,zero_dotProduct,dotProduct_comm,
    project_tan,add_zero]

lemma symmetric (v w : V3) : angular (pt x) B v ⬝ᵥ w = angular (pt x) B w ⬝ᵥ v := by
  simp only [angular,add_apply,add_dotProduct,h.symm v w]
  congr 1
  simp only [project_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm v w,mul_comm]

lemma dual_tangent {v : V3} (hv : v ⬝ᵥ pt x = 0) : reciprocal B v ⬝ᵥ pt x = 0 := by
  rw [reciprocal_apply,correction_apply,sub_dotProduct,sub_dotProduct,h.symm,h.normal,
    zero_dotProduct,smul_dotProduct,hv,smul_zero,sub_zero,sub_zero]

lemma adj {u v a : V3} (F : Frame u v (pt x)) (ha : a ⬝ᵥ pt x = 0) :
    reciprocal B a = (angular (pt x) B u ⬝ᵥ u + angular (pt x) B v ⬝ᵥ v) • a -
      angular (pt x) B a := by
  have hu : pt x ⬝ᵥ u = 0 := by rw [dotProduct_comm,F.hux]
  have hv : pt x ⬝ᵥ v = 0 := by rw [dotProduct_comm,F.hvx]
  have ha' : pt x ⬝ᵥ a = 0 := by rw [dotProduct_comm,ha]
  simp only [reciprocal_apply,correction_apply,trace3_frame F h.normal,angular,
    add_apply,project_eq hu,project_eq hv,project_eq ha',add_dotProduct,F.hu,F.hv]
  module

lemma inverse {a : V3} (ha : a ⬝ᵥ pt x = 0) :
    angular (pt x) B (reciprocal B a) = a := by
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  let g := angular (pt x) B
  have hu : g u = (g u ⬝ᵥ u) • u + (g u ⬝ᵥ v) • v := by
    have ht := F.decomp (g u)
    rw [show g u ⬝ᵥ pt x = 0 from h.tangent _,zero_smul,add_zero] at ht
    exact ht
  have hv : g v = (g u ⬝ᵥ v) • u + (g v ⬝ᵥ v) • v := by
    have ht := F.decomp (g v)
    rw [show g v ⬝ᵥ pt x = 0 from h.tangent _,zero_smul,add_zero,
      show g v ⬝ᵥ u = g u ⬝ᵥ v from h.symmetric v u] at ht
    exact ht
  have hd : (g u ⬝ᵥ u) * (g v ⬝ᵥ v) - (g u ⬝ᵥ v)^2 = 1 := h.area F
  have h₁ : g (reciprocal B u) = u := by
    rw [h.adj F F.hux]
    change g ((g u ⬝ᵥ u + g v ⬝ᵥ v) • u - g u) = u
    calc
      _ = g ((g v ⬝ᵥ v) • u - (g u ⬝ᵥ v) • v) := by
        congr 1
        conv => lhs; rhs; rw [hu]
        module
      _ = ((g u ⬝ᵥ u) * (g v ⬝ᵥ v) - (g u ⬝ᵥ v)^2) • u := by
        rw [map_sub,map_smul,map_smul]
        conv => lhs; lhs; rhs; rw [hu]
        conv => lhs; rhs; rhs; rw [hv]
        module
      _ = u := by rw [hd,one_smul]
  have h₂ : g (reciprocal B v) = v := by
    rw [h.adj F F.hvx]
    change g ((g u ⬝ᵥ u + g v ⬝ᵥ v) • v - g v) = v
    calc
      _ = g ((g u ⬝ᵥ u) • v - (g u ⬝ᵥ v) • u) := by
        congr 1
        conv => lhs; rhs; rw [hv]
        module
      _ = ((g u ⬝ᵥ u) * (g v ⬝ᵥ v) - (g u ⬝ᵥ v)^2) • v := by
        rw [map_sub,map_smul,map_smul]
        conv => lhs; lhs; rhs; rw [hv]
        conv => lhs; rhs; rhs; rw [hu]
        module
      _ = v := by rw [hd,one_smul]
  have ht := F.decomp a
  rw [ha,zero_smul,add_zero] at ht
  change g (reciprocal B a) = a
  rw [ht,map_add,map_smul,map_smul,map_add,map_smul,map_smul,h₁,h₂]

theorem positive : Matter.Positive (reciprocal B) (pt x) := by
  constructor
  · intro u v
    simp only [reciprocal_apply,correction_apply,sub_dotProduct,
      smul_dotProduct,h.symm u v,dotProduct_comm u v]
  intro u hu hn
  have hz : reciprocal B u ≠ 0 := fun he => hn <| by
    rw [← h.inverse hu,he,map_zero]
  have ht := h.strict _ (h.dual_tangent hu) hz
  rw [h.inverse hu,dotProduct_comm] at ht
  exact ht

lemma block_det {U : Fin 2 → V3} (F : Frame (U 0) (U 1) (pt x)) :
    (block U (angular (pt x) B)).det = 1 := by
  simp only [Matrix.det_fin_two,block,Matrix.of_apply]
  rw [h.symmetric (U 1) (U 0),← sq,h.area F]

lemma block_trace {U : Fin 2 → V3} (F : Frame (U 0) (U 1) (pt x)) :
    0 < Matrix.trace (block U (angular (pt x) B)) := by
  rw [Matrix.trace_fin_two]
  exact add_pos (h.strict _ F.hux (by intro he; simpa [he] using F.hu))
    (h.strict _ F.hvx (by intro he; simpa [he] using F.hv))

lemma block_symm (U : Fin 2 → V3) :
    (block U (angular (pt x) B)).transpose = block U (angular (pt x) B) := by
  ext i j
  exact h.symmetric (U i) (U j)

end Riemannian

namespace Gauge
variable (D : Gauge) (O : Observer) (S : Expansion)

def screen (t : ℝ) (y : V3) :=
  D.tilted O t y ^ 2 • angular y (follows O D.R S.A t y)

def Normalized (t : ℝ) :=
  ∀ x : Sph, Riemannian x (follows O D.R S.A t (pt x))

lemma density_sq {t : ℝ} (h : D.Normalized O S t) (x : Sph) :
    Surface.density (D.screen O S t) (pt x) = D.tilted O t (pt x) ^ 2 := by
  obtain ⟨u,v,F⟩ := frame_at (pt_dot_self x)
  have H : Frame (![u,v] 0) (![u,v] 1) (pt x) := F
  rw [Surface.density,det_block H,screen,block_smul,Matrix.det_smul,(h x).block_det H,
    Fintype.card_fin,mul_one,Real.sqrt_sq (sq_nonneg _)]

lemma density_weight {t : ℝ} (h : D.Normalized O S t) (x : Sph) :
    Surface.density (D.screen O S t) (pt x) = weight O x * D.R t (pt x) ^ 2 := by
  rw [D.density_sq O S h x,tilted,level,weight,factor, div_pow, div_eq_mul_inv,mul_comm]

lemma screen_positive {t : ℝ} (ht : 0 ≤ t) (h : D.Normalized O S t)
    (hd : ContDiff ℝ 4 (D.screen O S t)) : Surface.Positive (D.screen O S t) := by
  constructor
  · exact hd
  · intro ω
    have he := (h (skyPt ω)).block_symm (axes ω)
    rw [pt_skyPt] at he
    rw [screen,block_smul,Matrix.transpose_smul,he]
  · intro ω
    have ha : Frame (axes ω 0) (axes ω 1) (pt (skyPt ω)) := by
      rw [pt_skyPt]
      exact axes_frame _
    have he := (h (skyPt ω)).block_det ha
    rw [pt_skyPt] at he
    rw [screen,block_smul,Matrix.det_smul,he]
    have hp := D.tilted_positive O ht (nVec ω.1 ω.2)
    positivity
  · intro ω
    have ha : Frame (axes ω 0) (axes ω 1) (pt (skyPt ω)) := by
      rw [pt_skyPt]
      exact axes_frame _
    have he := (h (skyPt ω)).block_trace ha
    rw [pt_skyPt] at he
    rw [screen,block_smul,Matrix.trace_smul,smul_eq_mul]
    exact mul_pos (sq_pos_of_pos (D.tilted_positive O ht _)) he

end Gauge

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
