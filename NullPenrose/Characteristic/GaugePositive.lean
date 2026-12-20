module

public import NullPenrose.Characteristic.GaugeMetric

/-!
# Positivity of the angular pullback and the conformal radius

Positive definiteness is used only on the physical tangent planes.
An arbitrary smooth positive extension of the half trace keeps the
radius regular in ambient coordinates.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

lemma positive_block {x : V3} {U : Fin 2 → V3} (F : Frame (U 0) (U 1) x)
    {Q : Endo} (hp : ∀ v : V3, v ⬝ᵥ x = 0 → v ≠ 0 → 0 < Q v ⬝ᵥ v) :
    0 < (block U Q).det ∧ 0 < Matrix.trace (block U Q) := by
  have hu : U 0 ≠ 0 := fun h => by simpa [h] using F.hu
  have hv : U 1 ≠ 0 := fun h => by simpa [h] using F.hv
  have h₀ := hp (U 0) F.hux hu
  have h₁ := hp (U 1) F.hvx hv
  let a := Q (U 0) ⬝ᵥ U 0
  let b := Q (U 1) ⬝ᵥ U 0
  let v := a • U 1 - b • U 0
  have ht : v ⬝ᵥ x = 0 := by simp [v,sub_dotProduct,smul_dotProduct,F.hux,F.hvx]
  have hn : v ≠ 0 := by
    intro he
    have hh : v ⬝ᵥ U 1 = a := by
      simp [v,sub_dotProduct,smul_dotProduct,F.hv,F.huv]
    rw [he,zero_dotProduct] at hh
    exact h₀.ne hh
  have hd : Q v ⬝ᵥ v = a * (block U Q).det := by
    simp only [v,a,b,map_sub,map_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,Matrix.det_fin_two,block,Matrix.of_apply]
    ring
  refine ⟨pos_of_mul_pos_right (hd ▸ hp v ht hn) h₀.le,?_⟩
  rw [Matrix.trace, Fin.sum_univ_two]
  exact add_pos h₀ h₁

lemma positive (ω : ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    0 < (skyBlock S.q ω t).det ∧ 0 < Matrix.trace (skyBlock S.q ω t) :=
  positive_block (axes_frame ω) (fun _ h hn =>
    S.q_pos (z := (t,nVec ω.1 ω.2)) ⟨nVec_dot_self _ _,ht⟩ h hn)

lemma symmetric (ω : ℝ × ℝ) (t : ℝ) : (skyBlock S.q ω t)ᵀ = skyBlock S.q ω t := by
  ext i j
  exact S.q_symm _ _ _

def size (x : V3) := Screen.tr x (S.q (S.T x,x)) / 2

lemma size_C5 : ContDiff ℝ 5 S.size :=
  (Screen.tr_smooth contDiff_id
    (S.q_C5.comp ((S.T_C6.of_le (by norm_num)).prodMk contDiff_id))).div_const _

lemma size_eq {x : V3} (hx : x ∈ S2) :
    0 < S.size x ∧ ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
      S.q (S.T x,x) v ⬝ᵥ u = S.size x * (u ⬝ᵥ v) := by
  obtain ⟨r,hr,he⟩ := S.conformal x hx
  have h (u v : V3) (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
      S.q (S.T x,x) v ⬝ᵥ u = r^2 * (u ⬝ᵥ v) := (S.q_pair ..).trans (he _ _ hu hv)
  have hs : S.size x = r ^ 2 := by
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
    have F := frameS θ φ
    rw [size,Screen.tr_eq F,h _ _ F.hux F.hux,h _ _ F.hvx F.hvx,F.hu,F.hv]
    ring
  rw [hs]
  exact ⟨sq_pos_of_pos hr,h⟩

lemma extension : ∃ f : V3 → ℝ, ContDiff ℝ 5 f ∧ (∀ x, 0 < f x) ∧
    ∀ x ∈ S2, f x = S.size x := by
  obtain ⟨f,hf,hp,he⟩ := positive_near isCompact_S2 ⟨_,nVec_dot_self 0 0⟩
    S.size_C5 (fun _ h => (S.size_eq h).1)
  exact ⟨f,hf,hp,fun x hx => (he x hx).self_of_nhds⟩

def R (x : V3) := Real.sqrt (S.extension.choose x)

lemma R_C5 : ContDiff ℝ 5 S.R :=
  S.extension.choose_spec.1.sqrt (fun x => (S.extension.choose_spec.2.1 x).ne')

lemma R_pos (x : V3) : 0 < S.R x := Real.sqrt_pos.mpr (S.extension.choose_spec.2.1 x)

lemma round {x : V3} (hx : x ∈ S2) {u v : V3} (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0) :
    S.q (S.T x,x) v ⬝ᵥ u = S.R x ^ 2 * (u ⬝ᵥ v) := by
  rw [R,S.extension.choose_spec.2.2 _ hx,Real.sq_sqrt (S.size_eq hx).1.le,
    (S.size_eq hx).2 _ _ hu hv]

lemma graph (ω : ℝ × ℝ) :
    skyBlock S.q ω (S.T (nVec ω.1 ω.2)) = S.R (nVec ω.1 ω.2) ^ 2 • (1 : M2) := by
  ext i j
  have F := axes_frame ω
  exact (S.round F.hxx (Screen.tangent F i) (Screen.tangent F j)).trans (by
    rw [dotProduct_comm,unit F]; rfl)

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
