module

public import NullPenrose.ShearedComplete.ScreenMetric

/-!
# An oriented square root of a two-metric

The Cayley–Hamilton formula on the two-dimensional screen gives a square
root without selecting eigendirections. It is regular through coincident
eigenvalues, with prescribed conformal value on the final cut.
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

def rootMatrix (M : M2) (r k : ℝ) := (1/k) • (M + r • (1 : M2))

lemma det_shift (M : M2) (r : ℝ) :
    (M + r • (1 : M2)).det = M.det + r * Matrix.trace M + r^2 := by
  rw [Matrix.trace,Fin.sum_univ_two]
  simp [Matrix.det_fin_two]
  ring

lemma square_shift (M : M2) (r : ℝ) :
    (M + r • (1 : M2)) * (M + r • (1 : M2)) =
      (Matrix.trace M + 2 * r) • M + (r^2 - M.det) • (1 : M2) := by
  rw [Matrix.trace,Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.det_fin_two] <;> ring

lemma root_det {M : M2} {r k : ℝ} (hr : r ^ 2 = M.det)
    (hk : k^2 = Matrix.trace M + 2 * r) (hp : 0 < k) :
    (rootMatrix M r k).det = r := by
  rw [rootMatrix,Matrix.det_smul,det_shift,Fintype.card_fin]
  field_simp
  rw [← hr, hk]
  ring

lemma root_square {M : M2} (hm : Mᵀ = M) {r k : ℝ} (hr : r ^ 2 = M.det)
    (hk : k^2 = Matrix.trace M + 2 * r) (hp : 0 < k) :
    (rootMatrix M r k)ᵀ * rootMatrix M r k = M := by
  have hi : (rootMatrix M r k)ᵀ = rootMatrix M r k := by
    simp [rootMatrix,hm]
  rw [hi,rootMatrix,Matrix.smul_mul,Matrix.mul_smul,square_shift,hr,sub_self,zero_smul,
    add_zero, ← hk,smul_smul,smul_smul]
  have he : 1 / k * (1 / k) * k^2 = 1 := by field_simp
  rw [he,one_smul]

lemma root_affine {M : M2} {R r k : ℝ} (hR : 0 < R) (hM : M = R^2 • (1 : M2))
    (hr : r ^ 2 = M.det) (hk : k^2 = Matrix.trace M + 2 * r) (hrp : 0 < r) (hkp : 0 < k) :
    rootMatrix M r k = R • (1 : M2) := by
  have he : r = R^2 := by
    rw [hM,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one] at hr
    nlinarith [sq_nonneg R]
  have hf : k = 2 * R := by
    rw [hM,he,Matrix.trace,Fin.sum_univ_two] at hk
    simp only [Matrix.diag_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hk
    nlinarith
  rw [rootMatrix, hM, he, hf, ← add_smul, smul_smul]
  have heq : 1 / (2 * R) * (R^2 + R^2) = R := by field_simp; ring
  rw [heq]

namespace ScreenMetric

variable (S : ScreenMetric)

/-- An oriented static coframe for the metric. -/
def root (z : Base) : Endo :=
  (1 / S.scale z) • tangentPart z.2 (S.q z + S.volume z • ContinuousLinearMap.id ℝ V3)

lemma root_C4 : ContDiff ℝ 4 S.root :=
  (contDiff_const.div S.scale_C4 (fun z => (S.scale_pos z).ne')).smul
    (smooth_tangentPart contDiff_snd (S.smooth.add (S.volume_C4.smul contDiff_const)))

lemma root_tangent {x : V3} (hx : x ∈ S2) (s : ℝ) (v : V3) :
    S.root (s,x) v ⬝ᵥ x = 0 := by
  rw [root, _root_.smul_apply, smul_dotProduct, tangentPart_apply, tproj_tangent hx, smul_zero]

variable (ω : ℝ × ℝ) {s : ℝ}

lemma root_block (s : ℝ) :
    skyBlock S.root ω s = rootMatrix (skyBlock S.q ω s) (S.volume (s,nVec ω.1 ω.2))
      (S.scale (s,nVec ω.1 ω.2)) := by
  rw [skyBlock,root,block_smul,block_tangentPart (axes_frame ω),block_add,block_smul,
    block_identity (axes_frame ω)]
  rfl

lemma root_volume (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (skyBlock S.root ω s).det = S.volume (s,nVec ω.1 ω.2) := by
  rw [S.root_block]
  exact root_det (S.volume_sq ω hs) (S.scale_sq ω hs) (S.scale_pos _)

lemma root_metric (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    (skyBlock S.root ω s)ᵀ * skyBlock S.root ω s = skyBlock S.q ω s := by
  rw [S.root_block]
  exact root_square (S.symmetric ω s hs) (S.volume_sq ω hs) (S.scale_sq ω hs)
    (S.scale_pos _)

lemma root_graph :
    skyBlock S.root ω (S.T (nVec ω.1 ω.2)) = S.R (nVec ω.1 ω.2) • (1 : M2) := by
  have h := S.hT _ (nVec_dot_self ω.1 ω.2)
  rw [S.root_block]
  exact root_affine (S.hR _ (nVec_dot_self _ _)) (S.graph ω)
    (S.volume_sq ω ⟨h.le,le_rfl⟩) (S.scale_sq ω ⟨h.le,le_rfl⟩)
    (S.volume_pos _) (S.scale_pos _)

end ScreenMetric


end

end NullPenrose.ShearedFit
