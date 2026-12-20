module

public import NullPenrose.Uniformization.BondiCoframeResidual

/-!
# Lorentz changes of the optical frame

An observer changes the generator labels and the angular orthonormal
axes. The tangential adjugate of the transported tensor thus realizes
the same oriented coframe at every affine level.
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
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

variable (O : Observer) (D : Gauge) (A : Base3 → End3) (ω : RN.Angle)

def sourceAt : Sph := (Rest.sky O).symm (skyPt ω)
def frameAt := Turn.basis (O.angle ω) (axes (O.source ω))

lemma sourceAt_pt : pt (sourceAt O ω) = O.x (RN.sky ω) := rfl
lemma sourceAt_eq : pt (sourceAt O ω) = RN.sky (O.source ω) := O.x_eq ω

lemma sourceAt_unit : pt (sourceAt O ω) ⬝ᵥ pt (sourceAt O ω) = 1 := pt_dot_self _

lemma sent : O.y (pt (sourceAt O ω)) = RN.sky ω := O.yx (Observer.n_unit ω)

lemma frameAt_frame : Frame (frameAt O ω 0) (frameAt O ω 1) (pt (sourceAt O ω)) := by
  rw [sourceAt_eq]
  exact Turn.basis_frame _ (axes_frame _)

lemma axes_sent (i : Fin 2) :
    axes ω i = O.U (pt (sourceAt O ω)) (frameAt O ω i) := by
  rw [sourceAt_eq]
  exact O.axes_eq ω i

lemma axes_back (i : Fin 2) :
    dual (O.U (pt (sourceAt O ω))) (axes ω i) = frameAt O ω i := by
  rw [axes_sent O ω i,O.dual_action (pt_dot_self _)]

lemma block_lift (B : End3) :
    block (axes ω) ((O.U (pt (sourceAt O ω))).comp (B.comp (dual (O.U (pt (sourceAt O ω)))))) =
      block (frameAt O ω) B := by
  ext i j
  simp only [block,Matrix.of_apply,ContinuousLinearMap.comp_apply,axes_back]
  rw [axes_sent O ω i,O.orthogonal (pt_dot_self _)]

def distance (s : ℝ) := D.R s (pt (sourceAt O ω))
def radius (s : ℝ) := D.tilted O s (pt (sourceAt O ω))
def position (s : ℝ) : Base3 := (radius O D ω s,pt (sourceAt O ω))

def matrix (s : ℝ) :=
  distance O D ω s • block (frameAt O ω) (normalized A (position O D ω s))

def metric (s : ℝ) :=
  distance O D ω s ^ 2 • block (frameAt O ω)
    (angular (pt (sourceAt O ω)) (A (position O D ω s)))

lemma distance_pos {s : ℝ} (hs : 0 ≤ s) : 0 < distance O D ω s :=
  D.radius_positive hs _

lemma radius_eq (s : ℝ) :
    radius O D ω s = distance O D ω s / factor O (sourceAt O ω) := rfl

lemma radius_pos {s : ℝ} (hs : 0 ≤ s) : 0 < radius O D ω s :=
  div_pos (distance_pos O D ω hs) (O.fpos _)

lemma rescale_radius (s : ℝ) :
    factor O (sourceAt O ω) * radius O D ω s = distance O D ω s := by
  rw [radius_eq,mul_div_cancel₀ _ (factor_positive O _).ne']

lemma matrix_volume {s : ℝ}
    (h : Riemannian (sourceAt O ω) (A (position O D ω s))) :
    (matrix O D A ω s).det = distance O D ω s ^ 2 := by
  rw [matrix,Matrix.det_smul,Fintype.card_fin,position,
    normalized_volume (frameAt_frame O ω) h,mul_one]

lemma matrix_positive {s : ℝ} (hs : 0 ≤ s)
    (h : Riemannian (sourceAt O ω) (A (position O D ω s))) :
    0 < (matrix O D A ω s).det := by
  rw [matrix_volume O D A ω h]
  exact sq_pos_of_pos (distance_pos O D ω hs)

lemma matrix_gram {s : ℝ}
    (h : Riemannian (sourceAt O ω) (A (position O D ω s))) :
    (matrix O D A ω s)ᵀ * matrix O D A ω s = metric O D A ω s := by
  rw [matrix,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← _root_.sq,position,
    normalized_gram (frameAt_frame O ω) h]
  rfl

lemma tiltOffset_eq {s : ℝ} (hs : 0 ≤ s) :
    tiltOffset O D A (s,RN.sky ω) = coframeOffset A (position O D ω s) := by
  have he : D.extension (backwards O (s,RN.sky ω)) = (distance O D ω s,pt (sourceAt O ω)) :=
    Prod.ext (D.full_eq hs) (D.extension_snd _)
  rw [tiltOffset,Function.comp_apply,Function.comp_apply,Function.comp_apply,he]
  rfl

lemma block_strain {s : ℝ} (hs : 0 ≤ s) :
    block (axes ω) (strain O D A (s,RN.sky ω)) =
      distance O D ω s • block (frameAt O ω) (residual A (position O D ω s)) := by
  change block (axes ω) (factor O (sourceAt O ω) •
    (O.U (pt (sourceAt O ω))).comp
      ((tiltOffset O D A (s,RN.sky ω)).comp (dual (O.U (pt (sourceAt O ω)))))) = _
  rw [block_smul,block_lift,tiltOffset_eq O D A ω hs,coframeOffset,block_smul,smul_smul]
  change (factor O (sourceAt O ω) * radius O D ω s) • _ = _
  rw [rescale_radius]

lemma block_error {s : ℝ} (hs : 0 ≤ s) :
    (s + delay O D (RN.sky ω)) • (1 : M2) + block (axes ω) (error O D A (s,RN.sky ω)) =
      matrix O D A ω s := by
  have he : drift O D (s,RN.sky ω) = distance O D ω s - s - delay O D (RN.sky ω) := by
    rw [drift,D.full_eq (show 0 ≤ (backwards O (s,RN.sky ω)).1 from hs)]
    rfl
  rw [error,block_add,block_smul,block_identity (axes_frame ω),he,
    block_strain O D A ω hs,matrix,normalized,block_add,block_identity (frameAt_frame O ω)]
  module

lemma adj_shift (c : ℝ) (B : M2) :
    adj (c • (1 : M2) + B) = c • (1 : M2) + adj B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]

variable {A D} (hc : ContDiff ℝ 4 D.chart) (ha : ScaledOrder 1 5 A)

theorem represents {s : ℝ} (hs : 0 ≤ s) :
    Represents (axes ω) (RN.sky ω)
      ((residualData O hc ha).C (delay O D) s (RN.sky ω)) (matrix O D A ω s) := by
  have hx : RN.sky ω ∈ S2 := nVec_dot_self _ _
  have F : Frame (axes ω 0) (axes ω 1) (RN.sky ω) := axes_frame ω
  change Represents _ _ ((s + delay O D (RN.sky ω)) • ContinuousLinearMap.id ℝ V3 +
    Tensor.adjugate (RN.sky ω) (error O D A (s,RN.sky ω))) _
  constructor
  · rw [block_add,block_smul,block_identity F,block_adjugate F,← adj_shift,
      block_error O D A ω hs]
  · intro i
    rw [add_apply,adj_normal hx,add_zero,_root_.smul_apply,ContinuousLinearMap.id_apply,
      smul_dotProduct,dotProduct_comm,Screen.tangent F i,smul_zero]
  · intro i
    rw [add_apply,add_dotProduct,adj_tangent hx,add_zero,_root_.smul_apply,
      ContinuousLinearMap.id_apply,smul_dotProduct,Screen.tangent F i,smul_zero]

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
