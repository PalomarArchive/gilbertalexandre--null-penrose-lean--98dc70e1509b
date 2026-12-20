module

public import NullPenrose.ShearedComplete.AngularMetric
public import NullPenrose.ShearedComplete.MetricIncoming
public import NullPenrose.Characteristic.RoundDivergence

/-!
# Curvature in the positive square-root coframe

An angular rotation adds the rotated gradient of its angle to the
connection flux. The divergence therefore gives the same curvature
in the radial parallel frame and in the square-root frame of the metric.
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

namespace Angular

def rotationJet (a : ℝ) (d : Plane) (A : M2) (V : Jet) : Jet := fun i =>
  (d i • (Matrix2x2.J * Rot a)) * A + Rot a * V i

lemma turned_flux (a : ℝ) (d : Plane) (A : M2) (V : Jet) :
    adj (Rot a * A) *ᵥ L (rotationJet a d A V) =
    adj A *ᵥ L V + A.det • (Matrix2x2.J *ᵥ d) := by
  ext i
  fin_cases i <;>
    simp [rotationJet,L,adj,Rot,Matrix2x2.J,Matrix.vecMul,mulVec,dotProduct,Fin.sum_univ_two,
      Matrix.det_fin_two,Matrix.mul_apply] <;>
    ring_nf <;> rw [show sin a ^ 2 = 1 - cos a ^ 2 by linarith [sin_sq_add_cos_sq a]] <;> ring

lemma scalar_hessian {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) (x v w : V3) :
    fderiv ℝ (grad f) x v ⬝ᵥ w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd := derivative (contDiff_grad hf) x v
  have hvec := hasDerivAt_pi.mp hd
  have hv (i : Fin 3) : fderiv ℝ (grad f) x v i =
      fderiv ℝ (fderiv ℝ f) x v (Pi.single i 1) := by
    have he := (derivative (hf.fderiv_right (m := 1) (by norm_num)) x v).clm_apply
      (hasDerivAt_const (0 : ℝ) (Pi.single i 1 : V3))
    simp only [map_zero,add_zero] at he
    exact (hvec i).unique he
  rw [dot3,clm_expand (fderiv ℝ (fderiv ℝ f) x v) w]
  simp only [hv]

lemma divergence_spin {f : V3 → ℝ} (hf : ContDiff ℝ 2 f) (θ φ : ℝ) :
    divS (fun y => y ⨯₃ grad f y) θ φ = 0 := by
  rw [divS_cross_field (contDiff_grad hf),curlS,scalar_hessian hf,scalar_hessian hf]
  have he := hf.contDiffAt (x := nVec θ φ) |>.isSymmSndFDerivAt (by simp)
  rw [he (eθ θ φ) (eφ θ φ),sub_self,neg_zero]

def turn (a : Base → ℝ) (z : Base) : Endo := orientedTurn z.2 (a z)

lemma turn_split (x : V3) (a : ℝ) : Split x (orientedTurn x a) := by
  constructor
  · intro v hv
    simp [orientedTurn, crossBL_apply, smul_dotProduct, dotProduct_comm x v, hv]
  · intro v hv
    simp [orientedTurn, crossBL_apply, add_dotProduct, smul_dotProduct,hv,
      dotProduct_comm (x ⨯₃ v) x, dot_self_cross]

lemma turn_smooth {a : Base → ℝ} (ha : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (turn a) := smooth_turn (k := 1) contDiff_snd ha

lemma turn_jet {a : Base → ℝ} (ha : ContDiff ℝ 1 a)
    (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet (turn a) ω s i =
      fderiv ℝ (fun y => a (s,y)) (nVec ω.1 ω.2) (axes ω i) •
        (Matrix2x2.J * Rot (a (s,nVec ω.1 ω.2))) := by
  let x := nVec ω.1 ω.2
  let v := axes ω i
  have hd := derivative (contDiff_slice ha s) x v
  have hg := derivative (contDiff_slice (turn_smooth ha) s) x v
  have he := hg.unique ((hd.cos.smul (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ V3))).add
    (hd.sin.smul (crossBL.hasFDerivAt.comp_hasDerivAt 0 (probe_deriv x v))))
  simp only [probe_zero,smul_zero,zero_add] at he
  rw [jet_raw (turn_smooth ha) ω s (turn_split (nVec ω.1 ω.2) _),he,
    block_add,block_smul,block_identity (axes_frame ω),block_add,block_smul,block_smul]
  have hb : block (axes ω) (crossBL v) = 0 := by
    have hh := quarter_jet ω s i
    rw [jet_raw quarter_smooth ω s (quarter_split _ _)] at hh
    change block (axes ω) (fderiv ℝ crossBL _ (axes ω i)) = 0 at hh
    rw [crossBL.hasFDerivAt.fderiv] at hh
    exact hh
  rw [hb,smul_zero,zero_add,cross_block ω]
  ext j k
  fin_cases j <;> fin_cases k <;> simp [Matrix2x2.J, Rot, x, v] <;> ring

def dAngle (a : Base → ℝ) (ω : ℝ × ℝ) (s : ℝ) : Plane :=
  project (axes ω) (grad (fun y => a (s,y)) (nVec ω.1 ω.2))

lemma cross_components (f : V3 → ℝ) (ω : ℝ × ℝ) :
    project (axes ω) (nVec ω.1 ω.2 ⨯₃ grad f (nVec ω.1 ω.2)) =
      Matrix2x2.J *ᵥ project (axes ω) (grad f (nVec ω.1 ω.2)) := by
  ext i
  fin_cases i <;>
    simp [axes,project,Matrix2x2.J,mulVec,dotProduct,Fin.sum_univ_two]
  · exact nVec_cross_dot_eθ _ _ _
  · exact nVec_cross_dot_eφ _ _ _

lemma parallel_jet (S : ScreenMetric) (ω : ℝ × ℝ) (s : ℝ) :
    angularJet S.Q ω s = rotationJet (S.angle (s,nVec ω.1 ω.2))
      (dAngle S.angle ω s) (skyBlock S.root ω s) (angularJet S.root ω s) := by
  have hr : ContDiff ℝ 1 S.root := S.root_C4.of_le (by norm_num)
  have ha : ContDiff ℝ 1 S.angle := S.angle_C3.of_le (by norm_num)
  have ht := turn_smooth ha
  have hq : ContDiff ℝ 1 S.Q := S.Q_C3.of_le (by norm_num)
  have he := congr_cap (T := fun _ => s+1) (ω := ω) hq (product_smooth ht hr)
    continuous_const (fun p _ => by
      rw [product_block, S.Q_block,show skyBlock (turn S.angle) p s = _ from
        turn_block p (S.angle (s,nVec p.1 p.2))]) (lt_add_one s)
  rw [he]
  funext i
  rw [product_jet ht hr,turn_jet ha,show skyBlock (turn S.angle) ω s = _ from
    turn_block ω (S.angle (s,nVec ω.1 ω.2)),rotationJet,dAngle,project,grad_dot]

end Angular
end
end NullPenrose.ShearedFit
