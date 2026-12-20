module

public import NullPenrose.ShearedComplete.MetricRoot

/-!
# Removing the angular velocity of the square-root coframe

The skew part of the radial logarithmic derivative is a scalar. Integrate
its negative from the moving graph and rotate by that angle. This is a
global construction on the tangent bundle using the oriented quarter-turn.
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

lemma cross_block (ω : ℝ × ℝ) :
    block (axes ω) (crossBL (nVec ω.1 ω.2)) = Matrix2x2.J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix2x2.J, block, axes, crossBL_apply, nVec_cross_eθ, nVec_cross_eφ,
      eθ_dot_self, eφ_dot_self, (frameS ω.1 ω.2).huv,
      dotProduct_comm (eφ ω.1 ω.2) (eθ ω.1 ω.2)]

def orientedTurn (x : V3) (a : ℝ) : Endo :=
  cos a • ContinuousLinearMap.id ℝ V3 + sin a • crossBL x

lemma turn_block (ω : ℝ × ℝ) (a : ℝ) :
    block (axes ω) (orientedTurn (nVec ω.1 ω.2) a) = Rot a := by
  rw [orientedTurn,block_add,block_smul,block_smul,block_identity (axes_frame ω),cross_block]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Rot,Matrix2x2.J]

lemma smooth_turn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ∞}
    {x : X → V3} {a : X → ℝ} (hx : ContDiff ℝ k x) (ha : ContDiff ℝ k a) :
    ContDiff ℝ k (fun z => orientedTurn (x z) (a z)) :=
  (ha.cos.smul contDiff_const).add (ha.sin.smul (crossBL.contDiff.comp hx))

lemma smooth_radial_integral {T : V3 → ℝ} {f : Base → ℝ} {k : ℕ∞}
    (ht : ContDiff ℝ k T) (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun z : Base => ∫ t in T z.2..z.1, f (t,z.2)) := by
  have hi := segment_smooth (k := k) (f := fun z t => f (segment T z t))
    (hf.comp (smooth_segment ht))
  convert (contDiff_fst.sub (ht.comp contDiff_snd)).mul hi using 1
  funext z
  symm
  rcases z with ⟨s,x⟩
  change (s - T x) * (∫ t in (0:ℝ)..1, f (T x + (s - T x) * t,x)) =
    ∫ t in T x..s, f (t,x)
  by_cases he : s = T x
  · simp [he]
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun t => f (t,x)) (sub_ne_zero.mpr he) (T x)
  simp only [mul_one,sub_add_cancel,mul_zero,zero_add,smul_eq_mul] at h
  simp_rw [add_comm (T x) ((s - T x) * _), h]
  exact mul_inv_cancel_left₀ (sub_ne_zero.mpr he) _

lemma radial_integral_deriv {T : V3 → ℝ} {f : Base → ℝ} (hf : Continuous f)
    (x : V3) (s : ℝ) :
    HasDerivAt (fun t => ∫ r in T x..t, f (r,x)) (f (s,x)) s := by
  have hc : Continuous (fun t => f (t,x)) := hf.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter) hc.continuousAt

namespace ScreenMetric

variable (S : ScreenMetric)

def rootInverse (z : Base) : Endo :=
  (1 / S.volume z) • Tensor.adjugate z.2 (S.root z)

def rootMotion (z : Base) : Endo :=
  (tangentPart z.2 (radial S.root z)).comp (S.rootInverse z)

def speed (z : Base) : ℝ := Screen.tr z.2 ((crossBL z.2).comp (S.rootMotion z)) / 2

def angle (z : Base) : ℝ := ∫ s in S.T z.2..z.1, S.speed (s,z.2)

def Q (z : Base) : Endo := (orientedTurn z.2 (S.angle z)).comp (S.root z)

lemma inverse_C4 : ContDiff ℝ 4 S.rootInverse :=
  (contDiff_const.div S.volume_C4 (fun z => (S.volume_pos z).ne')).smul
    (smooth_adjugate contDiff_snd S.root_C4)

lemma motion_C3 : ContDiff ℝ 3 S.rootMotion :=
  (smooth_tangentPart contDiff_snd (radial_smooth (k := 3) S.root_C4)).clm_comp
    (S.inverse_C4.of_le (by norm_num))

lemma speed_C3 : ContDiff ℝ 3 S.speed :=
  (Screen.tr_smooth contDiff_snd
    ((crossBL.contDiff.comp contDiff_snd).clm_comp S.motion_C3)).div_const _

lemma angle_C3 : ContDiff ℝ 3 S.angle :=
  smooth_radial_integral (k := 3) S.time S.speed_C3

lemma Q_C3 : ContDiff ℝ 3 S.Q :=
  (smooth_turn (k := 3) contDiff_snd S.angle_C3).clm_comp (S.root_C4.of_le (by norm_num))

lemma angle_deriv (x : V3) (s : ℝ) :
    HasDerivAt (fun t => S.angle (t,x)) (S.speed (s,x)) s :=
  radial_integral_deriv (T := S.T) S.speed_C3.continuous x s

lemma angle_graph (x : V3) : S.angle (S.T x,x) = 0 := intervalIntegral.integral_same

lemma inverse_tangent {x : V3} (hx : x ∈ S2) (s : ℝ) (v : V3) :
    S.rootInverse (s,x) v ⬝ᵥ x = 0 := by
  rw [rootInverse, _root_.smul_apply, smul_dotProduct, adj_tangent hx, smul_zero]

lemma motion_tangent {x : V3} (hx : x ∈ S2) (s : ℝ) (v : V3) :
    S.rootMotion (s,x) v ⬝ᵥ x = 0 := by
  rw [rootMotion, ContinuousLinearMap.comp_apply,tangentPart_apply,tproj_tangent hx]

variable (ω : ℝ × ℝ) {s : ℝ}

lemma inverse_block (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    skyBlock S.rootInverse ω s = inverse (skyBlock S.root ω s) := by
  rw [inverse, S.root_volume ω hs, skyBlock, rootInverse, block_smul, one_div,
    block_adjugate (axes_frame ω)]
  rfl

lemma motion_block (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    skyBlock S.rootMotion ω s =
      skyBlock (radial S.root) ω s * inverse (skyBlock S.root ω s) := by
  rw [← S.inverse_block ω hs, skyBlock, rootMotion, block_comp (axes_frame ω) _ _
    (fun _ => S.inverse_tangent (nVec_dot_self _ _) _ _),block_tangentPart (axes_frame ω)]
  rfl

lemma speed_eq (hs : s ∈ Icc 0 (S.T (nVec ω.1 ω.2))) :
    let H := skyBlock (radial S.root) ω s * inverse (skyBlock S.root ω s)
    S.speed (s,nVec ω.1 ω.2) = (H 0 1 - H 1 0) / 2 := by
  dsimp only
  rw [← S.motion_block ω hs, speed, tr_block (axes_frame ω),
    block_comp (axes_frame ω) _ _ (fun _ => S.motion_tangent (nVec_dot_self _ _) _ _),
    cross_block, skyBlock,Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp [Matrix2x2.J]
  ring

lemma Q_block (s : ℝ) :
    skyBlock S.Q ω s = Rot (S.angle (s,nVec ω.1 ω.2)) * skyBlock S.root ω s := by
  rw [skyBlock,Q,block_comp (axes_frame ω) _ _
    (fun _ => S.root_tangent (nVec_dot_self _ _) _ _),turn_block]
  rfl

end ScreenMetric


end

end NullPenrose.ShearedFit
