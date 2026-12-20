module

public import NullPenrose.Characteristic.SpinConnection
public import NullPenrose.ShearedComplete.AngularMetric

/-!
# The angular part of the first structure equations

Restriction of the optical coframe to the sphere is the original
parallel coframe, including at the moving graph. The torsion identity
below uses the Fréchet derivatives of that restriction at fixed affine
time. No extension of the polar axes through their singularities occurs.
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

open Angular

namespace Data

variable (D : Data)

lemma frame_block (ω : ℝ × ℝ) (s : ℝ) : skyBlock D.frameE ω s = skyBlock D.Q ω s := by
  change block (axes ω) (Tensor.adjugate _ (D.polar.C _)) = _
  rw [block_adjugate (axes_frame ω)]
  exact (congrArg adj (D.C_block ω s)).trans (adj_adj _)

lemma frame_restrict {x : V3} (hx : x ∈ S2) (s : ℝ) :
    D.frameE (s,x) = tangentPart x (D.Q (s,x)) := by
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  rw [← plane_tangentPart (D.frameE_plane (z := (s,nVec θ φ)) hx)]
  exact Angular.tangent_ext (axes_frame (θ,φ)) (D.frame_block (θ,φ) s)

lemma frame_jet (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    block (axes ω) (fderiv ℝ D.frameE (s,nVec ω.1 ω.2) (0,axes ω i)) = D.polar.d ω s i := by
  have he : ContDiff ℝ 1 D.frameE := D.frameE_C2.of_le (by norm_num)
  have hq : ContDiff ℝ 1 D.Q := D.smooth.of_le (by norm_num)
  have hh := congr_cap (T := fun _ => s+1) (ω := ω) he hq continuous_const
    (fun p _ => D.frame_block p s) (lt_add_one s)
  rw [D.polar_jet, ← hh, jet_raw he ω s (split_restrict (nVec_dot_self _ _) _)]
  exact congrArg (block (axes ω)) (fderiv_slice (he.differentiable one_ne_zero _) _).symm

lemma eta_spin (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2))) (i : Fin 2) :
    D.eta (s,nVec ω.1 ω.2) (axes ω i) =
    Parallel.spin (E (D.polar.X ω) s) (D.polar.d ω s) i := by
  have F := axes_frame ω
  have h := Screen.connection_eq F (D.polar.realize ω s hs) (D.polar.d ω s)
    (Screen.columns D.polar.C (s,nVec ω.1 ω.2)) (Screen.columns_jet D.polar.C_C2 s F)
  rw [← D.polar.q_det ω hs] at h
  change Screen.iota (axes ω) (D.H (s,nVec ω.1 ω.2)) = _ at h
  rw [Parallel.spin, ← h, eta]
  fin_cases i
  · exact turn_left F _
  · exact turn_right F _

def screenDerivative (z : Base) (v w : V3) :=
  tproj z.2 (fderiv ℝ D.frameE z (0,v) w) +
    D.eta z v • crossProduct z.2 (D.frameE z w)

lemma screen_tan {z : Base} (hx : z.2 ∈ S2) (v w : V3) :
    D.screenDerivative z v w ⬝ᵥ z.2 = 0 := by
  rw [screenDerivative, add_dotProduct, smul_dotProduct, turn_tan, smul_zero, add_zero]
  exact tproj_tangent hx _

lemma frame_cross (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2)))
    (j k : Fin 2) :
    crossProduct (nVec ω.1 ω.2) (D.frameE (s,nVec ω.1 ω.2) (axes ω k)) ⬝ᵥ axes ω j =
    (Matrix2x2.J * E (D.polar.X ω) s) j k := by
  have he (i : Fin 2) : D.frameE (s,nVec ω.1 ω.2) (axes ω k) ⬝ᵥ axes ω i =
      E (D.polar.X ω) s i k := congrArg (fun M : M2 => M i k) (D.polar.block_E ω hs)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j
  · erw [turn_left (axes_frame ω), he]
    simp [Matrix2x2.J]
  · erw [turn_right (axes_frame ω), he]
    simp [Matrix2x2.J]

lemma screen_entry (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2)))
    (i j k : Fin 2) :
    D.screenDerivative (s,nVec ω.1 ω.2) (axes ω i) (axes ω k) ⬝ᵥ axes ω j =
    Parallel.derivative (E (D.polar.X ω) s) (D.polar.d ω s) i j k := by
  have hj :
      fderiv ℝ D.frameE (s,nVec ω.1 ω.2) (0,axes ω i) (axes ω k) ⬝ᵥ axes ω j =
      D.polar.d ω s i j k := congrArg (fun M : M2 => M j k) (D.frame_jet ω s i)
  simp only [screenDerivative, add_dotProduct, smul_dotProduct, smul_eq_mul,
    tproj_dot_tan (Screen.tangent (axes_frame ω) j), hj, D.eta_spin ω hs, D.frame_cross ω hs]
  rfl

lemma screen_axes (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (D.T (nVec ω.1 ω.2)))
    (i k : Fin 2) :
    D.screenDerivative (s,nVec ω.1 ω.2) (axes ω i) (axes ω k) =
    D.screenDerivative (s,nVec ω.1 ω.2) (axes ω k) (axes ω i) := by
  have he := (det_E_pos (D.polar.X ω) hs.1).ne'
  apply Horizon.tangent_ext (axes_frame ω) (D.screen_tan (z := (s,nVec ω.1 ω.2)) (nVec_dot_self _ _) _ _)
    (D.screen_tan (z := (s,nVec ω.1 ω.2)) (nVec_dot_self _ _) _ _)
  · rw [D.screen_entry ω hs, D.screen_entry ω hs, Parallel.derivative_symm he]
  · rw [D.screen_entry ω hs, D.screen_entry ω hs, Parallel.derivative_symm he]

lemma screen_expand (z : Base) (a b c d : ℝ) (u v : V3) :
    D.screenDerivative z (a • u + b • v) (c • u + d • v) =
      (a*c) • D.screenDerivative z u u + (a*d) • D.screenDerivative z u v +
      (b*c) • D.screenDerivative z v u + (b*d) • D.screenDerivative z v v := by
  have e : ((0, a • u + b • v) : Base) = a • ((0,u) : Base) + b • ((0,v) : Base) := by simp
  simp only [screenDerivative, eta, e, ← tangentMap_apply, map_add, map_smul,
    add_apply, smul_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
  module

lemma screen_symm {z : Base} (hz : D.Tube z) {a b : V3} (ha : a ⬝ᵥ z.2 = 0)
    (hb : b ⬝ᵥ z.2 = 0) : D.screenDerivative z a b = D.screenDerivative z b a := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  have F := axes_frame (θ,φ)
  rw [decompose F ha, decompose F hb, D.screen_expand, D.screen_expand]
  erw [D.screen_axes (θ,φ) hz.2 0 1]
  module

end Data

end Horizon

end

end NullPenrose.ShearedFit
