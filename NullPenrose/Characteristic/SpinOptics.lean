module

public import NullPenrose.Characteristic.SpinSphere

/-!
# Optical fields of the spacetime collar

The intrinsic coframe, torsion one-form and transverse shape are free
fields. The transverse shape may have either trace and arbitrary shear.
The map `frameE` is the projected optical coframe on the physical tube.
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

structure Data extends FiniteCoframe where
  W : Base → V3
  P : Base → Endo
  hW : ContDiff ℝ 2 W
  hP : ContDiff ℝ 2 P

namespace Data

variable (D : Data)

def frameE := D.polar.Eamb
def invE := D.polar.inv
def V := D.polar.velocity
def shape := D.polar.A
def volume := D.polar.q
def theta (z : Base) := Screen.tr z.2 (D.shape z)
def twist (z : Base) := tproj z.2 (D.W z)
def w (z : Base) := dual (D.invE z) (D.W z)
def transShape (z : Base) :=
  tangentPart z.2 ((1/2 : ℝ) • (D.P z + dual (D.P z)))
def p (z : Base) := Screen.tr z.2 (D.transShape z)
def H := D.polar.fittedOptics.H
def flux := D.polar.fittedOptics.J D.W
def eta (z : Base) (v : V3) := crossProduct z.2 (D.H z) ⬝ᵥ v

lemma frameE_C2 : ContDiff ℝ 2 D.frameE := D.polar.Eamb_C2
lemma invE_C2 : ContDiff ℝ 2 D.invE := D.polar.inv_C2
lemma V_C1 : ContDiff ℝ 1 D.V := D.polar.velocity_C1
lemma shape_C1 : ContDiff ℝ 1 D.shape := D.polar.A_C1
lemma volume_C2 : ContDiff ℝ 2 D.volume := D.polar.q_C2
lemma volume_pos (z : Base) : 0 < D.volume z := D.polar.q_pos z
lemma theta_C1 : ContDiff ℝ 1 D.theta := Screen.tr_smooth contDiff_snd D.shape_C1
lemma twist_C2 : ContDiff ℝ 2 D.twist := contDiff_tproj contDiff_snd D.hW
lemma w_C2 : ContDiff ℝ 2 D.w := (smooth_dual D.invE_C2).clm_apply D.hW
lemma transShape_C2 : ContDiff ℝ 2 D.transShape :=
  smooth_tangentPart contDiff_snd ((contDiff_const (c := (1/2:ℝ))).smul (D.hP.add (smooth_dual D.hP)))
lemma p_C2 : ContDiff ℝ 2 D.p := Screen.tr_smooth contDiff_snd D.transShape_C2
lemma H_C1 : ContDiff ℝ 1 D.H :=
  Screen.flux_smooth contDiff_snd (D.polar.C_C2.of_le (by norm_num))
    (D.volume_C2.of_le (by norm_num)) (fun z => (D.volume_pos z).ne')
    (Screen.columns_smooth D.polar.C_C2)
lemma flux_C2 : ContDiff ℝ 2 D.flux :=
  Screen.star_smooth contDiff_snd D.polar.C_C2 D.volume_C2
    (fun z => (D.volume_pos z).ne') D.hW
lemma eta_C1 (v : V3) : ContDiff ℝ 1 (fun z => D.eta z v) :=
  contDiff_dot (cross_smooth contDiff_snd D.H_C1) contDiff_const

section Plane

variable {z : Base} (hx : z.2 ∈ S2)
include hx

lemma frameE_plane : PlaneMap z.2 (D.frameE z) := plane_project hx _
lemma invE_plane : PlaneMap z.2 (D.invE z) := plane_smul (plane_project hx _) _
lemma V_plane : PlaneMap z.2 (D.V z) := plane_project hx _
lemma shape_plane : PlaneMap z.2 (D.shape z) := plane_comp (D.V_plane hx) (D.invE_plane hx)
lemma transShape_plane : PlaneMap z.2 (D.transShape z) := plane_project hx _
lemma twist_tan : D.twist z ⬝ᵥ z.2 = 0 := tproj_tangent hx _
lemma w_tan : D.w z ⬝ᵥ z.2 = 0 := (plane_dual (D.invE_plane hx)).tangent _
lemma H_tan : D.H z ⬝ᵥ z.2 = 0 := Screen.flux_tan hx _ _ _
lemma flux_tan : D.flux z ⬝ᵥ z.2 = 0 := Screen.star_tan hx _ _ _

omit hx in
lemma transShape_symm (a b : V3) : D.transShape z a ⬝ᵥ b = D.transShape z b ⬝ᵥ a := by
  have he (u v : V3) : tproj z.2 u ⬝ᵥ v = u ⬝ᵥ tproj z.2 v := by
    simp [tproj, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_comm z.2 v, mul_comm]
  simp only [transShape, tangentPart_apply, he, smul_apply, add_apply, smul_dotProduct,
    add_dotProduct, dual_dot]
  rw [add_comm]

end Plane

def Tube (z : Base) : Prop := z ∈ tube D.T

section Physical

variable {z : Base} (hz : D.Tube z)
include hz

lemma det_frameE : Screen.det z.2 (D.frameE z) = D.volume z := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  rw [map_det (axes_frame (θ,φ)) (D.frameE_plane hz.1)]
  exact (congrArg Matrix.det (D.polar.block_E (θ,φ) hz.2)).trans
    (D.polar.q_det (θ,φ) hz.2).symm

lemma inv_frame {v : V3} (hv : v ⬝ᵥ z.2 = 0) : D.invE z (D.frameE z v) = v := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let ω := (θ,φ)
  have he := D.frameE_plane hz.1
  refine map_one (axes_frame ω) (plane_comp (D.invE_plane hz.1) he) ?_ hv
  rw [block_comp (axes_frame ω) _ _ (fun _ => he.tangent _)]
  change block _ (D.polar.inv _) * block _ (D.polar.Eamb _) = _
  rw [D.polar.block_inv ω hz.2, D.polar.block_E ω hz.2]
  exact inverse_left _ (det_E_pos _ hz.2.1).ne'

lemma frame_inv {v : V3} (hv : v ⬝ᵥ z.2 = 0) : D.frameE z (D.invE z v) = v := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let ω := (θ,φ)
  have hi := D.invE_plane hz.1
  refine map_one (axes_frame ω) (plane_comp (D.frameE_plane hz.1) hi) ?_ hv
  rw [block_comp (axes_frame ω) _ _ (fun _ => hi.tangent _)]
  change block _ (D.polar.Eamb _) * block _ (D.polar.inv _) = _
  rw [D.polar.block_inv ω hz.2, D.polar.block_E ω hz.2]
  exact inverse_right _ (det_E_pos _ hz.2.1).ne'

lemma w_dot {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    D.w z ⬝ᵥ D.frameE z v = D.W z ⬝ᵥ v := by
  rw [w, dual_dot, D.inv_frame hz hv, dotProduct_comm]

lemma V_eq {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    D.V z v = D.shape z (D.frameE z v) := by
  change _ = D.V z (D.invE z _)
  rw [D.inv_frame hz hv]

lemma shape_dual : dual (D.shape z) = D.shape z := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let ω := (θ,φ)
  apply map_dual (axes_frame ω) (D.shape_plane hz.1)
  have hc (i j : Fin 2) : Continuous (fun t =>
      block (axes ω) (D.shape (t,nVec θ φ)) i j) := block_cont D.shape_C1.continuous ω i j
  have hf : block (axes ω) (D.shape (s,nVec θ φ)) 1 0 =
      block (axes ω) (D.shape (s,nVec θ φ)) 0 1 := by
    refine close_eq (D.pencil ω).time (hc 1 0).continuousOn
      (hc 0 1).continuousOn (fun t ht => ?_) hz.2
    dsimp only [shape]
    erw [D.polar.block_A ω (Ioo_subset_Icc_self ht)]
    exact expansion_symm ht
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact hf
  · exact hf.symm
  · rfl

lemma shape_symm (a b : V3) : D.shape z a ⬝ᵥ b = D.shape z b ⬝ᵥ a := by
  rw [← dual_dot, D.shape_dual hz]

end Physical

end Data

end Horizon

end

end NullPenrose.ShearedFit
