module

public import NullPenrose.ShearedComplete.AxisFocus

/-!
# Both components of the Ricci current for the polynomial screen

The ambient connection projects a constant vector onto the tangent
plane. On the equator the angular jets of both metric and velocity
vanish, leaving an explicit nonzero meridional and azimuthal current.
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
open Polar FiniteInequality


namespace AxisSheet

def center : ℝ × ℝ := (π/2,π)

def W (z : Base) : V3 := tproj z.2 (axes center 0 + axes center 1)

lemma W_smooth : ContDiff ℝ 1 W := contDiff_tproj contDiff_snd contDiff_const

lemma W_tangent {x : V3} (hx : x ∈ S2) (s : ℝ) : W (s,x) ⬝ᵥ x = 0 :=
  tproj_tangent hx _

lemma W_radial (s : ℝ) (x : V3) : radial W (s,x) = 0 :=
  (radial_deriv (W_smooth.differentiable one_ne_zero (s,x))).unique
    (hasDerivAt_const s (tproj x (axes center 0 + axes center 1)))

lemma W_components (s : ℝ) (i : Fin 2) :
    project (axes center) (W (s,nVec center.1 center.2)) i = 1 := by
  have F := axes_frame center
  rw [W,project_tangent F,project_add,Pi.add_apply,project,project,
    Tensor.unit F,Tensor.unit F]
  fin_cases i <;> simp [Matrix.one_apply]

lemma center_vertical (a b : ℝ) :
    Angular.Split (nVec center.1 center.2) (form a b) := by
  constructor
  · intro w hw
    have h : vertical (nVec center.1 center.2) = 0 := by
      ext i
      fin_cases i <;> simp [vertical_apply,center,nVec]
    simp only [form,_root_.add_apply,_root_.smul_apply,h,
      ContinuousLinearMap.id_apply,smul_zero,add_zero,dotProduct_comm _ w,dotProduct_smul,hw]
  · intro w hw
    have h : vertical w ⬝ᵥ nVec center.1 center.2 = 0 := by
      simp [vertical_apply,center,nVec,dotProduct,Fin.sum_univ_three]
    simp [form,add_dotProduct,smul_dotProduct,hw,h]

lemma angular_zero {M : Base → Endo} (hM : ContDiff ℝ 1 M) (s : ℝ) (a b : ℝ)
    (hm : ∀ x, M (s,x) = form a b) : angularJet M center s = 0 := by
  have hs : Angular.Split (nVec center.1 center.2) (M (s,nVec center.1 center.2)) := by
    rw [hm]
    exact center_vertical _ _
  funext i
  rw [Angular.jet_raw hM center s hs i,show (fun x => M (s,x)) = fun _ => form a b
      from funext hm, fderiv_const_apply]
  ext j k
  simp [block]

lemma beta_zero (s : ℝ) : metric.beta center s = 0 := by
  have hg : angularJet q center s = 0 :=
    angular_zero (q_smooth.of_le (by norm_num)) s (g 1 s) ((s-1)^2) fun _ => rfl
  have hv : angularJet (radial q) center s = 0 := by
    apply angular_zero (radial_C1 (q_smooth.of_le (by norm_num))) s (v 1 s) (2*(s-1))
    intro x
    rw [radial_q]
  have hd : metric.dB center s = 0 := by
    change shapeJet _ _ (angularJet q center s) (angularJet (radial q) center s) = 0
    funext i
    simp [shapeJet,hg,hv]
  have hc : metric.Γ center s = 0 := by
    change leviCivita _ (angularJet q center s) = 0
    funext i
    ext j k
    simp [leviCivita,hg]
  ext i
  simp [ScreenMetric.beta,codazzi,covariantShape,hd,hc]

theorem current_pos (s : ℝ) (hs : s ∈ Icc 0 1) (i : Fin 2) :
    0 < metric.Jm W center s i := by
  have ht : 0 < Matrix.trace (metric.B center s) := by
    rw [shape center hs,trace_diag]
    exact add_pos (rate_pos (meridian center) hs) (rate_pos azimuth hs)
  dsimp only [ScreenMetric.Jm]
  rw [W_radial,beta_zero,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,W_components,
    mul_one,project,zero_dotProduct,zero_add]
  exact ht

end AxisSheet


end

end NullPenrose.ShearedFit
