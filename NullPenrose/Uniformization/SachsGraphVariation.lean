module

public import NullPenrose.Uniformization.SachsGraphSpeed

/-!
# Affine variation of the raised height gradient

The lowering equation gives the derivative of the inverse metric on
the tangent space. The derivative of the raised height therefore has
a lapse-gradient term and twice the negative mixed shear applied to
the height gradient.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

open Transport.Mixed (speed)

def changeGrad (X : Fields) (D : Gauge) (O : Observer) (s : ℝ) (y : V3) :=
  Z X D O s y - (2:ℝ) • flow X (D.tilted O s) y

lemma changeGrad_smooth (X : Fields) (D : Gauge) (O : Observer) {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ 1 (changeGrad X D O s) :=
  (Z_smooth X D O hs).sub ((contDiff_const (c := (2:ℝ))).smul (flow_smooth (D.tilted_smooth O hs) X))

variable {X : Fields} {p : Ex} {a s : ℝ} {D : Gauge} {O : Observer}
    (Y : Smooth.Orders X) (h : X.Kinematics p a)
    (hd : SkyFamily.Covers D O a) (hc : ContDiff ℝ 4 D.chart)

include Y h hd

lemma grad_lower (hs : 0 ≤ s) (x : Sph) :
    metric X (D.tilted O s (pt x)) (pt x) (grad X (D.tilted O s) (pt x)) =
      tgrad (D.tilted O s) (pt x) :=
  (raised Y h (D.tilted_smooth O hs) (hd.above hs)).lower x

lemma grad_tan (hs : 0 ≤ s) (x : Sph) :
    grad X (D.tilted O s) (pt x) ⬝ᵥ pt x = 0 :=
  (raised Y h (D.tilted_smooth O hs) (hd.above hs)).tangent x

lemma flow_tan (hs : 0 ≤ s) (x : Sph) : flow X (D.tilted O s) (pt x) ⬝ᵥ pt x = 0 :=
  strain_tan Y h (hd.above hs x) x _

lemma changeGrad_tan (hs : 0 ≤ s) (x : Sph) :
    changeGrad X D O s (pt x) ⬝ᵥ pt x = 0 := by
  rw [changeGrad,sub_dotProduct,smul_dotProduct,Z_tan Y h hd hs,flow_tan Y h hd hs,
    smul_zero,sub_zero]

lemma changeGrad_lower (hs : 0 ≤ s) (x : Sph) :
    metric X (D.tilted O s (pt x)) (pt x) (changeGrad X D O s (pt x)) =
      β D O s (pt x) - velocity X (D.tilted O s (pt x)) (pt x)
        (grad X (D.tilted O s) (pt x)) := by
  rw [changeGrad,map_sub,map_smul,Z_lower Y h hd hs,flow,strain_lower Y h (hd.above hs x),
    smul_smul,mul_one_div,div_self (by norm_num : (2:ℝ) ≠ 0),one_smul]

include hc

theorem grad_deriv (hs : 0 < s) (x : Sph) :
    HasDerivAt (fun t => grad X (D.tilted O t) (pt x))
      (speed O D s (pt x) • changeGrad X D O s (pt x)) s := by
  let v := ShearedFit.radial (fun z : Base3 => grad X (D.tilted O z.1) z.2) (s,pt x)
  have hv : HasDerivAt (fun t => grad X (D.tilted O t) (pt x)) v s :=
    radial_deriv ((tilted_grad_joint O X hc hs (pt x)).differentiableAt (by norm_num))
  have ht : v ⬝ᵥ pt x = 0 := by
    have hdv := hasDerivAt_dot hv (hasDerivAt_const s (pt x))
    rw [dotProduct_zero,add_zero] at hdv
    refine hdv.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds hs] with t ht
    exact grad_tan Y h hd ht.le x
  have hm := (metric_radial X (D.tilted O s (pt x)) (pt x)).scomp s
    (D.affine_speed O s (pt x))
  have hi := (hm.clm_apply hv).unique ((height_deriv D O hs (pt x)).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact grad_lower Y h hd ht.le x))
  refine hv.congr_deriv (metric_ext Y h (hd.above hs.le x) ht ?_ ?_)
  · rw [smul_dotProduct,changeGrad_tan Y h hd hs.le,smul_zero]
  rw [map_smul,changeGrad_lower Y h hd hs.le,smul_sub,eq_sub_iff_add_eq,add_comm]
  exact hi

omit Y h hd hc in
lemma changeGrad_div (X : Fields) (D : Gauge) (O : Observer) (hs : 0 ≤ s) (x : Sph) :
    Rest.divergence (changeGrad X D O s) (pt x) =
      Rest.divergence (Z X D O s) (pt x) - 2 * Rest.divergence (flow X (D.tilted O s)) (pt x) := by
  have hz := (Z_smooth X D O hs).differentiable one_ne_zero (pt x)
  have hf := (flow_smooth (D.tilted_smooth O hs) X).differentiable one_ne_zero (pt x)
  have he : changeGrad X D O s =
      Z X D O s + -(flow X (D.tilted O s) + flow X (D.tilted O s)) := by
    ext1 y
    rw [changeGrad,two_smul,sub_eq_add_neg]
    rfl
  rw [he,divergence_add hz (hf.add hf).neg,divergence_neg,divergence_add hf hf]
  ring

omit hc in
lemma variation_div (hs : 0 ≤ s) (x : Sph) :
    Rest.divergence (fun y => speed O D s y • changeGrad X D O s y) (pt x) =
      speed O D s (pt x) *
        (Rest.divergence (Z X D O s) (pt x) - 2 * Rest.divergence (flow X (D.tilted O s)) (pt x) +
          β D O s (pt x) ⬝ᵥ changeGrad X D O s (pt x)) := by
  have hα := Transport.Mixed.speed_diff O D hs (pt x)
  have ht := changeGrad_tan Y h hd hs x
  rw [div_smul hα ((changeGrad_smooth X D O hs).differentiable one_ne_zero _) ht,
    changeGrad_div X D O hs,Transport.Mixed.log_derivative hα (inv_ne_zero
      (D.scale_pos O s (pt x)).ne'),tangent_at _ ht,β,mul_add]

theorem gradDiv_deriv (hs : 0 < s) (x : Sph) :
    HasDerivAt (fun t => Rest.divergence (grad X (D.tilted O t)) (pt x))
      (speed O D s (pt x) *
        (Rest.divergence (Z X D O s) (pt x) - 2 * Rest.divergence (flow X (D.tilted O s)) (pt x) +
          β D O s (pt x) ⬝ᵥ changeGrad X D O s (pt x))) s := by
  rw [← variation_div Y h hd hs.le x]
  exact divergence_deriv (F := fun t => grad X (D.tilted O t))
    (tilted_grad_joint O X hc hs) ((Transport.Mixed.speed_diff O D hs.le _).fun_smul
    ((changeGrad_smooth X D O hs.le).differentiable one_ne_zero _)) (grad_deriv Y h hd hc hs)

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
