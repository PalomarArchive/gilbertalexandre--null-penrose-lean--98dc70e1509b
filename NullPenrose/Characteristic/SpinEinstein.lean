module

public import NullPenrose.Characteristic.SpinHodge

/-!
# Einstein curvature in the two null directions

Pair symmetry writes the mixed Einstein contraction as the Gauss
section plus the trace of the mixed curvature. The two occurrences of
the product of the shape tensors cancel. In particular the free
transverse shear has no effect on the matter term entering the bound.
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

namespace Data

variable (D : Data)

def mixed (z : Base) (u : V3) : ℝ :=
  (D.curvature z ell (D.basis z u) other).2.2 ⬝ᵥ u

def einstein (z : Base) (u v : V3) : ℝ :=
  D.sectional z u v + (D.mixed z u + D.mixed z v)

def energy (ν : ℝ) (z : Base) :=
  D.intrinsic z + radial D.p z + D.theta z * D.p z -
    skyDiv D.flux z / D.volume z - D.flux z ⬝ᵥ D.W z / D.volume z + 3 * ν

lemma energy_cont (ν : ℝ) : Continuous (D.energy ν) :=
  ((((D.intrinsic_cont.add (radial_cont (D.p_C2.of_le (by norm_num)))).add
    (D.theta_C1.continuous.mul D.p_C2.continuous)).sub
    ((skyDiv_cont (D.flux_C2.of_le (by norm_num))).div D.volume_C2.continuous
      (fun z => (D.volume_pos z).ne'))).sub
    ((D.flux_C2.continuous.dotProduct D.hW.continuous).div D.volume_C2.continuous
      (fun z => (D.volume_pos z).ne'))).add continuous_const

lemma radial_second {z : Base} (hx : z.2 ∈ S2) {a : V3} (ha : a ⬝ᵥ z.2 = 0) :
    radial D.second z a =
      radial D.transShape z (D.frameE z a) + D.transShape z (D.V z a) := by
  rcases z with ⟨s,x⟩
  have hc := D.second_C2.differentiable (by norm_num)
  have hp := D.transShape_C2.differentiable (by norm_num)
  have he := D.frameE_C2.differentiable (by norm_num)
  have eq := (radial_deriv (hc (s,x))).unique
    ((radial_deriv (hp (s,x))).clm_comp (radial_deriv (he (s,x))))
  rw [eq, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    D.V_eq_derivative _ ha, plane_self (D.transShape_plane hx)]
  rfl

lemma radial_p {z : Base} {u v : V3} (F : Frame u v z.2) :
    radial D.p z =
      radial D.transShape z u ⬝ᵥ u + radial D.transShape z v ⬝ᵥ v := by
  rcases z with ⟨s,x⟩
  have hp := D.transShape_C2.differentiable (by norm_num)
  have h (a : V3) := hasDerivAt_dot ((radial_deriv (hp (s,x))).clm_apply
    (hasDerivAt_const s a)) (hasDerivAt_const s a)
  have hh := (h u).add (h v)
  simp only [map_zero, add_zero, dotProduct_zero] at hh
  exact (radial_deriv ((D.p_C2.differentiable (by norm_num)) (s,x))).unique
    (hh.congr_of_eventuallyEq (Eventually.of_forall (fun _ => Screen.tr_eq F _)))

lemma w_inv (z : Base) (a : V3) : D.W z ⬝ᵥ D.invE z a = D.w z ⬝ᵥ a := by
  rw [w, dual_dot, dotProduct_comm]

lemma radial_second_trace {z : Base} (hz : D.Tube z) {u v : V3} (F : Frame u v z.2) :
    radial D.second z (D.invE z u) ⬝ᵥ u + radial D.second z (D.invE z v) ⬝ᵥ v =
    radial D.p z + D.mixedTrace z := by
  rw [D.radial_second hz.1 ((D.invE_plane hz.1).tangent _),
    D.radial_second hz.1 ((D.invE_plane hz.1).tangent _), D.frame_inv hz F.hux,
    D.frame_inv hz F.hvx, D.V_inv, D.V_inv, D.radial_p F, mixedTrace, Screen.tr_eq F]
  simp only [ContinuousLinearMap.comp_apply, add_dotProduct]
  ring

lemma mixed_trace {z : Base} (hz : D.Tube z) {u v : V3} (F : Frame u v z.2) :
    D.mixed z u + D.mixed z v = radial D.p z + D.mixedTrace z -
      skyDiv D.flux z / D.volume z - D.flux z ⬝ᵥ D.W z / D.volume z := by
  rw [mixed, mixed, basis, basis,
    D.R_lan hz.1 ((D.invE_plane hz.1).tangent _) F.hux,
    D.R_lan hz.1 ((D.invE_plane hz.1).tangent _) F.hvx, D.w_inv, D.w_inv,
    D.flux_square hz.1, F.dot_eq (D.w z) (D.w z), D.w_tan hz.1]
  linarith only [D.radial_second_trace hz F, D.connection_trace hz F]

theorem energy_eq {z : Base} (hz : D.Tube z) {u v : V3} (F : Frame u v z.2) (ν : ℝ) :
    D.energy ν z = D.einstein z u v + 3 * ν := by
  rw [energy, einstein, D.gauss hz F, D.mixed_trace hz F]
  ring

end Data

end Horizon

end

end NullPenrose.ShearedFit
