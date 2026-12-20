module

public import NullPenrose.Characteristic.MaxwellTrace

/-!
# Exterior derivative and divergence of the restricted two-form

Test the actual three-form on the ruling and an oriented angular
frame. The derivative of the cross product against its own direction
vanishes. Both equations will use the same conversion.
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

namespace EM

namespace TwoForm

variable (W : TwoForm)

lemma derivative_swap (y a b c : Event) :
    W.derivative y a c b = - W.derivative y a b c := by
  have he : (fun z => W.F z c b) = fun z => -W.F z b c :=
    funext fun z => W.skew z c b
  rw [← component_diff,← component_diff,he,fderiv_fun_neg]
  rfl

lemma divergence_entry (z : Base) (v : V3) :
    fderiv ℝ W.current z (0,v) ⬝ᵥ v =
      W.derivative (atH z) (horizontal v) ell (horizontal (crossProduct z.2 v)) := by
  let a := horizontal (crossProduct z.2 v)
  have hd := hasDerivAt_dot (along (W.current_C2.of_le (by norm_num)) z (0,v))
    (hasDerivAt_const (0:ℝ) v)
  rw [dotProduct_zero,add_zero] at hd
  have hf := (W.component ell a).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hh := along (hf.comp atH_smooth) z (0,v)
  rw [horizon_diff hf,W.component_diff] at hh
  apply hd.unique
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [W.current_dot]
  simp only [Function.comp_apply,axis,Prod.snd_add,Prod.smul_snd,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,cross_self,smul_zero,add_zero,a]

lemma density_derivative (s θ φ : ℝ) :
    HasDerivAt (fun t => W.density (t,nVec θ φ))
      (W.derivative (atH (s,nVec θ φ)) ell (horizontal (eθ θ φ)) (horizontal (eφ θ φ))) s := by
  have hf := (W.component (horizontal (eθ θ φ)) (horizontal (eφ θ φ))).of_le
    (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd := radial_deriv ((hf.comp atH_smooth).differentiable one_ne_zero (s,nVec θ φ))
  rw [radial,horizon_diff hf,W.component_diff] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t => W.density_eq t θ φ)

lemma conservation (s θ φ : ℝ) (h : W.ClosedAt (atH (s,nVec θ φ))) :
    HasDerivAt (fun t => W.density (t,nVec θ φ)) (jdiv W.current s θ φ) s := by
  have he := h ell (horizontal (eθ θ φ)) (horizontal (eφ θ φ))
    (ell_tan _) (frameS θ φ).hux (frameS θ φ).hvx
  rw [exterior,W.derivative_swap _ _ ell] at he
  refine (W.density_derivative s θ φ).congr_deriv ?_
  rw [jdiv,W.divergence_entry,W.divergence_entry,nVec_cross_eθ,nVec_cross_eφ,
    show horizontal (-eθ θ φ) = -horizontal (eθ θ φ) by simp [horizontal]]
  unfold derivative at he ⊢
  rw [map_neg]
  linarith only [he]

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
