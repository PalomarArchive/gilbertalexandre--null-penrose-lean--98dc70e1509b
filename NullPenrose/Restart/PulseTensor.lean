module

public import NullPenrose.Restart.PulseProfiles
public import NullPenrose.ShearedComplete.IntrinsicGauss
public import NullPenrose.ShearedComplete.MetricEndpoint

/-!
# Conformal metrics and their radial and angular jets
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


namespace RN


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

def conformalTensor (f : Scalar) (δ k : ℝ) (z : Base) :=
  (k * atSheet f δ z) • ContinuousLinearMap.id ℝ V3

section

variable {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) (δ k : ℝ)

theorem tensor_block (f : Scalar) (η : Angle) (s : ℝ) :
    skyBlock (conformalTensor f δ k) η s =
      (k * f (δ, (sky η) 2) (s/δ)) • (1:M2) := by
  rw [skyBlock,conformalTensor,block_smul,block_identity (axes_frame η)]
  rfl

include hf

theorem tensor_smooth : ContDiff ℝ ∞ (conformalTensor f δ k) :=
  (contDiff_const.mul (sheet_smooth hf δ)).smul contDiff_const

theorem tensor_radial :
    radial (conformalTensor f δ k) = conformalTensor (dy f) δ (k/δ) := by
  ext1 z
  obtain ⟨s,u⟩ := z
  have h := ((sheet_diff hf δ u s).const_mul k).smul_const (ContinuousLinearMap.id ℝ V3)
  have hd := radial_deriv ((tensor_smooth hf δ k).differentiable (by simp) (s,u))
  refine (hd.unique h).trans ?_
  rw [conformalTensor,atSheet]
  congr 1
  ring

theorem tensor_jet (η : Angle) (s : ℝ) (i : Fin 2) :
    angularJet (conformalTensor f δ k) η s i =
      (k * dx f (δ,(sky η) 2) (s/δ) * axes η i 2) • (1:M2) := by
  have hx : Angular.Split (sky η) (conformalTensor f δ k (s,sky η)) := by
    constructor
    · intro v hv
      simp [conformalTensor,smul_dotProduct,dotProduct_comm (sky η) v,hv]
    · intro v hv
      simp [conformalTensor,smul_dotProduct,hv]
  have hc := (contDiff_slice ((sheet_smooth hf δ).of_le
    (by norm_num : (1:WithTop ℕ∞) ≤ ∞)) s).differentiable one_ne_zero (sky η)
  have h := (hc.hasFDerivAt.const_mul k).smul_const (ContinuousLinearMap.id ℝ V3)
  rw [Angular.jet_raw ((tensor_smooth hf δ k).of_le (by norm_num)) η s hx]
  change block (axes η) (fderiv ℝ (fun x => (k * atSheet f δ (s,x)) •
    ContinuousLinearMap.id ℝ V3) (sky η) (axes η i)) = _
  erw [h.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply,block_smul,
    block_identity (axes_frame η),smul_apply,sheet_sky hf δ,smul_eq_mul,mul_assoc]

end


namespace Amplitude

variable (C : Amplitude)

def area (p : Params) (y : ℝ) := (C.r p y)^2

theorem area_pos (p : Params) (y : ℝ) : 0 < C.area p y := sq_pos_of_pos (C.r_pos p y)

theorem area_smooth : ContDiff ℝ ∞ C.area.uncurry := C.r_smooth.pow 2

variable {p : Params} {y : ℝ}

theorem area_first (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    dy C.area p y = 2*C.r p y*C.speed p y := by
  apply (dy_spec C.area_smooth p y).unique
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using! (C.r_derivative hp hy).fun_pow 2

theorem area_second (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    dy (dy C.area) p y =
      2*(C.speed p y)^2 - 2*C.r p y*C.weight p.2*C.power p y := by
  have hd := ((C.r_derivative hp hy).const_mul 2).fun_mul (C.speed_derivative p y)
  have h₀ : ∀ t ∈ Ici y, dy C.area p t = 2*C.r p t*C.speed p t :=
    fun t ht => C.area_first hp (hy.trans ht)
  have h₁ := hd.hasDerivWithinAt.congr h₀ (C.area_first hp hy)
  have h₂ := (dy_spec (dy_smooth C.area_smooth) p y).hasDerivWithinAt (s:=Ici y)
  rw [← h₂.derivWithin (uniqueDiffWithinAt_Ici y),h₁.derivWithin (uniqueDiffWithinAt_Ici y)]
  ring

theorem area_angular (p : Params) (y : ℝ) :
    dx C.area p y = 2*C.r p y*dx C.r p y := by
  apply (dx_spec C.area_smooth p y).unique
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using! (dx_spec C.r_smooth p y).fun_pow 2

theorem area_expansion (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    dy C.area p y = 2*C.area p y*C.expansion p y := by
  have hr := C.r_pos p y
  rw [C.area_first hp hy,area,expansion]
  field_simp

theorem area_mixed (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    dx (dy C.area) p y = 2*(dx C.area p y*C.expansion p y + C.area p y*dx C.expansion p y) := by
  have hd := ((dx_spec C.area_smooth p y).fun_mul (dx_spec C.expansion_smooth p y)).const_mul 2
  apply (dx_spec (dy_smooth C.area_smooth) p y).unique
  apply hd.congr_of_eventuallyEq
  filter_upwards with x
  exact (C.area_expansion (p := (p.1,x)) hp hy).trans (by ring)

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
