module

public import NullPenrose.Restart.PulseFields
public import NullPenrose.Restart.PulseMomentum

/-!
# Restriction to the explicit electromagnetic pulse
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

namespace Development

/-- Restore physical affine time. -/
def rescale (f : Scalar) (δ k : ℝ) (p : Params) (s : ℝ) :=
  k * f (δ,p.2) (s/δ)

section
variable {f : Scalar} (hf : ContDiff ℝ ∞ f.uncurry) (δ k : ℝ)
include hf

theorem rescale_smooth : ContDiff ℝ ∞ (rescale f δ k).uncurry := by
  have h := hf.comp (show ContDiff ℝ ∞ (fun z : Params × ℝ =>
    ((δ,z.1.2),z.2/δ)) by fun_prop)
  exact contDiff_const.mul h

theorem rescale_x (p : Params) (s : ℝ) :
    dx (rescale f δ k) p s = k * dx f (δ,p.2) (s/δ) :=
  (dx_spec (rescale_smooth hf δ k) p s).unique
    ((dx_spec hf (δ,p.2) (s/δ)).const_mul k)

theorem rescale_y (p : Params) (s : ℝ) :
    dy (rescale f δ k) p s = (k/δ) * dy f (δ,p.2) (s/δ) := by
  apply (dy_spec (rescale_smooth hf δ k) p s).unique
  have h := ((dy_spec hf (δ,p.2) (s/δ)).comp s ((hasDerivAt_id' s).div_const δ)).const_mul k
  exact h.congr_deriv (by ring)

theorem rescale_div (p : Params) (s : ℝ) :
    divergence (rescale f δ k) p s = k * divergence f (δ,p.2) (s/δ) := by
  rw [divergence,divergence,rescale_x hf,rescale]
  ring

end


variable (C : Amplitude) (δ Q ν : ℝ)

/-- Smooth physical data, including the time derivatives as rescaled
profiles instead of an implicit choice of solution. -/
def pulse : Fields where
  r := rescale C.r δ 1
  w := rescale (C.connection Q) δ 1
  p := rescale (C.trace Q ν) δ δ
  E := rescale (C.field Q) δ 1
  t := rescale C.radiation δ (1/δ)
  α := rescale C.vectorPotential δ 1
  ν := ν
  hr := rescale_smooth C.r_smooth δ 1
  hw := rescale_smooth (C.connection_smooth Q) δ 1
  hp := rescale_smooth (C.trace_smooth Q ν) δ δ
  he := rescale_smooth (C.field_smooth Q) δ 1
  ht := rescale_smooth C.radiation_smooth δ (1/δ)
  hα := rescale_smooth C.vectorPotential_smooth δ 1
  positive _ _ := mul_pos one_pos (C.r_pos _ _)

theorem pulse_area : (pulse C δ Q ν).area = rescale C.area δ 1 := by
  funext p s
  simp [pulse,Fields.area,Amplitude.area,rescale]

theorem pulse_angular :
    (pulse C δ Q ν).angular = rescale C.conformal δ 1 := by
  funext p s
  rw [Fields.angular,pulse_area,rescale_x C.area_smooth]
  simp only [rescale,one_mul,Amplitude.conformal,Amplitude.area,C.area_angular]
  have hp := C.r_pos (δ,p.2) (s/δ)
  field_simp

variable {δ s : ℝ} (hδ : 0 < δ)
include hδ

theorem pulse_expansion (hs : 0 ≤ s) (p : Params) :
    (pulse C δ Q ν).expansion p s = C.expansion (δ,p.2) (s/δ) / δ := by
  rw [Fields.expansion,pulse_area,rescale_y C.area_smooth,
    C.area_expansion hδ.le (div_nonneg hs hδ.le),rescale]
  have hp := C.area_pos (δ,p.2) (s/δ)
  field_simp

theorem pulse_dexpansion (hs : 0 ≤ s) (p : Params) :
    dx (pulse C δ Q ν).expansion p s = dx C.expansion (δ,p.2) (s/δ) / δ := by
  apply (dx_spec (pulse C δ Q ν).expansion_smooth p s).unique
  apply ((dx_spec C.expansion_smooth (δ,p.2) (s/δ)).div_const δ).congr_of_eventuallyEq
  filter_upwards with x
  exact pulse_expansion C Q ν hδ hs (p.1,x)

omit hδ in
theorem pulse_acceleration (p : Params) (s : ℝ) :
    dy (dy (pulse C δ Q ν).area) p s = (1/δ/δ) * dy (dy C.area) (δ,p.2) (s/δ) := by
  have he : dy (pulse C δ Q ν).area = rescale (dy C.area) δ (1/δ) := by
    funext q t
    rw [pulse_area,rescale_y C.area_smooth]
    rfl
  rw [he,rescale_y (dy_smooth C.area_smooth)]


omit hδ in
lemma radiation_sq {p : Params} (hx : p.2 ∈ Icc (-1:ℝ) 1) (y : ℝ) :
    (1-p.2^2) * C.radiation p y ^ 2 = C.weight p.2 * C.r p y * C.power p y := by
  let u := nVec (Real.arccos p.2) 0
  have hu : u ∈ S2 := nVec_dot_self _ _
  have hu' : u 2 = p.2 := Real.cos_arccos hx.1 hx.2
  have hm := C.norm_identity hu
  rw [Amplitude.meridian,smul_dotProduct,dotProduct_smul,height_norm hu,hu',
    smul_eq_mul,smul_eq_mul] at hm
  rw [Amplitude.radiation,mul_pow,C.wave_sq,← hm]
  ring

omit hδ in
lemma electric_eq (p : Params) (y : ℝ) :
    C.area p y * dy (C.field Q) p y + dy C.area p y * C.field Q p y =
      divergence C.radiation p y := by
  have h := ((dy_spec C.area_smooth p y).fun_mul (dy_spec (C.field_smooth Q) p y)).unique
    ((C.maxwell_equation Q p y).congr_of_eventuallyEq (Eventually.of_forall fun t =>
      mul_div_cancel₀ _ (C.area_pos p t).ne'))
  rw [add_comm]
  exact h

omit hδ in
lemma transverse_eq (p : Params) (y : ℝ) :
    C.area p y * dy (C.trace Q ν) p y + dy C.area p y * C.trace Q ν p y =
      -1 + divergence C.conformal p y + divergence (C.connection Q) p y +
      (1-p.2^2)*(C.connection Q p y)^2 + C.area p y * (C.field Q p y)^2 -
      3*ν*C.area p y := by
  have h := ((dy_spec C.area_smooth p y).fun_mul (dy_spec (C.trace_smooth Q ν) p y)).unique
    (C.cross_equation Q ν p y)
  have hr := C.r_pos p y
  rw [add_comm,h,Amplitude.transverse,Amplitude.area,Amplitude.field]
  field_simp


theorem pulse_constraints {p : Params} (hx : p.2 ∈ Icc (-1:ℝ) 1) (hs : 0 ≤ s) :
    (pulse C δ Q ν).Constraints p s := by
  have hy := div_nonneg hs hδ.le
  have hv := C.area_pos (δ,p.2) (s/δ)
  have hE := pulse_expansion C Q ν hδ hs p
  constructor
  · have hd := (dy_spec C.vectorPotential_smooth (δ,p.2) (s/δ)).unique
      (C.potential_equation _ _)
    simp only [pulse,rescale_y C.vectorPotential_smooth,hd]
    rfl
  · rw [Fields.expansion,pulse_area,rescale_y C.area_smooth]
    simp only [pulse,rescale_y (C.field_smooth Q),rescale_div C.radiation_smooth,rescale,one_mul]
    field_simp
    linear_combination electric_eq C Q (δ,p.2) (s/δ)
  · have he := radiation_sq C (p := (δ,p.2)) hx (s/δ)
    rw [hE,pulse_acceleration,pulse_area,rescale_y C.area_smooth,
      C.area_first hδ.le hy,C.area_second hδ.le hy,Amplitude.expansion]
    simp only [pulse,rescale]
    have hr := C.r_pos (δ,p.2) (s/δ)
    field_simp
    linear_combination he
  · rw [hE,pulse_dexpansion C Q ν hδ hs]
    simp only [pulse,rescale_y (C.connection_smooth Q),rescale,one_mul]
    field_simp
    linear_combination C.connection_diff Q (p := (δ,p.2)) hδ.le hy
  · rw [pulse_area,pulse_angular,rescale_y C.area_smooth,rescale_div C.conformal_smooth]
    simp only [pulse,rescale_y (C.trace_smooth Q ν),rescale_div (C.connection_smooth Q),
      rescale,one_mul,div_self hδ.ne']
    field_simp
    linear_combination transverse_eq C Q ν (δ,p.2) (s/δ)

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
