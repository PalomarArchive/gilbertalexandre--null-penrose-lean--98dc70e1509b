module

public import NullPenrose.Uniformization.BondiCompleteEnergy
public import NullPenrose.ShearedComplete.RadiationData

/-!
# Regularity of radiative traces on a boosted complete sheet

The affine speed is the inverse lapse divided by the boost factor.
The transformed angular covector acquires the compensating boost
factor. Its weighted C² norm along the positive affine rays follows
from a scaled estimate in the original luminosity gauge.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

variable (O : Observer) (D : Gauge)

/-- A regular extension of the affine wave, using the smooth
extension of the radial chart for negative auxiliary arguments. -/
def wave (T : Base3 → V3) (z : Base3) :=
  let y := backwards O z
  let q := D.extension y
  exp (primitive D.κ q) • O.U y.2 (T (change O q))

lemma wave_eq (T : Base3 → V3) (s : ℝ) (hs : 0 ≤ s) (y : V3) :
    wave O D T (s,y) =
      let x := O.x y
      O.f x • O.U x ((D.scale O s x)⁻¹ • T (D.tilted O s x,x)) := by
  let x := O.x y
  have he : D.extension (s,x) = (D.R s x,x) :=
    Prod.ext (D.full_eq hs) (D.extension_snd _)
  change exp (primitive D.κ (D.extension (s,x))) •
      O.U x (T (change O (D.extension (s,x)))) = _
  rw [he]
  have hm : (D.rays x).lapse (D.R s x) = exp (-primitive D.κ (D.R s x,x)) := by
    rw [Ray.lapse_eq _ (show (D.rays x).origin ≤ D.R s x from (D.rays x).radius_ge hs)]
    rfl
  change exp _ • O.U x (T (D.tilted O s x,x)) =
    O.f x • O.U x ((O.f x * (D.rays x).lapse (D.R s x))⁻¹ • T (D.tilted O s x,x))
  rw [hm,map_smul,smul_smul,_root_.mul_inv_rev,exp_neg,inv_inv]
  congr 1
  field_simp [(O.fpos x).ne']

variable {D} {T : Base3 → V3}

private lemma transform_order (hc : ContDiff ℝ 4 D.chart)
    {F : Base3 → V3} (hf : Order 0 2 F) :
    Order 0 2 (fun z =>
      let y := backwards O z
      exp (primitive D.κ (D.extension y)) • O.U y.2 (F y)) := by
  have hL : Order 0 2 (fun z => exp (primitive D.κ (D.extension z))) :=
    (D.substituted hc ((Order.of_second
      (D.order.integrate (by decide : 0 < 2))).weaken (Nat.zero_le _))).smooth_map
        (f := exp) (by fun_prop)
  have hU : Order 0 2 (fun z => O.U z.2) := Order.fixed (O.U_C2.of_le (by norm_num))
  exact backwards_substitute O (hL.smul (hU.bilinear hf (ContinuousLinearMap.apply ℝ V3).flip))

lemma wave_order (hc : ContDiff ℝ 4 D.chart) (ht : ScaledOrder 1 2 T) :
    Order 0 2 (wave O D T) :=
  transform_order O hc (D.substituted hc ((ht.transformed O).weaken (Nat.zero_le _)))

lemma wave_weight (hc : ContDiff ℝ 4 D.chart) (ht : ScaledOrder 1 2 T) :
    Order 0 2 (fun z => (1+z.1) • wave O D T z) := by
  let F := T ∘ change O ∘ D.extension
  have hA : Order 0 2 F := D.substituted hc ((ht.transformed O).weaken (Nat.zero_le _))
  have hB := D.substituted hc (ht.radius.transformed O)
  have hC : Order 0 2 (fun z => D.fullRadius z • F z) := by
    have hf : Order 0 2 (fun z => O.f z.2) := Order.fixed (O.f_C2.of_le (by norm_num))
    convert hf.smul hB using 1
    funext z
    change D.fullRadius z • F z =
      O.f z.2 • ((D.fullRadius z / O.f (D.extension z).2) • F z)
    rw [D.extension_snd,smul_smul,mul_div_cancel₀ _ (O.fpos _).ne']
  have hD : Order 0 2 (fun z => 1+z.1-D.fullRadius z) := by
    have hi : Order 0 2 (fun z => D.intercept z.2) :=
      Order.fixed (D.intercept_smooth.of_le (by norm_num))
    convert (Order.constant 1).sub ((D.distance_order hc).add hi) using 1
    funext z
    ring
  have hT : Order 0 2 (fun z => (1+z.1) • F z) := by
    convert hC.add (hD.smul hA) using 1
    funext z
    module
  convert transform_order O hc hT using 1
  funext z
  simp only [map_smul]
  exact smul_comm _ _ _

private lemma controlled_order {f : Base3 → V3} (hu : Order 0 2 f) :
    RN.Controlled (fun t x => f (t,x)) := by
  refine ⟨hu.smooth.of_le (by norm_num),fun K hk => ?_⟩
  obtain ⟨C,hC⟩ := hu.spatial_bounds K hk
  refine ⟨max 1 C,le_max_left _ _,fun s hs x hx => ?_⟩
  obtain ⟨h₀,h₁,h₂⟩ := hC s hs x hx
  exact (RN.JetBound.of_apply (f := fun y => f (s,y)) (x := x)
    ((norm_nonneg _).trans h₀) h₀ h₁ h₂).mono (le_max_right _ _)

theorem regular_wave (hc : ContDiff ℝ 4 D.chart) (ht : ScaledOrder 1 2 T)
    (e b : Base3 → ℝ) : RN.Radiation.Regular ⟨wave O D T,e,b⟩ :=
  ⟨(wave_order O hc ht).smooth.of_le (by norm_num),controlled_order (wave_weight O hc ht)⟩

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
