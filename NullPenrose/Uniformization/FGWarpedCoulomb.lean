module

public import NullPenrose.Uniformization.FGWarpedSharpness
public import NullPenrose.Uniformization.FGMaxwellForms

/-!
# The radial field and the residual energy condition

Evaluate the two closed forms in a positively oriented Gaussian frame.
The residual null contraction is nonnegative when the mass
derivative covers the electrostatic tail. The charge is recovered from
the two flux integrals at the initial sphere.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace Warped

open EM BoundaryMaxwell ChargedPenrose
namespace Charged

variable (P : Mass) (Q : ℝ)

def field : TwoForm := electric (fun s => Q / P.denominator (P.a+s)^2)
  (contDiff_const.div (((P.denominator_smooth.of_le (by simp)).comp
    (contDiff_const.add contDiff_id)).pow 2)
    (fun s => pow_ne_zero _ (P.denominator_pos _).ne'))

lemma field_eq (s : ℝ) (hs : 0 ≤ s) (x : V3) (a b : Event) :
    (field P Q).F (atH (s,x)) a b =
      Q/(P.a+s)^2 * (a.1*b.2.1 - a.2.1*b.1) := by
  rw [field,electric_eq]
  change Q/P.denominator (P.a+s)^2 * _ = _
  rw [P.denominator_eq (by linarith [P.horizon])]

lemma field_closed (y : Event) : (field P Q).ClosedAt y := electric_closed _

lemma electric_stress (s : ℝ) (hs : 0 ≤ s) (x : V3) (hx : x ∈ S2) (u v : V3) (b : Event) :
    (field P Q).stress P.source.M (Tetrad.standard (horizontal u) (horizontal v))
        (atH (s,x)) ell b =
      b.2.1 * (Q/(P.a+s)^2)^2 := by
  rw [TwoForm.stress,(P.source.split (s,x) hx hs).hl]
  simp only [TwoForm.product,Tetrad.trace,Tetrad.contract,Tetrad.standard,field_eq _ _ s hs,
    ell,other,horizontal]
  ring

lemma physical_pair (s : ℝ) {x u v : V3} (hu : u ⬝ᵥ x = 0) :
    P.source.M.g (atH (s,x)) (horizontal u) (horizontal v) =
      (P.a+s)^2 * (u ⬝ᵥ v) := by
  change P.block.raw.g _ _ _ = _
  rw [P.block.on_tangent (z := (s,x)) (a := horizontal u) hu]
  simp [crossTerm,horizontal,Gaussian.inner,P.value]

lemma calibrated (s : ℝ) (hs : 0 ≤ s) {x u v : V3} (h : Frame u v x) :
    P.block.Standard (s,x) ((P.a+s)⁻¹ • u) ((P.a+s)⁻¹ • v) := by
  have ha := add_pos_of_pos_of_nonneg P.horizon hs
  have hu : ((P.a+s)⁻¹ • u) ⬝ᵥ x = 0 := by rw [smul_dotProduct,h.hux,smul_zero]
  have hv : ((P.a+s)⁻¹ • v) ⬝ᵥ x = 0 := by rw [smul_dotProduct,h.hvx,smul_zero]
  apply AffineChart.standard (P.source.split (s,x) h.hxx hs) hu hv
  · rw [physical_pair P s hu,smul_dotProduct,dotProduct_smul,h.hu]
    simp only [smul_eq_mul]
    field_simp
  · rw [physical_pair P s hv,smul_dotProduct,dotProduct_smul,h.hv]
    simp only [smul_eq_mul]
    field_simp
  · rw [physical_pair P s hu,smul_dotProduct,dotProduct_smul,h.huv,smul_zero,smul_zero,mul_zero]

lemma oriented (s : ℝ) (hs : 0 ≤ s) {x u v : V3} (h : Frame u v x) :
    Components.Oriented (field P Q) (magnetic Q)
      (Tetrad.standard (horizontal ((P.a+s)⁻¹ • u))
        (horizontal ((P.a+s)⁻¹ • v))) (atH (s,x)) := by
  have hp : triple x u v = 1 := by
    rw [triple,h.hx,h.hxx]
  simp only [Components.Oriented,Tetrad.standard,magnetic_eq,field_eq _ _ s hs]
  simp only [ell,other,horizontal,atH,triple_smul_mid,triple_smul_right,hp]
  simp [triple,div_eq_mul_inv,← inv_pow]
  ring_nf
  simp

def Supported :=
  ∀ s ≥ 0, Q^2/(2*(P.a+s)^2) ≤ deriv P.m (P.a+s)

theorem residual (h : Supported P Q) (s : ℝ) (hs : 0 ≤ s) {x u v : V3}
    (ht : P.block.Standard (s,x) u v) {b : Event} (hb : Tan x b) (hn : 0 ≤ b.2.1) :
    (field P Q).stress P.source.M (Tetrad.standard (horizontal u) (horizontal v))
      (atH (s,x)) ell b ≤
      P.source.M.einstein P.nu (atH (s,x)) (horizontal u) (horizontal v) ell b := by
  rw [electric_stress P Q s hs x ht.hx]
  change _ ≤ P.block.raw.einstein _ _ _ _ _ _
  rw [ht.einstein P.nu hb]
  have hr := add_pos_of_pos_of_nonneg P.horizon hs
  have he := P.stress s hs
  have hid : -dd P.block.Q ell ell (s,0) / P.block.Q (s,0) +
      d P.block.Q ell (s,0)^2 / (2*P.block.Q (s,0)^2) = 0 := by
    rw [P.value,P.slope,P.curvature]
    field_simp
    ring
  rw [hid,mul_zero,zero_add]
  apply mul_le_mul_of_nonneg_left _ hn
  rw [P.value] at he ⊢
  have hc := h s hs
  field_simp at hc ⊢
  nlinarith [congrArg (fun t => t*(P.a+s)^2) he]

theorem conditions (h : Supported P Q) :
    BoundaryMaxwell.Conditions P.source.M (field P Q) (magnetic Q) P.nu := by
  intro s hs x hx
  obtain ⟨u,v,F⟩ := CK.frame_at hx
  have H := calibrated P s hs F
  obtain ⟨h₁,h₂,h₃,_⟩ := Source.conditions P.hypotheses s hs x hx
  refine ⟨h₁,h₂,h₃,field_closed _ _ _,magnetic_closed _ hx,
    (P.a+s)⁻¹ • u,(P.a+s)⁻¹ • v,H.hu,H.hv,H.uu,H.vv,H.uv,oriented P Q s hs F,?_,
    fun b hb _ hn _ => residual P Q h s hs H hb hn⟩
  rintro rfl
  exact le_of_eq (H.expansion.trans (by rw [P.pressure,add_zero,P.potential_horizon,
    mul_zero,zero_div])).symm


lemma flux (hQ : 0 ≤ Q) :
    measuredCharge P.source.angular (field P Q) = Q := by
  have he (w : ℝ × ℝ) :
      Real.sqrt (AffineChart.level P.source.angular w 0) *
        (field P Q).F (atH (0,nVec w.1 w.2)) ell other = Q := by
    have hp := P.horizon
    have hm := P.area (skyPt w) 0 (by positivity)
    rw [P.source.componentMetric.radius,add_zero] at hm
    have hd := congrArg (fun x => x^2) hm
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at hd
    rw [hd,field_eq _ _ _ le_rfl,add_zero]
    simp [ell,other]
    field_simp
  have hb (w : ℝ × ℝ) :
      (field P Q).F (atH (0,nVec w.1 w.2)) (horizontal (eθ w.1 w.2))
        (horizontal (eφ w.1 w.2)) = 0 := by
    rw [field_eq _ _ _ le_rfl]
    simp [horizontal]
  simp_rw [measuredCharge,he,hb]
  rw [integral_const,probReal_univ,one_smul,integral_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,Real.sqrt_sq hQ]

end Charged
end Warped
end GaussianEnd

end NullPenrose.Uniformization.FG
end
