module

public import NullPenrose.Restart.PulseMaxwell

/-!
# Transport of the normal connection and the mixed Einstein constraint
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

namespace Amplitude

variable (C : Amplitude) (δ Q : ℝ)

theorem connection_diff {p : Params} {y : ℝ} (hp : 0 ≤ p.1) (hy : 0 ≤ y) :
    dy (C.connection Q) p y + 2*C.expansion p y*C.connection Q p y -
        dx C.expansion p y = 2*C.field Q p y*C.radiation p y := by
  have hd := ((C.r_derivative hp hy).fun_pow 2).fun_mul
    (dy_spec (C.connection_smooth Q) p y)
  have he := hd.unique (C.connection_equation Q p y)
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,current] at he
  have hr := C.r_pos p y
  rw [expansion,field]
  field_simp
  linear_combination he

def W : Base → V3 := meridianField (C.connection Q) δ

def energy : Base → ℝ := fun z => ((C.maxwell δ Q).p z)^2

theorem W_smooth : ContDiff ℝ ∞ (C.W δ Q) :=
  Pulse.meridian_smooth (C.connection_smooth Q) δ

theorem energy_smooth : ContDiff ℝ ∞ (C.energy δ Q) :=
  (sheet_smooth (C.field_smooth Q) δ).pow 2

theorem W_exact (s : ℝ) :
    tgrad (fun x => atSheet (primitiveX (C.connection Q)) δ (s,x)) =
      fun x => C.W δ Q (s,x) :=
  meridian_exact (C.connection_smooth Q) δ s

theorem W_tangent (s : ℝ) (x : V3) (hx : x ∈ S2) : C.W δ Q (s,x) ⬝ᵥ x = 0 :=
  Pulse.meridian_tangent _ _ _ hx

theorem W_radial (s : ℝ) (x : V3) :
    radial (C.W δ Q) (s,x) =
      (dy (C.connection Q) (δ,x 2) (s/δ) / δ) • tproj x axis := by
  have hd := radial_deriv ((C.W_smooth δ Q).differentiable (by simp) (s,x))
  exact hd.unique ((sheet_diff (C.connection_smooth Q) δ x s).smul_const (tproj x axis))

variable {δ T : ℝ} (hδ : 0 < δ) (hT : 2*δ ≤ T)

include hδ in
theorem W_zero {s : ℝ} (hs : 2*δ ≤ s) (x : V3) : C.W δ Q (s,x) = 0 := by
  rw [W,meridianField,atSheet,C.connection_tail Q hδ.le ((le_div_iff₀ hδ).mpr hs),zero_smul]


theorem screen_current (η : Angle) {s : ℝ} (hs : 0 ≤ s) :
    (C.screen hδ hT).Jm (C.W δ Q) η s =
      (2:ℝ) • ((C.maxwell δ Q).p (s,sky η) •
        project (axes η) ((C.maxwell δ Q).t (s,sky η))) := by
  have h := C.connection_diff Q (p := (δ,(sky η) 2)) hδ.le (div_nonneg hs hδ.le)
  have hw : C.W δ Q (s,nVec η.1 η.2) =
      C.connection Q (δ,(sky η) 2) (s/δ) • tproj (sky η) axis := rfl
  have hd : radial (C.W δ Q) (s,nVec η.1 η.2) =
      (dy (C.connection Q) (δ,(sky η) 2) (s/δ) / δ) • tproj (sky η) axis :=
    C.W_radial δ Q s (sky η)
  have ht : (C.maxwell δ Q).t (s,sky η) =
      (C.radiation (δ,(sky η) 2) (s/δ) / δ) • tproj (sky η) axis := rfl
  have hp : (C.maxwell δ Q).p (s,sky η) = C.field Q (δ,(sky η) 2) (s/δ) := rfl
  ext i
  have hz : sky η ⬝ᵥ axes η i = 0 :=
    (dotProduct_comm _ _).trans (Screen.tangent (axes_frame η) i)
  simp only [ScreenMetric.Jm,Pi.add_apply,Pi.smul_apply,hw,hd,ht,hp,project,
    smul_dotProduct,height_component hz,smul_eq_mul,C.screen_beta hδ hT η hs,
    C.screen_shape hδ hT η hs,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]
  linear_combination (axes η i 2 / δ) * h

theorem screen_remaining (η : Angle) {s : ℝ} (hs : 0 ≤ s) :
    (C.screen hδ hT).remaining (C.W δ Q) (C.energy δ Q) (C.maxwell δ Q) η s := by
  have hb : (C.maxwell δ Q).b (s,sky η) = 0 := rfl
  simp only [ScreenMetric.remaining,C.screen_current Q hδ hT η hs,
    C.focusing Q hδ hT η hs,energy,hb]
  simp

theorem dominant : (C.screen hδ hT).Dominant (C.W δ Q) (C.energy δ Q) := by
  intro η s hs
  have hp : 0 ≤ (C.screen hδ hT).j η s := by
    rw [← C.focusing Q hδ hT η hs.1,C.screen_block,inverse_scalar _ (C.area_pos _ _).ne',
      Matrix.smul_mulVec,Matrix.one_mulVec,smul_dotProduct,smul_eq_mul]
    exact mul_nonneg (one_div_nonneg.mpr (C.area_pos _ _).le)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  refine ⟨hp,sq_nonneg _,?_⟩
  change (_ *ᵥ (C.screen hδ hT).Jm (C.W δ Q) η s) ⬝ᵥ _ ≤ 4 * _ * C.energy δ Q (s,sky η)
  rw [C.screen_current Q hδ hT η hs.1]
  simp only [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    C.focusing Q hδ hT η hs.1,smul_eq_mul,energy]
  exact le_of_eq (by ring)

end Amplitude

end Pulse

end RN


end

end NullPenrose.ShearedFit
