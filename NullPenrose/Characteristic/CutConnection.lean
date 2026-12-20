module

public import NullPenrose.Characteristic.CutPressure

/-!
# The normal connection of the actual cut

The covector is the negative pairing of the covariant derivative
of the scaled outgoing null normal with its reciprocal conjugate.
The two logarithmic derivative terms account for the affine boost
and the terminal radius.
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

namespace Affine

namespace Sky

variable {G : Geometry} (S : Sky G)

open Collar (graphPoint cutDir cutCurve cutVelocity)

local notation "C" => S.normalized
local notation "P" => S.input.map

def lower (x a : V3) := G.M.K (S.cut x) (S.V x a) ell (S.unscaled x)

lemma lower_linear (x : V3) : IsLinearMap ℝ (S.lower x) := by
  constructor
  · intro u v
    rw [lower,show S.V x (u+v) = S.V x u + S.V x v by simp [V,dotProduct_add],
      Tetrad.k_add]
    rfl
  · intro r u
    rw [lower,show S.V x (r • u) = r • S.V x u by simp [V,dotProduct_smul],
      Tetrad.k_smul]
    rfl

lemma lower_C1 (a : V3) : ContDiff ℝ 1 (fun x => S.lower x a) := by
  have hd := G.M.smooth_d.comp (S.cut_C6.of_le (by norm_num))
  have hv := S.V_C1 a
  have hn := S.unscaled_C1
  have he := contDiff_const (c := ell) (E := V3) (𝕜 := ℝ) (n := 1)
  exact ((((hd.clm_apply hv).clm_apply he).clm_apply hn).add
    (((hd.clm_apply he).clm_apply hv).clm_apply hn) |>.sub
      (((hd.clm_apply hn).clm_apply hv).clm_apply he)).div_const _

def connection (x : V3) :=
  (1 / S.lapse x) • tgrad S.lapse x - tproj x (read (S.lower x))

def Z (x : V3) := S.connection x + (1 / S.R x) • tgrad S.R x

lemma connection_C1 : ContDiff ℝ 1 S.connection :=
  ((contDiff_const.div (S.lapse_C5.of_le (by norm_num))
    (fun x => (S.lapse_pos x).ne')).smul
      (contDiff_tgrad (S.lapse_C5.of_le (by norm_num)))).sub
        (contDiff_tproj contDiff_id (contDiff_pi.mpr fun _ => S.lower_C1 _))

lemma Z_C1 : ContDiff ℝ 1 S.Z :=
  S.connection_C1.add ((contDiff_const.div (S.R_C5.of_le (by norm_num))
    (fun x => (S.R_pos x).ne')).smul (contDiff_tgrad (S.R_C5.of_le (by norm_num))))

lemma Z_tan {x : V3} (hx : x ∈ S2) : S.Z x ⬝ᵥ x = 0 := by
  rw [Z,connection,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    tgrad_tan _ _ hx,tgrad_tan _ _ hx,tproj_tangent hx,smul_zero,smul_zero,sub_zero,add_zero]

lemma connection_dot {x a : V3} (ha : a ⬝ᵥ x = 0) :
    S.connection x ⬝ᵥ a = fderiv ℝ S.lapse x a / S.lapse x - S.lower x a := by
  rw [connection,sub_dotProduct,smul_dotProduct,tgrad_dot_tan ha,tproj_dot_tan ha,
    read_dot _ (S.lower_linear x),smul_eq_mul]
  ring

lemma Z_dot {x a : V3} (ha : a ⬝ᵥ x = 0) :
    S.Z x ⬝ᵥ a = S.connection x ⬝ᵥ a + fderiv ℝ S.R x a / S.R x := by
  rw [Z,add_dotProduct,smul_dotProduct,tgrad_dot_tan ha,smul_eq_mul]
  ring

def scaled (x : V3) := S.R x * S.lapse x

lemma scaled_diff (x a : V3) : fderiv ℝ S.scaled x a =
    S.lapse x * fderiv ℝ S.R x a + S.R x * fderiv ℝ S.lapse x a := by
  unfold scaled
  rw [fderiv_fun_mul (S.R_C5.differentiable (by norm_num) x)
    (S.lapse_C5.differentiable (by norm_num) x)]
  simp [add_comm]

theorem scaled_connection {x a : V3} (hx : x ∈ S2) (ha : a ⬝ᵥ x = 0) :
    S.Z x ⬝ᵥ a =
      -(G.M.g (S.cut x) (fderiv ℝ S.scaled x a • ell) ((S.scaled x)⁻¹ • S.unscaled x) +
        G.M.K (S.cut x) (S.V x a) (S.scaled x • ell) ((S.scaled x)⁻¹ • S.unscaled x)) := by
  have hh : G.M.K (S.cut x) (S.V x a) (S.scaled x • ell) ((S.scaled x)⁻¹ • S.unscaled x) =
      S.lower x a := by
    rw [Tetrad.k_smul']
    have hp : 0 < S.scaled x := mul_pos (S.R_pos x) (S.lapse_pos x)
    change S.scaled x * G.M.lowerForm _ _ _ (_ • _) = _
    rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ hp.ne']
    rfl
  rw [S.Z_dot ha,S.connection_dot ha,hh,map_smul,map_smul,smul_apply,(S.cut_split hx).hl,
    S.scaled_diff,show (S.unscaled x).2.1 = 1 from rfl,smul_eq_mul,smul_eq_mul,scaled]
  field_simp [(S.R_pos x).ne',(S.lapse_pos x).ne']
  ring

end Sky

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
