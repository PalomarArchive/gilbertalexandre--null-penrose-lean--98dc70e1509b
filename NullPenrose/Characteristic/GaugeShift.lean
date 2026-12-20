module

public import NullPenrose.Characteristic.GaugeNormal

/-!
# Null geodesic correction on the horizon

The transverse second derivative is fixed by the original Levi-Civita
connection. Its angular normal part comes from the sphere chart.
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

namespace Input

variable (I : Input)

def accelerationForm (z : Base) (a : Event) :=
  -I.M.K (I.center z) (I.n z) (I.n z) (I.L z a)

def acceleration (z : Base) := I.L z (sharp I.A.screen z (I.accelerationForm z))

lemma accelerationForm_linear (z : Base) : IsLinearMap ℝ (I.accelerationForm z) := by
  let f := I.M.lowerForm (I.center z) (I.n z) (I.n z)
  change IsLinearMap ℝ (fun a => -f (I.L z a))
  constructor
  · intro a b
    rw [I.L_add,map_add,neg_add]
  · intro r a
    rw [I.L_smul,map_smul,smul_neg]

lemma accelerationForm_C4 (a : Event) :
    ContDiff ℝ 4 (fun z => I.accelerationForm z a) := by
  have hd : ContDiff ℝ 4 (fun z => fderiv ℝ I.M.g (I.center z)) :=
    (I.regular.fderiv_right (by norm_num)).comp (I.center_C5.of_le (by norm_num))
  have hl := I.L_C4 (contDiff_const (c := a))
  have h₁ := ((hd.clm_apply I.n_C4).clm_apply I.n_C4).clm_apply hl
  have h₂ := ((hd.clm_apply hl).clm_apply I.n_C4).clm_apply I.n_C4
  exact (((h₁.add h₁).sub h₂).div_const _).neg

lemma acceleration_C4 : ContDiff ℝ 4 I.acceleration :=
  I.L_C4 (sharp_smooth _ _ I.accelerationForm_C4)

variable {I} {z : Base}

lemma acceleration_tan (hx : z.2 ∈ S2) : Tan (I.φ z.2) (I.acceleration z) :=
  L_tan hx (sharp_tan _ hx _)

variable (hz : z ∈ tube I.A.screen.T)
include hz

lemma incoming {a : Event} (ha : Tan z.2 a) :
    I.M.K (I.center z) (I.n z) (I.n z) (I.L z a) +
      I.M.g (I.center z) (I.acceleration z) (I.L z a) = 0 := by
  rw [I.M.symm _ (I.acceleration z),acceleration, L_pair hz ha (sharp_tan _ hz.1 _),
    sharp_eq hz (I.accelerationForm_linear z) ha,accelerationForm]
  exact add_neg_cancel _

lemma outgoing {a : Event} (ha : Tan z.2 a) :
    I.M.K (I.center z) (I.α z • ell) (I.α z • ell) (I.L z a) +
      I.M.g (I.center z) (radial I.α z • ell) (I.L z a) = 0 := by
  have he : I.M.K (I.center z) ell ell (I.L z a) =
      I.M.inaffinity (I.oldBase z) * I.M.g (I.center z) ell (I.L z a) :=
    I.frame.symbol (old_mem hz) (L_tan hz.1 ha)
  have hp (y b : Event) (r : ℝ) :
      I.M.K y (r • ell) (r • ell) b = I.M.K y ell ell b * r ^ 2 := by
    simp only [Raw.K,Raw.d,map_smul,smul_apply,smul_eq_mul]
    ring
  rw [hp,he,map_smul,smul_apply,smul_eq_mul]
  linear_combination I.M.g (I.center z) ell (I.L z a) * accel_eq hz

end Input

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
