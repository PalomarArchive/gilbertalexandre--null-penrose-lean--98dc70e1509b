module

public import NullPenrose.Uniformization.SachsCylinderBrioschi

/-!
# Frame derivatives and brackets on the parameter domain

We differentiate ambient extensions along fields on the parameter domain.
The bracket removes the dependence of the second derivatives on first
derivatives of the two direction fields.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NullPenrose.Uniformization.Bondi.Luminosity.Fields

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Ambient
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.NonzeroImpactAndBalance NullPenrose.ChargedPenrose
open NullPenrose.ShearedFit.Horizon
open NullPenrose.Characteristic.Collar (atH ell other horizontal Tan)
open NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Cylinder.Jet

abbrev Base := ℝ × V3
abbrev Direction := Base → Base
abbrev Vector := Base → Event

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A B : Direction) (z : Base)

def d (A : Direction) (f : Base → Y) (z : Base) := fderiv ℝ f z (A z)

def line (A : Direction) (z : Base) (t : ℝ) := z + t • A z

lemma line_zero : line A z 0 = z := by simp [line]

lemma line_deriv : HasDerivAt (line A z) (A z) 0 :=
  (((hasDerivAt_id' (0:ℝ)).smul_const (A z)).const_add z).congr_deriv (one_smul ℝ _)

lemma diff {f : Base → Y} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (f ∘ line A z) (d A f z) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv A z) (line_zero A z).symm

lemma d_cont {f : Base → Y} (hA : ContDiff ℝ 1 A) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (d A f) := (hf.fderiv_right (by norm_num)).clm_apply hA

lemma twice {f : Base → Y} (hB : ContDiff ℝ 1 B) (hf : ContDiff ℝ 2 f) :
    d A (d B f) z =
      d A (fderiv ℝ f) z (B z) + fderiv ℝ f z (d A B z) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h := (diff A z (hd.differentiable one_ne_zero z)).clm_apply
    (diff A z (hB.differentiable one_ne_zero z))
  exact (diff A z ((d_cont B hB hf).differentiable one_ne_zero z)).unique
    (h.congr_deriv (by simp [line_zero]))

def bracket (A B : Direction) : Direction := d A B - d B A

theorem commutator {f : Base → Y} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hf : ContDiff ℝ 2 f) :
    d A (d B f) z - d B (d A f) z = d (bracket A B) f z := by
  rw [twice A B z hB hf,twice B A z hA hf]
  simp only [d,bracket,Pi.sub_apply,map_sub]
  rw [hf.contDiffAt.isSymmSndFDerivAt (by norm_num) (A z) (B z)]
  abel

end Cylinder.Jet

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
