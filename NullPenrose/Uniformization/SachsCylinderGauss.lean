module

public import NullPenrose.Uniformization.SachsCylinderSymbols

/-!
# Gaussian curvature in the moving lower frame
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

variable (M : Gaussian.Raw) (Y : Vector) (A : Direction) (V W : Vector)

/-- The covariant derivative of a vector field, lowered with the metric. -/
def form (z : Base) := lower M (Y z) (d A Y z) (V z) (d A V z)

def symbol (z : Base) := form M Y A V z (W z)

lemma form_linear (z : Base) : IsLinearMap ℝ (form M Y A V z) :=
  lower_linear _ _ _ _ _

variable {Y A V W} {B : Direction}

lemma symbol_cont (hA : ContDiff ℝ 1 A) (hY : ContDiff ℝ 2 Y)
    (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (symbol M Y A V W) :=
  (metric_cont M (hY.of_le (by norm_num)) (d_cont A hA hV) hW).add
    (K_cont M (hY.of_le (by norm_num)) (d_cont A hA hY)
      (hV.of_le (by norm_num)) hW)

lemma symbol_rate (A : Direction) (z : Base) (hB : ContDiff ℝ 1 B)
    (hY : ContDiff ℝ 2 Y) (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 1 W) :
    d A (symbol M Y B V W) z =
      second M (Y z) (d A Y z) (d B Y z) (V z) (W z) (d A (d B Y) z)
        (d A V z) (d A W z) (d B V z) (d A (d B V) z) := by
  have hy : ContDiff ℝ 1 Y := hY.of_le (by norm_num)
  have hv : ContDiff ℝ 1 V := hV.of_le (by norm_num)
  have hu := d_cont B hB hY
  have hw := d_cont B hB hV
  have ht := (diff A z ((metric_cont M hy hw hW).differentiable one_ne_zero z)).add
    (diff A z ((K_cont M hy hu hv hW).differentiable one_ne_zero z))
  refine (diff A z ((symbol_cont M hB hY hV hW).differentiable one_ne_zero z)).unique
    (ht.congr_deriv ?_)
  rw [metric_rate M A z hy hw hW,K_rate M A z hy hu hv hW,second]
  ring

theorem compatible (A : Direction) (z : Base) (hY : ContDiff ℝ 1 Y)
    (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) :
    d A (fun p => M.g (Y p) (V p) (W p)) z =
      symbol M Y A V W z + symbol M Y A W V z := by
  rw [metric_rate M A z hY hV hW,← M.compatible,M.symm (Y z) (V z) (d A W z)]
  unfold symbol form lower
  ring

theorem torsion (W : Vector) (z : Base) (hA : ContDiff ℝ 1 A)
    (hB : ContDiff ℝ 1 B) (hY : ContDiff ℝ 2 Y) :
    symbol M Y A (d B Y) W z - symbol M Y B (d A Y) W z =
      M.g (Y z) (d (bracket A B) Y z) (W z) := by
  unfold symbol form lower
  rw [← commutator A B z hA hB hY,map_sub,sub_apply,
    M.K_symm (Y z) (d A Y z) (d B Y z)]
  ring

theorem gauss {T : Tetrad} {z : Base} (H : T.Valid M (Y z)) (hs : M.Split (Y z))
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (hY : ContDiff ℝ 2 Y) (hV : ContDiff ℝ 2 V) (hW : ContDiff ℝ 2 W)
    (ha : Tan (Y z).2.2 (d A Y z)) (hb : Tan (Y z).2.2 (d B Y z))
    (hc : Tan (Y z).2.2 (V z)) (he : Tan (Y z).2.2 (W z))
    (hca : (d A V z).2.2 ⬝ᵥ (Y z).2.2 = -Gaussian.inner (d A Y z) (V z))
    (hcb : (d B V z).2.2 ⬝ᵥ (Y z).2.2 = -Gaussian.inner (d B Y z) (V z))
    (hea : (d A W z).2.2 ⬝ᵥ (Y z).2.2 = -Gaussian.inner (d A Y z) (W z))
    (heb : (d B W z).2.2 ⬝ᵥ (Y z).2.2 = -Gaussian.inner (d B Y z) (W z)) :
    T.R M (Y z) (d A Y z) (d B Y z) (V z) (W z) =
      d A (symbol M Y B V W) z - d B (symbol M Y A V W) z -
        symbol M Y (bracket A B) V W z -
        T.contract (form M Y B V z) (form M Y A W z) +
        T.contract (form M Y A V z) (form M Y B W z) := by
  have hw : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  rw [symbol_rate M A z hB hY hV hw,symbol_rate M B z hA hY hV hw]
  unfold symbol form
  rw [← commutator A B z hA hB hY,← commutator A B z hA hB hV]
  exact curvature H hs ha hb hc he hca hcb hea heb

end Cylinder.Jet

end NullPenrose.Uniformization.Bondi.Luminosity.Fields

end
