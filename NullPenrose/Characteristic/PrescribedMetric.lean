module

public import NullPenrose.Characteristic.CutMass

/-!
# Smooth metric with prescribed characteristic fields

The affine screen metric, connection and other expansion determine
a transverse first jet. Extend this jet linearly in a conjugate null
coordinate. The transverse trace-free part is set to zero.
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

open scoped ContDiff

structure Prescribed where
  S : ScreenMetric
  W : Base → V3
  p : Base → ℝ
  cut : ContDiff ℝ ∞ S.T
  screen : ContDiff ℝ ∞ S.q
  connection : ContDiff ℝ ∞ W
  pressure : ContDiff ℝ ∞ p

namespace Prescribed

variable (P : Prescribed)

def w (z : Base) := tproj z.2 (P.W z)

def q (z : Base) (u v : V3) :=
  (tangentPart z.2 (P.S.q z) v ⬝ᵥ u + tangentPart z.2 (P.S.q z) u ⬝ᵥ v) / 2

def jet (z : Base) (a b : Event) : ℝ :=
  P.p z * P.q z a.2.2 b.2.2 +
    2 * (a.1 * (P.w z ⬝ᵥ b.2.2) + b.1 * (P.w z ⬝ᵥ a.2.2))

def value (y a b : Event) :=
  productMetric y.2.2 (P.S.q (foot y)) a b + y.2.1 * P.jet (foot y) a b

lemma symm (y a b : Event) : P.value y a b = P.value y b a := by
  rw [value,value,product_symm]
  unfold jet q
  ring

lemma add (y a b c : Event) :
    P.value y (a+b) c = P.value y a c + P.value y b c := by
  simp only [value,product_add,jet,q,Prod.fst_add,Prod.snd_add,map_add,
    dotProduct_add,add_dotProduct]
  ring

lemma smul (y a b : Event) (r : ℝ) : P.value y (r • a) b = r * P.value y a b := by
  simp only [value,product_smul,jet,q,Prod.smul_fst,Prod.smul_snd,map_smul,
    dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

def g (y : Event) := form (P.value y) (P.symm y) (P.add y) (P.smul y)

lemma smooth : ContDiff ℝ ∞ P.g := by
  have h : ContDiff ℝ ∞ foot := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have ht := smooth_tangentPart (contDiff_snd.comp contDiff_snd) (P.screen.comp h)
  have hw : ContDiff ℝ ∞ (fun y => P.w (foot y)) :=
    contDiff_tproj (contDiff_snd.comp h) (P.connection.comp h)
  have hq (a b : V3) : ContDiff ℝ ∞ (fun y => P.q (foot y) a b) :=
    ((contDiff_dot (ht.clm_apply contDiff_const) contDiff_const).add
      (contDiff_dot (ht.clm_apply contDiff_const) contDiff_const)).div_const 2
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
  exact (contDiff_const.add (hq a.2.2 b.2.2)).add
    ((contDiff_fst.comp contDiff_snd).mul (((P.pressure.comp h).mul (hq a.2.2 b.2.2)).add
      (contDiff_const.mul ((contDiff_const.mul (contDiff_dot hw contDiff_const)).add
        (contDiff_const.mul (contDiff_dot hw contDiff_const))))))

def metric : Raw where
  g := P.g
  smooth := P.smooth.of_le (by simp)
  symm := P.symm
  normal y hx b := by
    have ht := plane_project hx (P.S.q (foot y))
    have hw : P.w (foot y) ⬝ᵥ y.2.2 = 0 := tproj_tangent hx _
    unfold foot at ht hw
    change P.value y (horizontal y.2.2) b = _
    simp [value,productMetric,horizontal,jet,q,ht.normal,ht.tangent,hw,foot]

lemma metric_eq (y a b : Event) : P.metric.g y a b = P.value y a b := rfl

lemma transverse (z : Base) (a b : Event) :
    P.metric.d (atH z) other a b = P.jet z a b := by
  apply (P.metric.first (atH z) other a b).unique
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (P.jet z a b)).const_add
    (productMetric z.2 (P.S.q z) a b)
  rw [one_mul] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [P.metric_eq,value,affineLine,atH,other,foot]

lemma torsion : P.metric.torsion = P.w := by
  funext z
  apply Affine.Mobius.ext_dot
  intro v
  rw [P.metric.torsion_dot,P.transverse]
  simp [jet,q,ell,horizontal]

lemma origin {z : Base} (hz : z ∈ tube P.S.T) (a b : Event) :
    P.metric.g (atH z) a b =
      -(a.1 * b.2.1 + a.2.1 * b.1) + tangentPart z.2 (P.S.q z) b.2.2 ⬝ᵥ a.2.2 := by
  rw [P.metric_eq,value,show (atH z).2.1 = 0 from rfl,zero_mul,add_zero]
  exact product_origin P.S hz a b

def chart : Chart where
  S := P.S
  M := P.metric
  origin _ hz := P.origin hz
  affine z _ := by rw [P.transverse];simp [jet,q,ell]
  adapted z _ a := by rw [P.transverse];simp [jet,q,other]
  torsion_C2 := P.metric.torsion_smooth (P.smooth.of_le (by simp))
  transverse_C2 := P.metric.transverse_smooth (P.smooth.of_le (by simp))

end Prescribed

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
