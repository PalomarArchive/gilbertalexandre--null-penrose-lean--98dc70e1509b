module

public import NullPenrose.Characteristic.SpinMetric

/-!
# The Lorentz connection on the null sheet

A vector in the coordinate tangent bundle is first lifted by the
tetrad. In this bundle the background connection is the round one.
The correction is a skew endomorphism of the product null metric.
Differentiating the tetrad in all four directions recovers the ordinary
metric compatibility identity.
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

lemma lift_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Base → F} (hG : ContDiff ℝ 2 G) (z : Base) (a : Event) :
    HasDerivAt (fun t => G (foot (Collar.line z a t))) (fderiv ℝ G z (foot a)) 0 :=
  ((hG.differentiable (by norm_num)) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (Collar.foot_line z a) (by simp [Collar.line_zero, foot, atH])

lemma flat_symm (v w : Spin) : flat v w = flat w v := by
  rw [Collar.Fields.flat, Collar.Fields.flat, dotProduct_comm]
  ring

lemma flat_add (a b c : Spin) : flat (a + b) c = flat a c + flat b c := by
  simp only [Collar.Fields.flat, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

lemma flat_proj {x : V3} {a : Spin} (ha : Tan x a) (b : Spin) :
    flat (proj x b) a = flat b a := by
  simp only [Collar.Fields.flat, proj, tproj_dot_tan ha]

namespace Data

variable (D : Data)

def F (z : Base) (a : Event) := D.V z a.2.2 - a.2.1 • D.w z
def G (z : Base) (a : Event) := D.transShape z (D.frameE z a.2.2) + a.1 • D.w z
def h (z : Base) (a : Event) := D.twist z ⬝ᵥ a.2.2

def spin (z : Base) (a : Event) (v : Spin) : Spin :=
  (D.h z a * v.1 + D.G z a ⬝ᵥ v.2.2,
   -(D.h z a * v.2.1) + D.F z a ⬝ᵥ v.2.2,
   v.1 • D.F z a + v.2.1 • D.G z a + D.eta z a.2.2 • crossProduct z.2 v.2.2)

lemma spin_skew (z : Base) (a : Event) (v w : Spin) :
    flat (D.spin z a v) w + flat (D.spin z a w) v = 0 := by
  simp only [Collar.Fields.flat, spin, add_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [turn_skew _ w.2.2 v.2.2, dotProduct_comm w.2.2]
  ring

lemma F_tan {z : Base} (hx : z.2 ∈ S2) (a : Event) : D.F z a ⬝ᵥ z.2 = 0 := by
  rw [F, sub_dotProduct, smul_dotProduct, (D.V_plane hx).tangent, D.w_tan hx,
    smul_zero, sub_zero]

lemma G_tan {z : Base} (hx : z.2 ∈ S2) (a : Event) : D.G z a ⬝ᵥ z.2 = 0 := by
  rw [G, add_dotProduct, smul_dotProduct, (D.transShape_plane hx).tangent, D.w_tan hx,
    smul_zero, add_zero]

lemma spin_tan {z : Base} (hx : z.2 ∈ S2) (a : Event) (v : Spin) : Tan z.2 (D.spin z a v) := by
  simp [Tan, spin, add_dotProduct, smul_dotProduct, D.F_tan hx, D.G_tan hx, turn_tan]

lemma spin_C1 (a : Event) (v : Spin) : ContDiff ℝ 1 fun z => D.spin z a v := by
  have hw : ContDiff ℝ 1 D.w := D.w_C2.of_le (by norm_num)
  have hf : ContDiff ℝ 1 (fun z => D.F z a) :=
    (D.V_C1.clm_apply contDiff_const).sub ((contDiff_const (c := a.2.1)).smul hw)
  have hg : ContDiff ℝ 1 (fun z => D.G z a) :=
    ((D.transShape_C2.clm_apply (D.frameE_C2.clm_apply contDiff_const)).of_le
      (by norm_num)).add ((contDiff_const (c := a.1)).smul hw)
  have hh : ContDiff ℝ 1 (fun z => D.h z a) :=
    contDiff_dot (D.twist_C2.of_le (by norm_num)) contDiff_const
  exact ((hh.mul contDiff_const).add (contDiff_dot hg contDiff_const)).prodMk
    (((hh.mul contDiff_const).neg.add (contDiff_dot hf contDiff_const)).prodMk
      ((((contDiff_const (c := v.1)).smul hf).add ((contDiff_const (c := v.2.1)).smul hg)).add
        ((D.eta_C1 _).smul (cross_smooth contDiff_snd contDiff_const))))

lemma spin_add (z : Base) (a : Event) (v w : Spin) :
    D.spin z a (v + w) = D.spin z a v + D.spin z a w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [spin, Prod.fst_add, Prod.snd_add, dotProduct_add]
    ring
  · simp only [spin, Prod.fst_add, Prod.snd_add, dotProduct_add]
    ring
  · simp only [spin, Prod.fst_add, Prod.snd_add, add_smul, map_add, smul_add]
    abel

lemma spin_smul (z : Base) (a : Event) (r : ℝ) (v : Spin) :
    D.spin z a (r • v) = r • D.spin z a v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [spin, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
    ring
  · simp only [spin, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
    ring
  · simp only [spin, Prod.smul_fst, Prod.smul_snd, smul_add, map_smul, smul_smul, smul_eq_mul]
    rw [mul_comm _ r]

def generator (z : Base) (a : Event) : Spin →L[ℝ] Spin :=
  LinearMap.toContinuousLinearMap {
    toFun := D.spin z a
    map_add' := D.spin_add z a
    map_smul' := D.spin_smul z a
  }

lemma generator_C1 (a : Event) : ContDiff ℝ 1 (fun z => D.generator z a) :=
  contDiff_clm_apply_iff.mpr (D.spin_C1 a)

lemma spin_normal {z : Base} (hx : z.2 ∈ S2) (a : Event) :
    D.spin z a (horizontal z.2) = 0 := by
  simp [spin, horizontal, D.F_tan hx, D.G_tan hx, cross_self]

def liftJet (z : Base) (a b : Event) : Spin :=
  horizontal (fderiv ℝ D.frameE z (foot a) b.2.2 +
    a.2.1 • D.transShape z (D.frameE z b.2.2) + (2 * a.2.1 * b.1) • D.w z)

lemma lift_line (z : Base) (a b : Event) :
    HasDerivAt (fun t => D.lift (Collar.line z a t) b) (D.liftJet z a b) 0 := by
  have hE := lift_derivative D.frameE_C2 z a
  have hP := lift_derivative D.transShape_C2 z a
  have hw := lift_derivative D.w_C2 z a
  have ht := (hasDerivAt_id' (0 : ℝ)).mul_const a.2.1
  have hR := hE.add (ht.smul (hP.clm_comp hE))
  have hS := (ht.const_mul 2).smul hw
  have hl := (hR.clm_apply (hasDerivAt_const (0:ℝ) b.2.2)).add (hS.const_smul b.1)
  refine ((hasDerivAt_const (0:ℝ) b.1).prodMk
    ((hasDerivAt_const (0:ℝ) b.2.1).prodMk hl)).congr_deriv ?_
  simp [Collar.line_zero, liftJet, horizontal, foot, atH, smul_smul, mul_comm b.1]

lemma lift_diff (z : Base) (a b : Event) :
    fderiv ℝ (fun y => D.lift y b) (atH z) a = D.liftJet z a b :=
  ((((D.lift_C2 b).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (Collar.line_deriv z a) (Collar.line_zero z a).symm).unique (D.lift_line z a b)

def connection (z : Base) (a b : Event) : Spin :=
  proj z.2 (D.liftJet z a b) + D.spin z a (D.lift (atH z) b)

lemma connection_tan {z : Base} (hx : z.2 ∈ S2) (a b : Event) :
    Tan z.2 (D.connection z a b) := by
  change _ ⬝ᵥ z.2 = 0
  rw [connection, Prod.snd_add, Prod.snd_add, add_dotProduct]
  exact (congrArg₂ (· + ·) (show _ ⬝ᵥ z.2 = 0 from Collar.proj_tan hx _)
    (show _ ⬝ᵥ z.2 = 0 from D.spin_tan hx _ _)).trans (zero_add _)

lemma metric_diff (z : Base) (a b c : Event) :
    fderiv ℝ (fun y => D.metric y b c) (atH z) a =
    flat (D.liftJet z a b) (D.lift (atH z) c) +
    flat (D.liftJet z a c) (D.lift (atH z) b) := by
  have hb := (D.lift_line z a b).snd.snd
  have hc := (D.lift_line z a c).snd.snd
  have h := (hasDerivAt_dot hb hc).const_add (-(b.1 * c.2.1 + b.2.1 * c.1))
  refine ((((D.metric_C2 b c).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (Collar.line_deriv z a) (Collar.line_zero z a).symm).unique (h.congr_deriv ?_)
  simp [Collar.line_zero, Collar.Fields.flat, liftJet, horizontal, dotProduct_comm]

lemma compatible {z : Base} (hx : z.2 ∈ S2) (a b c : Event) :
    fderiv ℝ (fun y => D.metric y b c) (atH z) a =
    flat (D.connection z a b) (D.lift (atH z) c) +
    flat (D.connection z a c) (D.lift (atH z) b) := by
  erw [D.metric_diff, connection, connection, flat_add, flat_add,
    flat_proj (D.lift_tan (y := atH z) hx _), flat_proj (D.lift_tan (y := atH z) hx _)]
  linarith only [D.spin_skew z a (D.lift (atH z) b) (D.lift (atH z) c)]

end Data

end Horizon

end

end NullPenrose.ShearedFit
