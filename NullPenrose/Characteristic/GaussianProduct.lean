module

public import NullPenrose.Characteristic.GaussianIntrinsic

/-!
# The product extension of a time-dependent screen metric

Every screen metric determines a Gaussian-null metric without auxiliary
torsion or transverse shape. This auxiliary metric makes the coordinate
curvature calculation depend only on the given angular coefficients.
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

/-- A symmetric bilinear function on the ambient space as a continuous
bilinear form. -/
def form (B : Event → Event → ℝ)
    (hs : ∀ a b, B a b = B b a)
    (ha : ∀ a b c, B (a+b) c = B a c + B b c)
    (hr : ∀ a b r, B (r • a) b = r * B a b) : Form :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => LinearMap.toContinuousLinearMap {
      toFun := B a
      map_add' := by intro b c; rw [hs,ha,hs b a,hs c a]
      map_smul' := by intro r b; rw [hs,hr,hs b a]; rfl
    }
    map_add' := fun a b => ContinuousLinearMap.ext (ha a b)
    map_smul' := fun r a => ContinuousLinearMap.ext (fun b => hr a b r)
  }

def productMetric (x : V3) (A : Endo) (a b : Event) :=
  -(a.1 * b.2.1 + a.2.1 * b.1) +
    (tangentPart x A b.2.2 ⬝ᵥ a.2.2 + tangentPart x A a.2.2 ⬝ᵥ b.2.2) / 2

lemma product_symm (x : V3) (A : Endo) (a b : Event) :
    productMetric x A a b = productMetric x A b a := by
  unfold productMetric
  ring

lemma product_add (x : V3) (A : Endo) (a b c : Event) :
    productMetric x A (a+b) c = productMetric x A a c + productMetric x A b c := by
  simp only [productMetric, Prod.fst_add, Prod.snd_add, map_add, add_dotProduct, dotProduct_add]
  ring

lemma product_smul (x : V3) (A : Endo) (a b : Event) (r : ℝ) :
    productMetric x A (r • a) b = r * productMetric x A a b := by
  simp only [productMetric, Prod.smul_fst, Prod.smul_snd, map_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

def productForm (q : Base → Endo) (y : Event) :=
  form (productMetric y.2.2 (q (foot y))) (product_symm _ _) (product_add _ _) (product_smul _ _)

lemma product_C2 {q : Base → Endo} (hq : ContDiff ℝ 2 q) :
    ContDiff ℝ 2 (productForm q) := by
  have ht := smooth_tangentPart (contDiff_snd.comp contDiff_snd) (hq.comp foot_C2)
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
  exact contDiff_const.add (((contDiff_dot (ht.clm_apply contDiff_const) contDiff_const).add
    (contDiff_dot (ht.clm_apply contDiff_const) contDiff_const)).div_const 2)

def productRaw (S : ScreenMetric) : Raw where
  g := productForm S.q
  smooth := product_C2 (S.smooth.of_le (by norm_num))
  symm := fun y => product_symm y.2.2 _
  normal y hx b := by
    have ht := plane_project hx (S.q (foot y))
    change productMetric y.2.2 (S.q (foot y)) (horizontal y.2.2) b = _
    simp [productMetric,horizontal,ht.normal,ht.tangent]

lemma product_origin (S : ScreenMetric) {z : Base} (hz : z ∈ tube S.T) (a b : Event) :
    (productRaw S).g (atH z) a b =
      -(a.1 * b.2.1 + a.2.1 * b.1) + tangentPart z.2 (S.q z) b.2.2 ⬝ᵥ a.2.2 := by
  have hs : dual (tangentPart z.2 (S.q z)) = tangentPart z.2 (S.q z) := by
    rcases z with ⟨s,x⟩
    obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
    refine map_dual (axes_frame (θ,φ)) (plane_project hz.1 _) ?_
    rw [block_tangentPart (axes_frame (θ,φ))]
    exact S.symmetric (θ,φ) _ hz.2
  have hh := dual_dot (tangentPart z.2 (S.q z)) a.2.2 b.2.2
  rw [hs] at hh
  change productMetric z.2 (S.q z) a b = _
  rw [productMetric,hh]
  ring

lemma product_derivative (S : ScreenMetric) (z : Base) (a b : Event) :
    (productRaw S).d (atH z) other a b = 0 := by
  apply ((productRaw S).first (atH z) other a b).unique
  have h : (fun t => (productRaw S).g (affineLine (atH z) other t) a b) =
      (fun _ => productMetric z.2 (S.q z) a b) := by
    funext t
    change productMetric (affineLine (atH z) other t).2.2
      (S.q (foot (affineLine (atH z) other t))) a b = _
    simp [foot, affineLine, atH, other]
  rw [h]
  exact hasDerivAt_const ..

lemma product_torsion (S : ScreenMetric) : (productRaw S).torsion = 0 := by
  ext z i
  simp [Raw.torsion,product_derivative]

lemma product_transverse (S : ScreenMetric) : (productRaw S).transverse = 0 := by
  ext z a i
  change (productRaw S).d (atH z) other (horizontal a) (horizontal (Pi.single i 1)) / 2 = 0
  rw [product_derivative, zero_div]

def productChart (S : ScreenMetric) : Chart where
  S := S
  M := productRaw S
  origin := fun _ hz => product_origin S hz
  adapted := fun z _ b => product_derivative S z other b
  affine := fun z _ => product_derivative S z ell ell
  torsion_C2 := by rw [product_torsion]; exact contDiff_const
  transverse_C2 := by rw [product_transverse]; exact contDiff_const

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
