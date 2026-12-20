module

public import NullPenrose.Uniformization.FGGaussianBoundary


/-!
# Gaussian component hypotheses and the initial area

The affine derivative of the local area radius and the normalized
sphere integral are computed in the meridian frame. The null
contraction may be tested in any one orthonormal frame at each point.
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


namespace AffineChart

abbrev Sky := ℝ × ℝ

/-- Direct component version of the Gaussian hypotheses. Only the
chosen spacelike pair is needed to compute the null contraction. -/
def Conditions (M : Raw) (ν : ℝ) : Prop :=
  ∀ s ≥ 0, ∀ x ∈ S2, let y := atH (s,x)
    (∀ b, M.g y ell b = -b.2.1 ∧ M.g y other b = -b.1) ∧ M.d y other ell ell = 0 ∧
    (∀ b ≠ 0, b ⬝ᵥ x = 0 → 0 < M.g y (horizontal b) (horizontal b)) ∧
    ∃ u v, u ⬝ᵥ x = 0 ∧ v ⬝ᵥ x = 0 ∧
      let i := horizontal u
      let j := horizontal v
      M.g y i i = 1 ∧ M.g y j j = 1 ∧ M.g y i j = 0 ∧
      (s = 0 → 0 ≤ M.K y i other i + M.K y j other j) ∧
      ∀ b : Event, Tan x b → 0 ≤ b.1 → 0 ≤ b.2.1 → M.g y b b ≤ 0 →
        0 ≤ M.einstein ν y i j ell b

variable {M : Raw} {ν : ℝ}

def source (M : Raw) (hd : ContDiff ℝ 6 M.g) (hc : Conditions M ν) : Source where
  M := M
  smooth := hd
  split z hx hs := ⟨hx,fun a => ((hc z.1 hs z.2 hx).1 a).1,
    fun a => ((hc z.1 hs z.2 hx).1 a).2⟩
  spacelike z hx hs _ hu hn := (hc z.1 hs z.2 hx).2.2.1 _ hn hu
  affine z hx hs := by
    rw [Raw.inaffinity,(hc z.1 hs z.2 hx).2.1,zero_div]

lemma standard {s : ℝ} {x u v : V3} (h : M.Split (atH (s,x)))
    (hu : u ⬝ᵥ x = 0) (hv : v ⬝ᵥ x = 0)
    (huu : M.g (atH (s,x)) (horizontal u) (horizontal u) = 1)
    (hvv : M.g (atH (s,x)) (horizontal v) (horizontal v) = 1)
    (huv : M.g (atH (s,x)) (horizontal u) (horizontal v) = 0) :
    (Tetrad.standard (horizontal u) (horizontal v)).Valid M (atH (s,x)) := by
  refine ⟨h.hx,Collar.tan_ell _,Collar.tan_other _,hu,hv,?_,?_,?_,?_,?_,?_,?_,huu,huv,hvv⟩
  all_goals
    simp only [Tetrad.standard,h.hl,h.hn]
    simp [ell,other,horizontal]

lemma hypotheses (hd : ContDiff ℝ 6 M.g) (hc : Conditions M ν) :
    (source M hd hc).Hypotheses ν where
  trapped x hx := by
    obtain ⟨u,v,hu,hv,huu,hvv,huv,h,_⟩ := (hc 0 le_rfl x hx).2.2.2
    exact ⟨horizontal u,horizontal v,standard ((source M hd hc).split (0,x) hx le_rfl)
      hu hv huu hvv huv,h rfl⟩
  dominant z hx hs := by
    obtain ⟨u,v,hu,hv,huu,hvv,huv,_,h⟩ := (hc z.1 hs z.2 hx).2.2.2
    exact ⟨horizontal u,horizontal v,standard ((source M hd hc).split z hx hs)
      hu hv huu hvv huv,h⟩

variable {S : Source} {q : Base → Endo} {c : V3 → ℝ}

def level (q : Base → Endo) (w : Sky) (s : ℝ) :=
  Matrix.det (block (axes w) (q (s,nVec w.1 w.2)))

def areaRadius (q : Base → Endo) :=
  Real.sqrt (∫ w, Real.sqrt (level q w 0) ∂skyProb)

def Metric (S : Source) (q : Base → Endo) : Prop :=
  ∀ s x u v, q (s,x) u ⬝ᵥ v = S.M.g (atH (s,x)) (horizontal v) (horizontal u)

lemma Metric.eq (hq : Metric S q) : q = S.angular := by
  funext z
  ext1 u
  have h (v : V3) : (q z u - S.angular z u) ⬝ᵥ v = 0 := by
    rw [sub_dotProduct,hq z.1 z.2,S.angular_pair,sub_self]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (h _))

lemma Metric.radius (hq : Metric S q) (w : Sky) (s : ℝ) :
    Rest.Geometry.radius (skyPt w) (S.angular (s,pt (skyPt w))) =
      Real.sqrt (Real.sqrt (level q w s)) := by
  rw [Rest.Geometry.radius,Rest.Geometry.gramDet,pt_skyPt,det_block (axes_frame w),hq.eq]
  rfl

lemma Metric.area (hq : Metric S q) :
    Integrable (fun w => Real.sqrt (level q w 0)) skyProb ∧ areaRadius q = S.initialRadius := by
  let f : Sph → ℝ := fun x => Rest.Geometry.radius x (S.angular (0,pt x)) ^ 2
  have hc : Continuous f := ((S.sheet 0).radius_cont.comp
    (continuous_id.prodMk continuous_const)).pow 2
  have he : (fun w => Real.sqrt (level q w 0)) = (fun w => f (skyPt w)) := by
    funext w
    dsimp only [f]
    rw [hq.radius,Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [areaRadius,he]
  refine ⟨integrable_skyProb (hc.comp continuous_skyPt).continuousOn,?_⟩
  rw [← integral_skyMeasure (f := f) hc.aestronglyMeasurable]
  rfl

def Speed (q : Base → Endo) (c : V3 → ℝ) : Prop :=
  ∀ w, c (nVec w.1 w.2) = deriv (fun s => Real.sqrt (Real.sqrt (level q w s))) 0

lemma Metric.speed (hq : Metric S q) (he : Speed q c) (x : Sph) : c (pt x) = S.initialSpeed x := by
  obtain ⟨w,hw⟩ := represents x
  have hx : skyPt w = x := by
    apply Subtype.ext
    ext i
    exact congrFun ((pt_skyPt w).trans hw) i
  rw [← hx,Source.initialSpeed]
  simp_rw [hq.radius,pt_skyPt]
  exact he w

end AffineChart
end GaussianEnd

end NullPenrose.Uniformization.FG
end
