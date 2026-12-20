module

public import NullPenrose.Characteristic.GaussianProduct

/-!
# The curvature of a two-dimensional metric in hemisphere coordinates

The coefficients are functions of a single angular field on the sphere.
They require no radial or transverse extension of that field. The
Brioschi formula uses only derivatives in two orthonormal directions
of the given metric at the point.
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

namespace Coordinates

def erase (p : Event) := horizontal p.2.2

lemma erase_C2 : ContDiff ℝ 2 erase :=
  contDiff_const.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

lemma erase_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Event → F} (hf : ContDiff ℝ 1 f) (p a : Event) :
    fderiv ℝ (f ∘ erase) p a = fderiv ℝ f (erase p) (erase a) := by
  have hd : HasDerivAt (fun t => erase (affineLine p a t)) (erase a) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (affine_deriv p a).snd.snd)
  apply (derivative (hf.comp (erase_C2.of_le (by norm_num))) p a).unique
  exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by rw [affine_zero])

lemma restrict_second {f : Event → ℝ} (hf : ContDiff ℝ 2 f) (a b : V3) :
    fderiv ℝ (fderiv ℝ (f ∘ erase)) 0 (horizontal a) (horizontal b) =
      fderiv ℝ (fderiv ℝ f) 0 (horizontal a) (horizontal b) := by
  have hf' := hf.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hb := hf.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)
  have hd := ((hf.comp erase_C2).fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2))
  have h₁ := (derivative hd 0 (horizontal a)).clm_apply (hasDerivAt_const (0:ℝ) (horizontal b))
  have h₂ := (derivative (hb.comp (erase_C2.of_le (by norm_num))) 0 (horizontal a)).clm_apply
    (hasDerivAt_const (0:ℝ) (horizontal b))
  rw [erase_derivative hb] at h₂
  simp only [map_zero,add_zero] at h₁ h₂
  exact h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall fun _ => erase_derivative hf' _ _))

def freeze (g : Coefficients) : Coefficients := fun c e => g c e ∘ erase

lemma freeze_brioschi (g : Coefficients) (hg : ∀ a b, ContDiff ℝ 2 (g a b)) (a b : V3) :
    brioschi (freeze g) (horizontal a) (horizontal b) =
      brioschi g (horizontal a) (horizontal b) := by
  have hd (u : V3) (v w : Event) : d (freeze g) (horizontal u) v w = d g (horizontal u) v w :=
    erase_derivative ((hg v w).of_le (by norm_num)) _ _
  have hh (u v : V3) (w x : Event) : dd (freeze g) (horizontal u) (horizontal v) w x =
      dd g (horizontal u) (horizontal v) w x := restrict_second (hg w x) _ _
  simp only [brioschi,principal,screen,lower,hd,hh]

end Coordinates

namespace Surface

open Gaussian.Normal

/-- The actual chart metric in a fixed angular level. -/
def chart (q : V3 → Endo) (x : V3) : Coefficients := fun c e p =>
  let y := horizontal x
  let w := Coordinates.erase p
  let X := (point y w).2.2
  productMetric X (q X) (J y w c) (J y w e)

def gauss (q : V3 → Endo) (x a b : V3) :=
  Coordinates.brioschi (chart q x) (horizontal a) (horizontal b)

structure Pair (q : V3 → Endo) (x a b : V3) : Prop where
  ha : a ⬝ᵥ x = 0
  hb : b ⬝ᵥ x = 0
  haa : q x a ⬝ᵥ a = 1
  hbb : q x b ⬝ᵥ b = 1
  hab : q x b ⬝ᵥ a = 0

lemma slice (S : ScreenMetric) (s : ℝ) (x : V3) :
    chart (fun y => S.q (s,y)) x =
      Coordinates.freeze ((productRaw S).pull (atH (s,x))) := by
  funext c e p
  let z := atH (s,x)
  let w := Coordinates.erase p
  have hs : foot (point z w) = (s,(point z w).2.2) := by
    simp [z,w,Coordinates.erase,foot,point,N,horizontal,atH]
  change _ = productMetric (point z w).2.2 (S.q (foot (point z w))) (J z w c) (J z w e)
  rw [hs]
  rfl

theorem level (S : ScreenMetric) (h : S.NullConvergence)
    {s θ φ : ℝ} (hs : s ∈ Icc 0 (S.T (nVec θ φ))) {a b : V3}
    (F : Pair (fun y => S.q (s,y)) (nVec θ φ) a b) :
    gauss (fun y => S.q (s,y)) (nVec θ φ) a b = S.intrinsicGauss s θ φ := by
  rw [gauss, slice, Coordinates.freeze_brioschi _ ((productRaw S).pull_C2 _)]
  exact (productChart S).brioschi_frame h hs ⟨F.ha,F.hb,F.haa,F.hbb,F.hab⟩

end Surface

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
