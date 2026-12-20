module

public import NullPenrose.Characteristic.ImmersionPull

/-!
# Transfer from the sphere chart to arbitrary ambient coordinates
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

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Map4
variable (P : Map4 E) {y : Event}

def chart (y : Event) : Patch E where
  f := P.f ∘ localMap y
  smooth := (P.smooth.of_le (by norm_num)).comp (local_C3 y)

lemma center : (P.chart y).y = P.f y := by
  change P.f (localMap y 0) = _
  rw [local_zero]

lemma diff (p a : Event) : (P.chart y).D p a =
    P.D (localMap y p) (fderiv ℝ (localMap y) p a) := by
  exact congrArg (fun f : Event →L[ℝ] E => f a)
    (fderiv_comp p (P.smooth.differentiable (by norm_num) _) ((local_C3 y).differentiable
      (by norm_num) _))

lemma linear {a : Event} (ha : Tan y.2.2 a) : (P.chart y).L a = P.D y a := by
  rw [Patch.L,P.diff,local_center ha,local_zero]

lemma chart_frame {u v : Event} (hu : Tan y.2.2 u) (hv : Tan y.2.2 v) :
    (P.chart y).tetrad u v = P.frame y u v := by
  simp only [Patch.tetrad,frame,P.linear hu,P.linear hv,
    P.linear (ell_tan _),P.linear (other_tan _)]

variable (M : Ambient E) (hx : y.2.2 ∈ S2)
include hx

lemma coordinates {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    (P.chart y).metric M a b =ᶠ[𝓝 0] (P.pullback M).pull y a b ∘ (projectAt y) := by
  filter_upwards [local_tan hx] with p hp
  have he (c : Event) (hc : Tan y.2.2 c) :
      fderiv ℝ (localMap y) p c = Normal.J y (projectAt y p) c := by
    rw [local_diff,project_eq hc]
  have hm := P.metric M (hp a) (hp b)
  rw [Patch.metric,P.diff,P.diff,show (P.chart y).f p = P.f (localMap y p) from rfl,← hm,he _ ha,he _ hb]
  rfl

lemma first {a b c : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) :
    Coordinates.d ((P.chart y).metric M) a b c =
      Coordinates.d ((P.pullback M).pull y) a b c := by
  rw [Coordinates.d,Coordinates.d,(P.coordinates M hx hb hc).fderiv_eq,
    Coordinates.project_first ha ((P.pullback M).pull_C2 y b c)]

lemma second {a b c e : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c)
    (he : Tan y.2.2 e) :
    Coordinates.dd ((P.chart y).metric M) a b c e =
      Coordinates.dd ((P.pullback M).pull y) a b c e := by
  have hd := (P.coordinates M hx hc he).fderiv (𝕜 := ℝ)
  rw [Coordinates.dd,Coordinates.dd,hd.fderiv_eq,
    Coordinates.project_second ha hb ((P.pullback M).pull_C2 y c e)]

lemma lower {a b c : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) :
    Coordinates.lower ((P.chart y).metric M) a b c =
      (P.pullback M).K y a b c := by
  rw [← (P.pullback M).lower_eq hx a b c, Coordinates.lower,Coordinates.lower,
    P.first M hx ha hb hc,P.first M hx hb ha hc,P.first M hx hc ha hb]

theorem koszul {a b c : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) :
    (P.pullback M).K y a b c =
      M.K (P.f y) (P.D y a) (P.D y b) (P.D y c) +
      M.g (P.f y) ((P.chart y).H 0 a b) (P.D y c) := by
  rw [← P.lower M hx ha hb hc,(P.chart y).lower,P.center,P.linear ha,P.linear hb,P.linear hc]

lemma lower_eq {a b c : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) :
    Coordinates.lower ((P.chart y).metric M) a b c =
      Coordinates.lower ((P.pullback M).pull y) a b c :=
  (P.lower M hx ha hb hc).trans ((P.pullback M).lower_eq hx a b c).symm

lemma R_eq {u v a b c e : Event} (hu : Tan y.2.2 u) (hv : Tan y.2.2 v)
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) (he : Tan y.2.2 e) :
    Coordinates.R ((P.chart y).metric M) u v a b c e =
      Coordinates.R ((P.pullback M).pull y) u v a b c e := by
  have h₁ (d : Event) (hd : Tan y.2.2 d) :=
    P.lower_eq M hx ha hc hd
  have h₂ (d : Event) (hd : Tan y.2.2 d) :=
    P.lower_eq M hx hb he hd
  have h₃ (d : Event) (hd : Tan y.2.2 d) :=
    P.lower_eq M hx hb hc hd
  have h₄ (d : Event) (hd : Tan y.2.2 d) :=
    P.lower_eq M hx ha he hd
  simp only [Coordinates.R,Coordinates.principal,Coordinates.screen,Coordinates.normals,
    P.second M hx ha hc hb he,P.second M hx hb he ha hc,P.second M hx ha he hb hc,P.second M hx hb hc ha he,
    h₁ _ hu,h₁ _ hv,h₁ _ (ell_tan _),h₁ _ (other_tan _),
    h₂ _ hu,h₂ _ hv,h₂ _ (ell_tan _),h₂ _ (other_tan _),
    h₃ _ hu,h₃ _ hv,h₃ _ (ell_tan _),h₃ _ (other_tan _),
    h₄ _ hu,h₄ _ hv,h₄ _ (ell_tan _),h₄ _ (other_tan _)]

omit hx in
lemma tensor {u v : Event} (ht : (Tetrad.standard u v).Valid (P.pullback M) y)
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 4) {a b c e : Event}
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) (he : Tan y.2.2 e) :
    Coordinates.R ((P.pullback M).pull y) u v a b c e =
      (P.frame y u v).R M (P.f y) (P.D y a) (P.D y b) (P.D y c) (P.D y e) := by
  have hu : Tan y.2.2 u := ht.hu
  have hv : Tan y.2.2 v := ht.hv
  have hv' : ((P.chart y).tetrad u v).Valid M (P.chart y).y := by
    rw [P.chart_frame hu hv,P.center]
    exact P.valid M ht
  rw [← P.R_eq M ht.hx hu hv ha hb hc he, (P.chart y).riemann M hd hv',
    P.chart_frame hu hv,P.center,P.linear ha,P.linear hb,P.linear hc,P.linear he]

end Map4

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
