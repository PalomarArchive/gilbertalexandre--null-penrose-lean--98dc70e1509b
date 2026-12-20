module

public import NullPenrose.Characteristic.ImmersionSphere

/-!
# The Einstein tensor of the pulled-back cylinder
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


end Immersion

namespace Raw.Split
variable {M : Raw} {y : Event} (h : M.Split y)
include h

lemma pull_second {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (c e : Event) :
    Coordinates.dd (M.pull y) a b c e =
      M.G y a b c e + inner a c * M.Q y b e +
        inner a e * M.Q y b c +
        inner b c * M.Q y a e +
        inner b e * M.Q y a c := by
  change M.D2 y a b c e = _
  rw [M.second_coordinate (y := y) h.hx ha hb, h.angular, h.angular,
    h.angular, h.angular]

/-- The full four-index Christoffel formula of the coordinate metric
agrees with the product-background expression. -/
theorem coordinates (u v : Event) {a b c e : Event}
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) (he : Tan y.2.2 e) :
    Coordinates.R (M.pull y) u v a b c e = M.R y u v a b c e := by
  rw [Coordinates.R, M.inverse_pair (y := y) h.hx, M.inverse_pair (y := y) h.hx,
    M.R_formula, Coordinates.principal, h.pull_second ha hc, h.pull_second hb he,
    h.pull_second ha he, h.pull_second hb hc]
  simp only [inner_symm b a, inner_symm c b, inner_symm e a, inner_symm e b,
    inner_symm c a, inner_symm e c, M.Q_symm _ b a, M.Q_symm _ c b, M.Q_symm _ e a,
    M.Q_symm _ e b, M.Q_symm _ c a, M.Q_symm _ e c]
  ring

end Raw.Split

namespace Immersion
namespace Map4
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Map4 E) (M : Ambient E) (hd : Module.finrank ℝ E = 4)
    {y u v : Event} (h : (P.pullback M).Split y)
    (ht : (Tetrad.standard u v).Valid (P.pullback M) y)
include hd h ht

lemma riemann_map {a b c e : Event}
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) (he : Tan y.2.2 e) :
    (P.pullback M).R y u v a b c e =
      (P.frame y u v).R M (P.f y) (P.D y a) (P.D y b) (P.D y c) (P.D y e) := by
  rw [← h.coordinates _ _ ha hb hc he]
  exact P.tensor M ht hd ha hb hc he

lemma ricci_map {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    (P.pullback M).ricci y u v a b =
      (P.frame y u v).ricci M (P.f y) (P.D y a) (P.D y b) := by
  rw [Raw.ricci,P.riemann_map M hd h ht (show Tan y.2.2 u from ht.hu) ha hb (show Tan y.2.2 u from ht.hu),
    P.riemann_map M hd h ht (show Tan y.2.2 v from ht.hv) ha hb (show Tan y.2.2 v from ht.hv),
    P.riemann_map M hd h ht (ell_tan _) ha hb (other_tan _),
    P.riemann_map M hd h ht (other_tan _) ha hb (ell_tan _)]
  rfl

lemma scalar_map :
    (P.pullback M).scalar y u v = (P.frame y u v).scalar M (P.f y) := by
  rw [Raw.scalar,P.ricci_map M hd h ht (show Tan y.2.2 u from ht.hu) (show Tan y.2.2 u from ht.hu),
    P.ricci_map M hd h ht (show Tan y.2.2 v from ht.hv) (show Tan y.2.2 v from ht.hv),
    P.ricci_map M hd h ht (ell_tan _) (other_tan _),
    P.ricci_map M hd h ht (other_tan _) (ell_tan _)]
  rfl

theorem einstein_map (ν : ℝ) {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    (P.pullback M).einstein ν y u v a b =
      (P.frame y u v).einstein M ν (P.f y) (P.D y a) (P.D y b) := by
  rw [Raw.einstein,P.ricci_map M hd h ht ha hb,P.scalar_map M hd h ht,
    P.metric M (y := y) ha hb]
  rfl

end Map4

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
