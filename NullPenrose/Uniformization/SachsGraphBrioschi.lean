module

public import NullPenrose.Uniformization.SachsGraphChart

/-!
# The curvature in a fixed tangent plane

The first term below is the contribution of the curvature of the
unit sphere. The next two terms use the first and second round
covariant derivatives. Scaling the axes keeps all derivatives on
the same frame before and after a change of section.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.Bondi.Rest.Affine
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky
open NullPenrose.ShearedFit NullPenrose.Characteristic
open NullPenrose.ShearedFit.Horizon.Gaussian
open Luminosity Ambient NullPenrose.Potential.Schauder

namespace SachsGraph

open NullPenrose.ShearedFit.Horizon
open Collar (horizontal)

def principal (q : V3 → End3) (y u v : V3) :=
  (ddQ q y u v v u + ddQ q y v u u v - ddQ q y u u v v - ddQ q y v v u u) / 2

def lowerTerm (q : V3 → End3) (y u v a : V3) :=
  koszul q u v a y * koszul q v u a y - koszul q v v a y * koszul q u u a y

def pairTerm (q : V3 → End3) (y u v : V3) :=
  lowerTerm q y u v u + lowerTerm q y u v v

def curvature (q : V3 → End3) (y u v : V3) :=
  (u ⬝ᵥ u + v ⬝ᵥ v) / 2 + principal q y u v + pairTerm q y u v

namespace Angular
variable {q : V3 → End3} {x : Sph} {u v : V3} (H : Angular q)
include H

lemma lower {a b c : V3} (ha : a ⬝ᵥ pt x = 0) (hb : b ⬝ᵥ pt x = 0)
    (hc : c ⬝ᵥ pt x = 0) :
    Coordinates.lower (H.raw.pull (horizontal (pt x))) (horizontal a)
      (horizontal b) (horizontal c) = koszul q a b c (pt x) := by
  change (H.raw.D _ _ _ _ + H.raw.D _ _ _ _ - H.raw.D _ _ _ _) / 2 = _
  rw [H.first ha hb hc,H.first hb ha hc,H.first hc ha hb]
  rfl

lemma principal_eq (F : Dyad x (q (pt x)) u v) :
    Coordinates.principal (H.raw.pull (horizontal (pt x)))
      (horizontal u) (horizontal v) (horizontal v) (horizontal u) =
      (u ⬝ᵥ u + v ⬝ᵥ v) / 2 + principal q (pt x) u v := by
  change (H.raw.D2 _ _ _ _ _ + H.raw.D2 _ _ _ _ _ -
    H.raw.D2 _ _ _ _ _ - H.raw.D2 _ _ _ _ _) / 2 = _
  rw [H.second F.hu F.hv F.hv F.hu,H.second F.hv F.hu F.hu F.hv,
    H.second F.hu F.hu F.hv F.hv,H.second F.hv F.hv F.hu F.hu,F.huu,F.hvv,F.huv,F.hvu]
  unfold principal
  ring

theorem brioschi (F : Dyad x (q (pt x)) u v) :
    Surface.gauss q (pt x) u v = curvature q (pt x) u v := by
  have he : Surface.chart q (pt x) = Coordinates.freeze (H.raw.pull (horizontal (pt x))) := rfl
  rw [Surface.gauss,he,Coordinates.freeze_brioschi _ (H.raw.pull_C2 _),
    Coordinates.brioschi,H.principal_eq F,Coordinates.screen,Coordinates.screen]
  rw [H.lower F.hu F.hv F.hu,H.lower F.hv F.hu F.hu,H.lower F.hu F.hv F.hv,
    H.lower F.hv F.hu F.hv,H.lower F.hv F.hv F.hu,H.lower F.hu F.hu F.hu,
    H.lower F.hv F.hv F.hv,H.lower F.hu F.hu F.hv]
  unfold curvature pairTerm lowerTerm
  ring

omit H in
lemma dQ_scale (q : V3 → End3) (b c e y : V3) (t : ℝ) :
    dQ q (t • b) (t • c) (t • e) y = (t^3) * dQ q b c e y := by
  simp only [dQ,map_smul,smul_apply,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma ddQ_scale (a b c e y : V3) (t : ℝ) :
    ddQ q y (t • a) (t • b) (t • c) (t • e) = (t^4) * ddQ q y a b c e := by
  have he : dQ q (t • b) (t • c) (t • e) = t^3 • dQ q b c e :=
    funext fun w => dQ_scale _ _ _ _ w t
  rw [ddQ,he,fderiv_const_smul ((dQ_smooth H.smooth b c e).differentiable one_ne_zero y),
    smul_apply,map_smul,smul_eq_mul,smul_eq_mul,ddQ]
  ring

omit H in
lemma koszul_scale (q : V3 → End3) (b c e y : V3) (t : ℝ) :
    koszul q (t • b) (t • c) (t • e) y = (t^3) * koszul q b c e y := by
  simp only [koszul,dQ_scale]
  ring

lemma curvature_scale (y u v : V3) (t : ℝ) :
    curvature q y (t • u) (t • v) =
      t^2 * ((u ⬝ᵥ u + v ⬝ᵥ v) / 2) + t^4 * principal q y u v + t^6 * pairTerm q y u v := by
  simp only [curvature,principal,pairTerm,lowerTerm,H.ddQ_scale,koszul_scale,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem rescaled {g : End3} {r : ℝ} (hr : 0 < r) (F : Dyad x g u v)
    (he : q (pt x) = r^2 • g) :
    r^2 * Surface.gauss q (pt x) (r⁻¹ • u) (r⁻¹ • v) =
      (u ⬝ᵥ u + v ⬝ᵥ v) / 2 + principal q (pt x) u v / r^2 + pairTerm q (pt x) u v / r^4 := by
  have hp := F.as_pair hr he
  have h' : Dyad x (q (pt x)) (r⁻¹ • u) (r⁻¹ • v) :=
    ⟨H.normal x,H.symm x,hp.ha,hp.hb,hp.haa,hp.hbb,hp.hab⟩
  rw [H.brioschi h', H.curvature_scale]
  field_simp

end Angular

end SachsGraph

end NullPenrose.Uniformization.Bondi.Rest.Affine
