module

public import NullPenrose.Characteristic.MaxwellRN
public import NullPenrose.Characteristic.MobiusClassification
public import NullPenrose.Uniformization.FGRestFlux

/-!
# Positive terminal graphs on the equality sheet

Every positive smooth graph in the original affine coordinate gives
a finite expanding cylinder. Its rest sky is the same change of labels
on all these graphs. The null expansion and conformal factor follow
directly from the intrinsic radial metric.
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


namespace BoundaryMaxwell

open EM NullPenrose.ChargedPenrose AffineChart

namespace Slices

variable {S : Source} {O V : Observer} {a Q ν : ℝ} {W U : TwoForm}
    (m : Matter S W U ν) (h : RNGeometry (reframe (S.sheet ν) O V) a Q)
    (ha : 0 < a)


def point (O V : Observer) (x : Sph) (s : ℝ) : Event :=
  atH (s,pt ((skyChange O V).φ x))

def lift (O V : Observer) (x : Sph) (u : V3) : Event :=
  horizontal ((skyChange O V).frame (pt x) u)

def slope (S : Source) (O V : Observer) (ν : ℝ) (x : Sph) :=
  (reframe (S.sheet ν) O V).speed x

include h in
lemma metric (x : Sph) {s : ℝ} (hs : 0 ≤ s)
    {u v : V3} (hu : u ⬝ᵥ pt x = 0) (hv : v ⬝ᵥ pt x = 0) :
    S.M.g (point O V x s) (lift O V x u) (lift O V x v) =
      (a+slope S O V ν x*s)^2 * (u ⬝ᵥ v) := by
  let H := skyChange O V
  have hp := h.metric x s hs v u hv hu
  change Global.transpose (H.frame (pt x))
    (S.angular (s,pt (H.φ x)) (H.frame (pt x) v)) ⬝ᵥ u = _ at hp
  rw [Global.transpose_dot,S.angular_pair,dotProduct_comm v u] at hp
  exact hp

include h ha in
lemma expanding_lift (x : Sph) {s : ℝ} (hs : 0 < s) {u : V3} (hu : u ⬝ᵥ pt x = 0)
    (he : S.M.g (point O V x s) (lift O V x u) (lift O V x u) = 1) :
    0 < S.M.d (point O V x s) ell (lift O V x u) (lift O V x u) := by
  let k := slope S O V ν x
  have hk : 0 < k := h.expanding x
  have hp : 0 < u ⬝ᵥ u := by
    rw [metric h x hs.le hu hu] at he
    exact pos_of_mul_pos_right (he.symm ▸ zero_lt_one : (0:ℝ) < _ * _) (sq_nonneg _)
  have hd : HasDerivAt (point O V x) ell s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s ((0:ℝ),pt ((skyChange O V).φ x)))
  let i := lift O V x u
  have hh := ((S.M.component_C2 i i).differentiable (by norm_num) (point O V x s)
    ).hasFDerivAt.comp_hasDerivAt s hd
  have hl : (fun t => S.M.g (point O V x t) i i) =ᶠ[𝓝 s]
      fun t => (a+k*t)^2*(u ⬝ᵥ u) := by
    filter_upwards [le_mem_nhds hs] with t ht
    exact metric h x ht hu hu
  have hm := (((((hasDerivAt_id' s).const_mul k).const_add a).pow 2).mul_const (u ⬝ᵥ u)
    ).congr_of_eventuallyEq hl
  rw [Raw.d_eq,hh.unique hm]
  positivity


include h ha in
lemma expanding_screen (x : Sph) {s : ℝ} (hs : 0 < s)
    {i : Event} (hi : Tan (point O V x s).2.2 i)
    (hl : S.M.g (point O V x s) ell i = 0) (hn : S.M.g (point O V x s) other i = 0)
    (he : S.M.g (point O V x s) i i = 1) :
    0 < S.M.K (point O V x s) i ell i := by
  have ht := horizontal_of_orthogonal
    (S.split (s,pt ((skyChange O V).φ x)) (pt_dot_self _) hs.le) hl hn
  obtain ⟨u,hu,heq⟩ := frame_onto (skyChange O V) (x := x) (u := i.2.2) hi
  have hu' : lift O V x u = i := by rw [lift,heq,ht]
  have hd := expanding_lift h ha x hs hu (by rwa [hu'])
  rw [hu'] at hd
  rw [Raw.K,S.M.d_symm _ i ell i]
  linarith

include h ha in
lemma expanding (K : Source.Cut) : FinallyExpanding S.M K.T := by
  intro y hy
  obtain ⟨y,rfl⟩ := Relabel.unit hy
  obtain ⟨x,rfl⟩ := (skyChange O V).φ.surjective y
  let z := (skyChange O V).φ x
  have hp := K.positive (pt z) (pt_dot_self _)
  obtain ⟨⟨i,j⟩,hv⟩ := S.valid (z,K.T (pt z))
  rw [Source.point_eq hp.le] at hv
  refine ⟨i,j,hv,add_pos ?_ ?_⟩
  · exact expanding_screen h ha x hp hv.hu hv.lu hv.nu hv.uu
  · exact expanding_screen h ha x hp hv.hv hv.lv hv.nv hv.vv

def coordinates (O V : Observer) : Relabel where
  Φ := (skyChange O V).φ.symm
  F := (skyChange O V).G
  φ := (skyChange O V).F
  hF x := (skyChange O V).symm.diff x
  hφ := (Mobius.act_C6 O.v O.t).comp (Mobius.act_C6 V.v (-V.t))
  forward x := ((skyChange O V).g_eq x).symm
  inverse x := ((skyChange O V).f_eq x).symm


variable (K : Source.Cut)

abbrev cylinder : Segment := Source.segment m.full K (expanding h ha K)

/-- Every positive smooth terminal graph can be used, including the
constant-time slices of the original Gaussian chart. -/
def sky : Affine.Sky (cylinder m h ha K).geometry where
  φ := (coordinates O V).φ
  smooth := (coordinates O V).hφ
  bij := (coordinates O V).bij
  conformal x hx := by
    obtain ⟨x,rfl⟩ := Relabel.unit hx
    let H := skyChange O V
    let y := pt (H.φ x)
    have hp := K.positive y (pt_dot_self _)
    have hk : 0 < slope S O V ν x := h.expanding x
    refine ⟨a+slope S O V ν x*K.T y,add_pos ha (mul_pos hk hp),?_⟩
    intro u v hu hv
    change S.M.g (atH (K.T (H.F (pt x)),H.F (pt x))) (horizontal (fderiv ℝ H.F (pt x) u))
      (horizontal (fderiv ℝ H.F (pt x) v)) = _
    rw [H.f_eq,← H.frame_tangent ((dotProduct_comm _ _).trans hu),
      ← H.frame_tangent ((dotProduct_comm _ _).trans hv)]
    exact metric h x hp.le hu hv

def fixed (K : ℝ) (hK : 0 < K) : Source.Cut := ⟨fun _ => K,contDiff_const,fun _ _ => hK⟩

end Slices
end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
