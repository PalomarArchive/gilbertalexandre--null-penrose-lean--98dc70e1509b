module

public import NullPenrose.Uniformization.FGMaxwellDual

/-!
# Coordinate Einstein–Maxwell hypotheses and initial charge

Closure, the six oriented Hodge relations and the residual contraction in
a Gaussian frame give the invariant matter hypotheses. The initial charge
is computed using the actual area density and the flux of the two-form
through the initial sphere.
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
variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer}
    {W U : TwoForm} {P : ℝ → Cyl → Event} {q : Base → Endo} {c : V3 → ℝ}

def Conditions (M : Raw) (W U : TwoForm) (ν : ℝ) : Prop :=
  ∀ s ≥ 0, ∀ x ∈ S2, let y := atH (s,x)
    (∀ b, M.g y ell b = -b.2.1 ∧ M.g y other b = -b.1) ∧ M.d y other ell ell = 0 ∧
    (∀ b ≠ 0, b ⬝ᵥ x = 0 → 0 < M.g y (horizontal b) (horizontal b)) ∧
    W.ClosedAt y ∧ U.ClosedAt y ∧
    ∃ u v, u ⬝ᵥ x = 0 ∧ v ⬝ᵥ x = 0 ∧
      let i := horizontal u
      let j := horizontal v
      M.g y i i = 1 ∧ M.g y j j = 1 ∧ M.g y i j = 0 ∧
      Components.Oriented W U (Tetrad.standard i j) y ∧
      (s = 0 → 0 ≤ M.K y i other i + M.K y j other j) ∧
      ∀ b : Event, Tan x b → 0 ≤ b.1 → 0 ≤ b.2.1 → M.g y b b ≤ 0 →
        W.stress M (Tetrad.standard i j) y ell b ≤ M.einstein ν y i j ell b

namespace Conditions
variable {M : Raw} {ν : ℝ} (h : Conditions M W U ν) (hd : ContDiff ℝ 6 M.g)

def source : Source where
  M := M
  smooth := hd
  split z hx hs := ⟨hx,fun a => ((h z.1 hs z.2 hx).1 a).1,
    fun a => ((h z.1 hs z.2 hx).1 a).2⟩
  spacelike z hx hs _ hu hn := (h z.1 hs z.2 hx).2.2.1 _ hn hu
  affine z hx hs := by rw [Raw.inaffinity,(h z.1 hs z.2 hx).2.1,zero_div]

theorem matter : Matter (h.source hd) W U ν where
  trapped x hx := by
    obtain ⟨u,v,hu,hv,huu,hvv,huv,_,hp,_⟩ := (h 0 le_rfl x hx).2.2.2.2.2
    exact ⟨horizontal u,horizontal v,standard ((h.source hd).split (0,x) hx le_rfl)
      hu hv huu hvv huv,hp rfl⟩
  faraday z hx hs := (h z.1 hs z.2 hx).2.2.2.1
  gauss z hx hs := (h z.1 hs z.2 hx).2.2.2.2.1
  dual z hx hs := by
    obtain ⟨u,v,hu,hv,huu,hvv,huv,ho,_⟩ := (h z.1 hs z.2 hx).2.2.2.2.2
    exact Components.hodge (standard ((h.source hd).split z hx hs) hu hv huu hvv huv) W U ho
  energy z hx hs := by
    obtain ⟨u,v,hu,hv,huu,hvv,huv,_,_,he⟩ := (h z.1 hs z.2 hx).2.2.2.2.2
    refine ⟨horizontal u,horizontal v,standard ((h.source hd).split z hx hs)
      hu hv huu hvv huv,fun a ha hb hc hg => ?_⟩
    rw [TwoForm.residual,Tetrad.einstein_standard,sub_nonneg]
    exact he a ha hb hc hg

end Conditions

def measuredCharge (q : Base → Endo) (W : TwoForm) :=
  Real.sqrt ((∫ w, Real.sqrt (level q w 0) * W.F (atH (0,nVec w.1 w.2)) ell other ∂skyProb)^2 +
    (∫ w : ℝ × ℝ, W.F (atH (0,nVec w.1 w.2)) (horizontal (eθ w.1 w.2))
      (horizontal (eφ w.1 w.2)) ∂skyProb)^2)

lemma measuredCharge_eq (hq : Metric S q) : measuredCharge q W = initialCharge S.M W := by
  have hc : Continuous (initialDensity S.M) := (Rest.Geometry.gramDet_cont.comp
    (continuous_id.prodMk (S.angular_C6.continuous.comp
      (continuous_const.prodMk continuous_pt)))).sqrt
  have he : Continuous (fun x => initialDensity S.M x * W.electric (0,pt x)) :=
    hc.mul (W.electric_C2.continuous.comp (continuous_const.prodMk continuous_pt))
  have hb : Continuous (fun x => W.density (0,pt x)) :=
    W.density_C2.continuous.comp (continuous_const.prodMk continuous_pt)
  have hd (w : ℝ × ℝ) : initialDensity S.M (skyPt w) = Real.sqrt (level q w 0) := by
    rw [hq.eq]
    change Real.sqrt (Rest.Geometry.gramDet (skyPt w) (S.angular (0,pt (skyPt w)))) = _
    rw [Rest.Geometry.gramDet,pt_skyPt,det_block (axes_frame w)]
    rfl
  rw [initialCharge,electricFlux,magneticFlux,integral_skyMeasure he.aestronglyMeasurable,
    integral_skyMeasure hb.aestronglyMeasurable]
  simp only [measuredCharge,hd,pt_skyPt,W.density_eq,TwoForm.electric]

def HorizontalRN (M : Raw) (ν a Q : ℝ) (c : V3 → ℝ) : Prop :=
  ∀ x ∈ S2, 0 < c x ∧
    (∀ b, b ⬝ᵥ x = 0 → M.d (atH (0,x)) other ell (horizontal b)/2 =
      fderiv ℝ c x b / c x) ∧
    ∀ s ≥ 0, let y := atH (s,x)
      ∀ u v : V3, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
        let i := horizontal u
        let j := horizontal v
        M.g y i j = (a+c x*s)^2*(u ⬝ᵥ v) ∧
        (M.g y i i = 1 → M.g y j j = 1 → M.g y i j = 0 →
          M.einstein ν y i j ell other = Q^2/(a+c x*s)^4 ∧
          (s = 0 → M.K y i other i + M.K y j other j = 0))

lemma horizontal_of_orthogonal {M : Raw} {y a : Event}
    (h : M.Split y) (hl : M.g y ell a = 0) (hn : M.g y other a = 0) :
    horizontal a.2.2 = a := by
  have h₁ := neg_eq_zero.mp ((h.hn a).symm.trans hn)
  have h₂ := neg_eq_zero.mp ((h.hl a).symm.trans hl)
  exact Prod.ext h₁.symm (Prod.ext h₂.symm rfl)

lemma horizontal_iff {ν a Q : ℝ} : RadialRN S.M ν a Q c ↔ HorizontalRN S.M ν a Q c := by
  unfold RadialRN HorizontalRN
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  refine and_congr_right' (and_congr_right' ?_)
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  have ht := S.split (s,x) hx hs
  dsimp only
  constructor
  · rintro ⟨hg,hp⟩ u v hu hv
    exact ⟨hg u v hu hv,fun huu hvv huv => hp _ _ (standard ht hu hv huu hvv huv)⟩
  · intro h
    refine ⟨fun u v hu hv => (h u v hu hv).1,fun i j hij => ?_⟩
    have hi : horizontal i.2.2 = i := horizontal_of_orthogonal ht hij.lu hij.nu
    have hj : horizontal j.2.2 = j := horizontal_of_orthogonal ht hij.lv hij.nv
    have hp := (h i.2.2 j.2.2 hij.hu hij.hv).2
    rw [hi,hj] at hp
    exact hp hij.uu hij.vv hij.uv

end BoundaryMaxwell
end GaussianEnd

end NullPenrose.Uniformization.FG
end
