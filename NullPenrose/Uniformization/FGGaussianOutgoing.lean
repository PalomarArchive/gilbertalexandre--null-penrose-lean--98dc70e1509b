module

public import NullPenrose.Uniformization.FGGaussianJunction

/-!
# The outgoing null direction across the two charts

Push the actual tangent to the null graph through the local isometry.
It is tangent to the Gaussian sheet, and the spacelike angular block
forces its angular component to vanish. The remaining component is a
positive differentiable scale.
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


variable {A : Data} {B : A.Atlas} {z : ℝ}

/-- Properties of the coordinates used by the gluing argument. All of
these are consequences of the null graph and FG metric expansion. -/
structure RegularPoint (A : Data) (p : X) : Prop where
  sphere : p.2 ∈ S2
  graph : DifferentiableAt ℝ A.atGraph p
  graph_velocity : ∀ v : V3, p.2 ⬝ᵥ v = 0 →
    fderiv ℝ A.atGraph p (0,v) = A.E p v
  velocity : A.velocity p ⬝ᵥ p.2 = 0
  graph_ell : A.ell p = (-(p.1 / A.L)) • fderiv ℝ A.atGraph p (1,A.velocity p)
  diff_ell : DifferentiableAt ℝ A.ell p
  diff_inward : DifferentiableAt ℝ A.inward p
  tan_ell : Tan p.2 (A.ell p)
  tan_inward : Tan p.2 (A.inward p)
  null_ell : A.physical (A.atGraph p) (A.ell p) (A.ell p) = 0
  null_inward : A.physical (A.atGraph p) (A.inward p) (A.inward p) = 0
  normalization : A.physical (A.atGraph p) (A.ell p) (A.inward p) = -1
  normal : ∀ v, A.physical (A.atGraph p) (A.E p v) (A.ell p) = 0 ∧
    A.physical (A.atGraph p) (A.E p v) (A.inward p) = 0
  evaluation : ∀ u v, DifferentiableAt ℝ A.evaluation (A.atGraph p,u,v)
  derivative : ∀ d u v a b, fderiv ℝ A.evaluation (A.atGraph p,u,v) (d,a,b) =
    A.dphysical d p u v + A.physical (A.atGraph p) u b + A.physical (A.atGraph p) a v
  symmetric : ∀ u v, A.physical (A.atGraph p) u v = A.physical (A.atGraph p) v u
  variation : ∀ W : X → Cyl, DifferentiableAt ℝ W p → ∀ i j,
    A.second W p i j = A.variation p i j (W p) (dfield W i p) (dfield W j p) / 2
  expanding : 0 < A.mean A.ell p

lemma regular_points (hn : A.IsNull) : ∀ᶠ p in collar, RegularPoint A p := by
  have hs : ∀ᶠ p in collar, p.2 ∈ S2 := forall_sky fun _ x => pt_dot_self _
  filter_upwards [hs,A.graph_diff,A.graph_velocity,A.shift_tangent,Data.null_frame hn,
    A.diff_ell,A.diff_inward,A.evaluation_diff,A.evaluation_deriv,A.physical_symmetric,
    A.second_eq,A.mean_null,Data.theta_positive hn] with p hx hg hv ht hf he hi hd hk hsym
      hsecond hm hp
  have hu : A.shift p ⬝ᵥ p.2 = 0 := (dotProduct_comm _ _).trans ht
  refine ⟨hx,hg,hv,?_,hf.1,he,hi,?_,?_,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2,
    hd,hk,hsym,hsecond,hm.1.symm ▸ hp⟩
  · rw [Data.velocity,smul_dotProduct,hu,smul_zero]
  · simp [Tan,Data.ell,Data.N,Data.U,Data.timelike,Data.frame,Data.outside,
      smul_dotProduct,hu]
  · simp [Tan,Data.inward,Data.N,Data.U,Data.timelike,Data.frame,Data.outside,
      smul_dotProduct,hu]

def Good (B : A.Atlas) (z : ℝ) := (∀ x : Sph, RegularPoint A (cut z x)) ∧
  ∀ x, 0 < B.radius z x

lemma good (hn : A.IsNull) (B : A.Atlas) : ∀ᶠ z in 𝓝[>] (0:ℝ), Good B z :=
  (eventually_collar.mp (regular_points hn)).and (LastCut.radius_pos B)

namespace Change

lemma curve {y a : Cyl} (hy : y.2.2 ∈ S2) (ha : Tan y.2.2 a) :
    ∃ γ : ℝ → Cyl, γ 0 = y ∧ HasDerivAt γ a 0 ∧ ∀ᶠ t in 𝓝 0, (γ t).2.2 ∈ S2 := by
  obtain ⟨φ,hφ,hd,hs⟩ := sphere_deriv hy ha
  refine ⟨fun t => (y.1 + t * a.1,y.2.1 + t * a.2.1,φ t),by simp [hφ],?_,hs⟩
  have h₁ (s r : ℝ) : HasDerivAt (fun t => s + t * r) r 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add s)
  exact (h₁ _ _).prodMk ((h₁ _ _).prodMk hd)

namespace Isometry

variable {P : Change} {M : Raw} {c : Cyl} (h : P.Isometry A M c) (hc : c.2.2 ∈ S2)
include h hc

lemma metric {u v : Cyl} (hu : Tan c.2.2 u) (hv : Tan c.2.2 v) :
    A.physical c u v = M.g (P.f c) (P.D c u) (P.D c v) :=
  (h.self_of_nhds hc).2 _ _ hu hv

lemma tangent {u : Cyl} (hu : Tan c.2.2 u) : Tan (P.f c).2.2 (P.D c u) := by
  obtain ⟨γ,hγ,hd,hs⟩ := curve hc hu
  have hg := (P.diff c).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hγ.symm
  have hn : (fun t => (P.f (γ t)).2.2 ⬝ᵥ (P.f (γ t)).2.2) =ᶠ[𝓝 0] fun _ => (1:ℝ) := by
    have hh : ∀ᶠ y in 𝓝 (γ 0), y.2.2 ∈ S2 → (P.f y).2.2 ∈ S2 := by
      rw [hγ]
      exact h.mono fun _ hy hx => (hy hx).1
    filter_upwards [hs,hd.continuousAt.eventually hh] with t ht hh'
    exact hh' ht
  have he := (hasDerivAt_dot hg.snd.snd hg.snd.snd).unique
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq hn)
  rw [Function.comp_apply,hγ,dotProduct_comm (P.f c).2.2] at he
  change (fderiv ℝ P.f c u).2.2 ⬝ᵥ (P.f c).2.2 = 0
  linarith only [he]

end Isometry
end Change

namespace Junction

variable {S : Source} {O : Observer} {G : A.GeneratorFlow 5} {K : Source.Cut}
  (P : Junction S O G K z)
include P

lemma push_sheet (x : Sph) (h : RegularPoint A (cut z x)) :
    (P.transition.D (A.atGraph (cut z x)) (A.ell (cut z x))).2.1 = 0 := by
  let p := cut z x
  obtain ⟨φ,hφ,hd,hs⟩ := sphere_deriv h.sphere h.velocity
  let γ := fun t : ℝ => (z+t,φ t)
  have hγ : γ 0 = p := by simp [γ,hφ,p,cut]
  have hγ' : HasDerivAt γ (1,A.velocity p) 0 := ((hasDerivAt_id' _).const_add z).prodMk hd
  have hg := ((P.transition.diff _).hasFDerivAt.comp p h.graph.hasFDerivAt).comp_hasDerivAt_of_eq
    0 hγ' hγ.symm
  have he : (fun t => (P.transition.f (A.atGraph (γ t))).2.1) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    have ht : Tendsto γ (𝓝 0) (𝓝 p) := hγ ▸ hγ'.continuousAt
    filter_upwards [hs,ht.eventually (P.on_sheet x)] with t h₁ h₂
    exact h₂ h₁
  have h₂ : HasDerivAt (fun t => (P.transition.f (A.atGraph (γ t))).2.1)
      (P.transition.D (A.atGraph p) (fderiv ℝ A.atGraph p (1,A.velocity p))).2.1 0 := hg.snd.fst
  have hv := h₂.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
  rw [h.graph_ell,map_smul,Prod.smul_snd,Prod.smul_fst]
  exact (congrArg ((-(p.1 / A.L)) • ·) hv).trans (smul_zero _)

omit P in
def amount (P : Junction S O G K z) (p : X) : ℝ := (P.transition.D (A.atGraph p) (A.ell p)).1

lemma amount_pos (x : Sph) : 0 < P.amount (cut z x) := P.outward x

lemma amount_diff (x : Sph) (h : RegularPoint A (cut z x)) :
    DifferentiableAt ℝ P.amount (cut z x) :=
  (((P.transition.D_C1.differentiable one_ne_zero _).comp _ h.graph).clm_apply h.diff_ell).fst

lemma push_ell (x : Sph) (h : RegularPoint A (cut z x)) :
    P.transition.D (A.atGraph (cut z x)) (A.ell (cut z x)) = P.amount (cut z x) • ell := by
  let p := cut z x
  let a := P.transition.D (A.atGraph p) (A.ell p)
  let y := endLabel O G z (pt x)
  have hy : y ∈ S2 := by
    have ht := ((P.local_metric x).self_of_nhds h.sphere).1
    rw [P.on_cut] at ht
    exact ht
  have h₀ := (K.positive _ hy).le
  have ht := (P.local_metric x).tangent h.sphere h.tan_ell
  have hn := ((P.local_metric x).metric h.sphere h.tan_ell h.tan_ell).symm.trans h.null_ell
  rw [P.on_cut] at ht hn
  have hd : a.2.1 = 0 := P.push_sheet x h
  have hg : S.M.g (atH (K.T y,y)) a a = 0 := hn
  rw [pair_split (S.split (K.T y,y) hy h₀),hd,mul_zero,zero_mul,zero_add,neg_zero,zero_add] at hg
  have hv : a.2.2 = 0 := by
    by_contra hx
    exact (S.spacelike (K.T y,y) hy h₀ a.2.2 ht hx).ne' hg
  change a = a.1 • ell
  exact Prod.ext (mul_one _).symm (Prod.ext (by simpa [ell] using hd) (by simpa [ell] using hv))

end Junction
end GaussianEnd

end NullPenrose.Uniformization.FG
end
