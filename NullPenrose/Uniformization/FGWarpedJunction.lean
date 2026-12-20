module

public import NullPenrose.Uniformization.FGWarpedIsometry


/-!
# Joining the spherical layer to a genuine FG graph

The constructed changes of coordinates send the null graph to
the affine outgoing hypersurface with the prescribed orientation.
The angular labels agree exactly with the transported boundary sky.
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

namespace GaussianEnd.Warped


open Static

namespace Mass
variable {P : Mass} {U : Solution P.γ P.β} {z : ℝ}

namespace Transition

variable (T : P.Transition U z)

lemma on_sheet (h : P.Exterior U z) (x : V3) :
    ∀ᶠ p in 𝓝 (z,x), T.chart.f ((U.data P.length).atGraph p) =
      atH (U.radius P.L p.1 - P.a,p.2) := by
  have hc : ContinuousAt (fun p : Base => (p.1,U.time p.1)) (z,x) :=
    continuousAt_fst.prodMk (h.time.continuousAt.comp continuousAt_fst)
  filter_upwards [hc.eventually T.equation] with p hp
  rw [P.retarded_at] at hp
  have hu : (T.f (p.1,U.time p.1)).2 = 0 := congrArg Prod.snd hp
  have hr : P.radius (T.f (p.1,U.time p.1)) = U.radius P.L p.1 := congrArg Prod.fst hp
  rw [radius,hu,zero_mul,zero_div,sub_zero,add_comm] at hr
  exact Prod.ext (eq_sub_of_add_eq hr) (Prod.ext hu rfl)

lemma orientation (h : P.Exterior U z) (x : V3) :
    (fderiv ℝ (T.chart.f ∘ (U.data P.length).atGraph) (z,x) (1,0)).1 < 0 := by
  let f := T.chart.f ∘ (U.data P.length).atGraph
  let V := ContinuousLinearMap.fst ℝ ℝ (ℝ × V3)
  have hτ : DifferentiableAt ℝ U.time ((z,x) : Base).1 :=
    h.time.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (U.data P.length).atGraph (z,x) :=
    differentiableAt_fst.prodMk ((hτ.comp (z,x) differentiableAt_fst).prodMk differentiableAt_snd)
  have hf : DifferentiableAt ℝ f (z,x) := (T.chart.diff _).comp _ hd
  have hx := (hasDerivAt_id' z).prodMk (hasDerivAt_const z x)
  have h₁ := V.hasFDerivAt.comp_hasDerivAt z (hf.hasFDerivAt.comp_hasDerivAt z hx)
  have h₂ := h.radial.sub_const P.a
  have he := h₁.unique (h₂.congr_of_eventuallyEq (by
    filter_upwards [hx.continuousAt.eventually (T.on_sheet h x)] with s hs
    exact congrArg Prod.fst hs))
  change (fderiv ℝ f (z,x) (1,0)).1 = _ at he
  change (fderiv ℝ f (z,x) (1,0)).1 < 0
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr P.length) h.lapse)
    (sq_pos_of_pos h.positive)

end Transition

variable (P U)

lemma null_generator :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x ∈ S2, ∀ b : Base, x ⬝ᵥ b.2 = 0 →
      (U.data P.length).physical ((U.data P.length).atGraph (z,x))
        (fderiv ℝ (U.data P.length).atGraph (z,x) b)
        (fderiv ℝ (U.data P.length).atGraph (z,x) (1,0)) = 0 := by
  let A := U.data P.length
  filter_upwards [eventually_collar.mp (A.generator (U.null P.length)),
    eventually_collar.mp A.graph.differentiable] with z hg hd
  intro x hx b hb
  obtain ⟨y,rfl⟩ := SmoothSky.of_sphere hx
  change A.physical (A.atGraph (cut z y)) (fderiv ℝ A.atGraph (cut z y) b)
    (fderiv ℝ A.atGraph (cut z y) (1,0)) = 0
  have he : A.velocity (cut z y) = 0 := by rw [Data.velocity,U.shift_zero,smul_zero]
  rw [Data.physical,← A.liftGraph_eq_fderiv (hd y) (u := b) hb,
    ← A.liftGraph_eq_fderiv (hd y) (u := (1,0)) (dotProduct_zero _),
    ← he,(hg y).2,mul_zero]

def label : Base → V3 := Prod.snd
def stop (z : ℝ) (_ : V3) := U.radius P.L z - P.a

lemma label_wall {O : Observer} (h : O.t = 0) : AffineChart.AtWall O label := by
  intro x _
  simp [Boost.raw,Boost.num,h,label]

/-- Each overlap is a neighborhood in the ambient spacetime. The
transition is constant on the transverse coordinate of the null sheet. -/
theorem joined_transition :
    ∃ X : ℝ → Cyl → Event, AffineChart.Joined (U.data P.length) P.source label 0 (P.stop U) X ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ T : P.Transition U z, X z = T.chart.f := by
  classical
  let k : ℝ → Cyl → Event := fun z =>
    if h : P.Exterior U z then (P.transition U h).some.chart.f else id
  refine ⟨k,?_,P.exterior_fg U |>.mono fun _ hz =>
    ⟨(P.transition U hz).some,dite_eq_left hz⟩⟩
  filter_upwards [P.exterior_fg U,P.exterior_near U,P.null_generator U] with z hz hn hg
  let T := (P.transition U hz).some
  have hk : k z = T.chart.f := dite_eq_left hz
  rw [hk]
  refine ⟨contDiff_const,T.chart.regular,fun x hx => ?_⟩
  refine ⟨sub_pos.mpr hz.outside,dotProduct_zero _,hg x hx,?_,
    (T.on_sheet hz x).self_of_nhds,T.orientation hz x,?_,T.isometry hn x⟩
  · rw [label,fderiv_snd]
    rfl
  · filter_upwards [T.on_sheet hz x] with p he
    rw [he]
    exact fun _ => rfl

theorem joined :
    ∃ X : ℝ → Cyl → Event, AffineChart.Joined (U.data P.length) P.source label 0 (P.stop U) X := by
  obtain ⟨X,hX,_⟩ := P.joined_transition U
  exact ⟨X,hX⟩

end Mass
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
