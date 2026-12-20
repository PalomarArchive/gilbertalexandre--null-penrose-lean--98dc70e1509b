module

public import NullPenrose.Uniformization.FGWarpedAreal


/-!
# Local chart from the Fefferman–Graham exterior to the spherical layer

The outgoing coordinate is the difference between the graph time and
the FG time in physical units. Recovering the Gaussian affine coordinate
uses the smooth inverse of the areal map at each cut.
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
variable (P : Mass)

variable (U : Solution P.γ P.β) {z : ℝ}

structure Exterior (z : ℝ) : Prop where
  positive : 0 < z
  outside : P.a < U.radius P.L z
  lapse : 0 < U.D z
  smooth : ContDiffAt ℝ 2 (U.radius P.L) z
  time : ContDiffAt ℝ 2 U.time z
  radial : HasDerivAt (U.radius P.L) (-P.L * U.D z / z^2) z
  temporal : HasDerivAt U.time (U.D z)⁻¹ z
  potential : P.potential (U.radius P.L z) = U.D z^2/z^2
  metric : ∀ (t : ℝ) (x : V3), x ∈ S2 → ∀ (v w : Cyl), Tan x w →
    (U.data P.length).physical (z,t,x) v w =
      -(P.potential (U.radius P.L z)) * (P.L * v.2.1) * (P.L * w.2.1) +
      (deriv (U.radius P.L) z * v.1) * (deriv (U.radius P.L) z * w.1) /
        P.potential (U.radius P.L z) +
      (U.radius P.L z) ^ 2 * (v.2.2 ⬝ᵥ w.2.2)

theorem exterior_fg : ∀ᶠ z in 𝓝[>] 0, P.Exterior U z := by
  have hr := U.radius_limit P.length
  have hq : ∀ᶠ z in 𝓝[>] 0, ContDiffAt ℝ 2 U.q z :=
    ((contDiffAt_infty.mp U.smooth 2).eventually (by simp)).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ z in 𝓝[>] 0, ContDiffAt ℝ 2 U.time z :=
    ((contDiffAt_infty.mp U.regular 2).eventually (by simp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hr.eventually (eventually_gt_atTop P.a),
    U.valid.filter_mono nhdsWithin_le_nhds, hq,ht,U.radius_deriv P.L,
    U.ode.filter_mono nhdsWithin_le_nhds,U.potential_eq P.length,
    U.static_metric P.length,hr.eventually P.exterior_eq] with z hz ha hv h₁ h₂ h₃ h₄ h₅ h₆ he
  change 0 < z at hz
  refine ⟨hz,ha,hv.2.1,(contDiffAt_const.mul h₁).div contDiffAt_id hz.ne',
    h₂,h₃,h₄.2,he.trans h₅,?_⟩
  intro t x hx v w hw
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hx
  have hm := h₆ t (skyPt (θ,φ)) v w
  rw [pt_skyPt] at hm
  rw [he]
  exact hm ((dotProduct_comm _ _).trans hw)

lemma exterior_near : ∀ᶠ z in 𝓝[>] 0, ∀ᶠ y in 𝓝 z, P.Exterior U y := by
  have h := (eventually_nhdsWithin_iff.mp (P.exterior_fg U)).eventually_nhds
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with z hz he
  filter_upwards [he,isOpen_Ioi.mem_nhds hz] with y h h'
  exact h h'

def retarded (p : Pair) : Pair :=
  (U.radius P.L p.1,P.L*(U.time p.1-p.2))

lemma retarded_at : P.retarded U (z,U.time z) = (U.radius P.L z,0) := by
  simp [retarded]

lemma retarded_smooth {p : Pair} (h : P.Exterior U p.1) :
    ContDiffAt ℝ 2 (P.retarded U) p :=
  (h.smooth.comp p contDiffAt_fst).prodMk
    (contDiffAt_const.mul ((h.time.comp p contDiffAt_fst).sub contDiffAt_snd))

lemma retarded_d {p : Pair} (h : P.Exterior U p.1) (v : Pair) :
    fderiv ℝ (P.retarded U) p v =
      (-P.L * U.D p.1 / p.1^2 * v.1,P.L*((U.D p.1)⁻¹*v.1-v.2)) := by
  have hx := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hy := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hr := h.radial.comp_hasFDerivAt p hx
  have ht := ((h.temporal.comp_hasFDerivAt p hx).sub hy).const_mul P.L
  rw [show fderiv ℝ (P.retarded U) p = _ from (hr.prodMk ht).fderiv]
  simp

structure Transition (z : ℝ) where
  f : Pair → Pair
  regular : ContDiff ℝ 2 f
  center : f (z,U.time z) = (U.radius P.L z - P.a,0)
  equation : ∀ᶠ p in 𝓝 (z,U.time z), P.forward (f p) = P.retarded U p

lemma transition (hz : P.Exterior U z) : Nonempty (P.Transition U z) := by
  obtain ⟨g,hg,he,hh⟩ := P.inverse (U.radius P.L z - P.a)
  rw [add_sub_cancel] at hg he hh
  have hr := P.retarded_smooth U (p := (z,U.time z)) hz
  rw [← P.retarded_at U] at hg
  obtain ⟨f,hf,heq⟩ := extension (hg.comp _ hr)
  refine ⟨⟨f,hf,?_,?_⟩⟩
  · rw [heq.self_of_nhds,Function.comp_apply,P.retarded_at,he]
  · rw [← P.retarded_at U] at hh
    filter_upwards [heq,hr.continuousAt.eventually hh] with q hq h
    rw [hq]
    exact h

end Mass
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
