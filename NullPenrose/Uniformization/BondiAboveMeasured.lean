module

public import NullPenrose.Uniformization.BondiAboveExtension

/-!
# Physical measurement on the lower graph

A smooth representative supplies the six measured profiles on the
physical sheet. Only its angular metric is named by the metric
coefficients. No tangency or field equations for the other profiles
are required below the graph.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Sachs.Metric

open GeometricPullback

structure Measured (M : Metric) (X : Fields) (C : Cut) : Prop where
  regular : M.RegularAbove C
  metric : X.g = M.slice
  connection : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → ∀ i,
    (X.w i).atPoint r x = M.connection r x i
  pressure : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.pressure.atPoint r x = M.pressure r x
  outgoing : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → 2 * X.j.atPoint r x = M.ricciLL r x
  mixed : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → ∀ i,
    (X.J i).atPoint r x = M.ricciLA r x i
  incoming : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.e.atPoint r x = M.einsteinLN r x

variable {M N : Metric} {X Y : Fields} {C : Cut} {a r : ℝ} {x : Sph}

theorem RestrictionAbove.measured (h : M.RestrictionAbove X C a)
    (ha : ∀ x : Sph, a < C.radius (pt x)) : M.Measured X C :=
  ⟨⟨fun t y ht => h.regular.collar t ((ha y).trans_le ht) y⟩,h.metric,
    h.connection,h.pressure,h.outgoing,h.mixed,h.incoming⟩

namespace Agrees

variable (h : M.Agrees N C)
include h

lemma inner (hr : C.radius (pt x) ≤ r) (i j : Idx) :
    (M.slice i j).val =ᶠ[𝓝 (r,pt x)] (N.slice i j).val := by
  have hc : Continuous (fun z : ℝ × V3 => (z.1,(0:ℝ),z.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  filter_upwards [(hc.tendsto (r,pt x)).eventually (h r x hr)] with y hy
  exact hy.angular i j

theorem same_coefficients :
    ∀ᶠ t in atTop, ∀ x : Sph, M.Same N (point t x) := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Sph).Nonempty from ⟨north,mem_univ _⟩)
    (C.smooth.continuous.comp continuous_pt).continuousOn
  filter_upwards [eventually_ge_atTop (C.radius (pt x))] with t ht
  exact fun y => (h t y ((hx (mem_univ y)).trans ht)).atPoint

theorem mass : M.profiles.mass =ᶠ[atTop] N.profiles.mass := by
  filter_upwards [h.same_coefficients] with t ht
  funext x
  exact congrArg (fun z => (t-z)/2) (ht x).mass

theorem moments : M.profiles.moments =ᶠ[atTop] N.profiles.moments := by
  filter_upwards [h.same_coefficients] with t ht
  have he : M.profiles.V.atPoint t = N.profiles.V.atPoint t := funext fun x => (ht x).mass
  rw [Sachs.moments,Sachs.moments,he]

theorem normalized (hn : M.profiles.Normalized) : N.profiles.Normalized := by
  constructor
  · refine hn.lapse.congr' ?_
    filter_upwards [h.same_coefficients] with t ht
    have he : M.profiles.Q.atPoint t = N.profiles.Q.atPoint t := funext fun x => (ht x).lapse
    rw [he]
  refine hn.shift.congr' ?_
  filter_upwards [h.same_coefficients] with t ht
  have he : vector (M.profiles.U.atRadius t) = vector (N.profiles.U.atRadius t) := by
    funext x
    ext i
    exact (ht x).shift i
  rw [he]

end Agrees

end Luminosity.Sachs.Metric

namespace Luminosity.Fields

structure Same (X Y : Fields) (z : Base3) : Prop where
  metric : ∀ i j, (X.g i j).val z = (Y.g i j).val z
  connection : ∀ i, (X.w i).val z = (Y.w i).val z
  pressure : X.pressure.val z = Y.pressure.val z
  outgoing : X.j.val z = Y.j.val z
  incoming : X.e.val z = Y.e.val z
  mixed : ∀ i, (X.J i).val z = (Y.J i).val z

structure MatchesAbove (X Y : Fields) (C : Cut) : Prop where
  agree : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.Same Y (r,pt x)
  inner : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → ∀ i j,
    (X.g i j).val =ᶠ[𝓝 (r,pt x)] (Y.g i j).val
  far : ∃ b : ℝ, ∀ z : Base3, b ≤ z.1 → X.Same Y z

end Luminosity.Fields

end NullPenrose.Uniformization.Bondi
end
