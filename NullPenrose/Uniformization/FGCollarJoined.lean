module

public import NullPenrose.Uniformization.FGCollarEscape

/-!
# Affine cuts obtained from the local coordinate map

The angular trace fixes a choice of limiting observer. Smooth interior
charts and the affine depths of constant-radius cuts are then recovered
by restricting the map and inverting the angular flow.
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


namespace Immersion

variable {A : Data} {S : Source} {P : Cyl → Event}

open SmoothSky AffineChart

def Wall (A : Data) (P : Cyl → Event) (O : Observer) : Prop :=
  ∀ x : Sph, Tendsto (fun z => (P (A.atGraph (cut z x))).2.2)
    (𝓝[>] 0) (𝓝 (O.y (pt x)))

variable {O : Observer}

lemma labels (h : Immersion A S P) (hw : Wall A P O) (G : A.GeneratorFlow 5) :
    ∀ᶠ p in collar, (P (A.atGraph p)).2.2 = boost O (G.toWall p) := by
  obtain ⟨b,_,ht,he⟩ := h.trace G
  apply eventually_collar.mpr
  filter_upwards [eventually_collar.mp he] with z hz
  intro x
  let y := (G.remap z).symm x
  have hh := tendsto_nhds_unique (ht y) (hw y)
  exact (hz x).trans (hh.trans (boost_eq O y).symm)

def reverseBoost (O : Observer) := boost ⟨O.v,-O.t,O.unit⟩

lemma reverse_eq {u : V3} (hu : u ∈ S2) : reverseBoost O u = O.x u := by
  obtain ⟨x,rfl⟩ := of_sphere hu
  exact boost_eq ⟨O.v,-O.t,O.unit⟩ x

lemma boost_inverse {u : V3} (hu : u ∈ S2) : reverseBoost O (boost O u) = u := by
  obtain ⟨x,rfl⟩ := of_sphere hu
  rw [boost_eq,reverse_eq (O.yp (pt_dot_self _)),O.xy (pt_dot_self _)]

def depth (G : A.GeneratorFlow 5) (O : Observer) (D : X → Cyl)
    (R : ℝ → Cyl → Event) (z : ℝ) (u : V3) :=
  (R z (D (z,G.fromWall (z,reverseBoost O u)))).1

lemma depth_regular (G : A.GeneratorFlow 5) (O : Observer) {D : X → Cyl} {R : ℝ → Cyl → Event}
    {z : ℝ} (hD : ContDiff ℝ 6 D) (hR : ContDiff ℝ 6 (R z)) :
    ContDiff ℝ 6 (depth G O D R z) :=
  (hR.comp (hD.comp (contDiff_const.prodMk
    (G.from_regular.comp (contDiff_const.prodMk (boost_smooth ⟨O.v,-O.t,O.unit⟩)))))).fst

lemma depth_positive (G : A.GeneratorFlow 5) (O : Observer) {D : X → Cyl}
    {R : ℝ → Cyl → Event} {z : ℝ} (h : ∀ x : Sph, 0 < (R z (D (cut z x))).1) :
    ∀ u ∈ S2, 0 < depth G O D R z u := by
  intro u hu
  unfold depth
  rw [reverse_eq hu]
  obtain ⟨x,hx⟩ := of_sphere (O.xp hu)
  rw [← hx]
  exact h (G.remap z x)

/-- Recover the smooth affine-cut presentations and all their equations
from a single coordinate map. The only observational input is the
pointwise limit of its angular coordinate on radial lines. -/
theorem joined (h : Immersion A S P) (hw : Wall A P O) :
    ∃ (F : Base → V3) (T : ℝ → V3 → ℝ) (R : ℝ → Cyl → Event),
      ContDiff ℝ 1 F ∧ AtWall O F ∧ Joined A S F A.velocity T R ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph, R z =ᶠ[𝓝 (A.atGraph (cut z x))] P := by
  obtain ⟨G⟩ := Data.generatorFlow h.isNull 5
  obtain ⟨D,R,hD,hR⟩ := h.regularize
  let F := boost O ∘ G.toWall
  have hF : ContDiff ℝ 1 F := ((boost_smooth O).comp G.to_regular).of_le (by norm_num)
  have he : ∀ᶠ p in collar, (P (A.atGraph p)).2.2 = F p := h.labels hw G
  refine ⟨F,depth G O D R,R,hF,?_,?_,hR.mono fun _ hz x => (hz.2 x).2⟩
  · intro u hu
    obtain ⟨x,rfl⟩ := of_sphere hu
    change boost O (G.toWall (0,pt x)) = _
    rw [G.to_zero,boost_eq,Observer.y,Boost.act,Boost.fac_eq O.unit O.t (pt_dot_self _)]
  filter_upwards [hR,eventually_collar.mp h.transfer,eventually_collar.mp he,
    eventually_collar.mp h.generator,eventually_collar.mp (h.labels_derivative hF he),
    eventually_collar.mp h.transported,eventually_collar.mp h.outward,
    eventually_collar.mp (nearby h.sheet),eventually_collar.mp h.metric,
    eventually_collar.mp A.graph_diff] with z hr ht hx hg hL hv ho hs hm hd
  refine ⟨depth_regular G O hD hr.1,hr.1.of_le (by norm_num),fun u hu => ?_⟩
  obtain ⟨x,rfl⟩ := of_sphere hu
  have hp (y : Sph) : 0 < (R z (D (cut z y))).1 := by
    rw [(hr.2 y).1.self_of_nhds,(hr.2 y).2.self_of_nhds]
    exact (ht y).positive
  let p := cut z x
  have hh : R z =ᶠ[𝓝 (A.atGraph p)] P := (hr.2 x).2
  have hc : R z ∘ A.atGraph =ᶠ[𝓝 p] P ∘ A.atGraph :=
    hh.comp_tendsto (hd x).continuousAt
  refine ⟨depth_positive G O hp _ hu,(hg x).1,(hg x).2,?_,?_,?_,?_,?_⟩
  · exact (hL x _ (hg x).1).symm.trans (hv x)
  · have hf : depth G O D R z (F p) = (R z (A.atGraph p)).1 := by
      change (R z (D (z,G.fromWall (z,reverseBoost O (boost O (G.toWall (z,pt x))))))).1 = _
      rw [boost_inverse (show G.toWall (z,pt x) ∈ S2 from G.to_unit z x),G.from_to]
      exact congrArg (fun y => (R z y).1) (hr.2 x).1.self_of_nhds
    change R z (A.atGraph p) = atH (depth G O D R z (F p),F p)
    rw [hf,hh.self_of_nhds]
    exact Prod.ext rfl (Prod.ext (ht x).incidence (hx x))
  · exact (hc.fderiv_eq (𝕜 := ℝ)).symm ▸ ho x
  · filter_upwards [hs x,hc] with q hq hy
    intro hn
    change R z (A.atGraph q) = P (A.atGraph q) at hy
    rw [hy]
    exact (hq hn).2
  · filter_upwards [hm x,hh.eventuallyEq_nhds] with y hy hq
    intro hn
    rw [hq.self_of_nhds,hq.fderiv_eq]
    exact hy hn

end Immersion
end GaussianEnd

end NullPenrose.Uniformization.FG
end
