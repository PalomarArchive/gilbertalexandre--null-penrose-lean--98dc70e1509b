module

public import NullPenrose.Uniformization.FGAdSDirection

/-!
# Null incidence at the AdS end

A local isometry whose graph lands in a Gaussian null sheet has a
degenerate graph metric. Its intrinsic null line maps to the nonzero
affine direction. The angular transport law and nonvanishing radial
speed follow without prescribing a generator or its normalization.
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


/-- An isometric change of coordinates near the conformal boundary.
On the proposed graph, only incidence with the positive part of the
Gaussian sheet is required. -/
structure Immersion (A : Data) (S : Source) (P : Cyl → Event) : Prop where
  regular : ∀ᶠ p in collar, ContDiffAt ℝ 6 P (A.atGraph p)
  sheet : ∀ᶠ p in collar, 0 < (P (A.atGraph p)).1 ∧ (P (A.atGraph p)).2.1 = 0
  metric : ∀ᶠ p in collar, ∀ᶠ y in 𝓝 (A.atGraph p), y.2.2 ∈ S2 → (P y).2.2 ∈ S2 ∧
    ∀ u w : Event, Tan y.2.2 u → Tan y.2.2 w →
      A.physical y u w = S.M.g (P y) (fderiv ℝ P y u) (fderiv ℝ P y w)

namespace Immersion

variable {A : Data} {S : Source} {P : Cyl → Event}

lemma nearby {R : X → Prop} (h : ∀ᶠ p in collar, R p) :
    ∀ᶠ p in collar, ∀ᶠ q in 𝓝 p, q.2 ∈ S2 → R q := by
  obtain ⟨a,ha,hr⟩ := collar_Ioo h
  apply eventually_collar.mpr
  filter_upwards [Ioo_mem_nhdsGT ha] with z hz
  intro x
  filter_upwards [continuousAt_fst.eventually (Ioo_mem_nhds hz.1 hz.2)] with q hq
  intro hu
  exact hr q.1 hq ⟨CK.lift q.2,Data.GeneratorFlow.on_sky hu⟩

lemma path {p b : X} (hx : p.2 ∈ S2) (hb : p.2 ⬝ᵥ b.2 = 0) :
    ∃ γ : ℝ → X, γ 0 = p ∧ HasDerivAt γ b 0 ∧ ∀ᶠ t in 𝓝 0, (γ t).2 ∈ S2 := by
  obtain ⟨φ,hφ,hd,hs⟩ := sphere_deriv hx ((dotProduct_comm ..).trans hb)
  exact ⟨fun t => (p.1 + t * b.1,φ t),by simp [hφ],HasDerivAt.prodMk
    (by simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b.1).const_add p.1)) hd,hs⟩

lemma along {Y : X → Event} {p b : X} (hx : p.2 ∈ S2)
    (hd : DifferentiableAt ℝ Y p) (hs : ∀ᶠ r in 𝓝 p, r.2 ∈ S2 →
      (Y r).2.1 = 0 ∧ (Y r).2.2 ∈ S2) (hb : p.2 ⬝ᵥ b.2 = 0) :
    (fderiv ℝ Y p b).2.1 = 0 ∧ Tan (Y p).2.2 (fderiv ℝ Y p b) := by
  obtain ⟨γ,hγ,hg,hγs⟩ := path hx hb
  have hy := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg hγ.symm
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := hγ ▸ hg.continuousAt
  have hu := hγs.and (ht.eventually hs)
  have he : (fun t => (Y (γ t)).2.1) =ᶠ[𝓝 0] fun _ => (0:ℝ) :=
    hu.mono fun _ h => (h.2 h.1).1
  have hh : (fun t => (Y (γ t)).2.2 ⬝ᵥ (Y (γ t)).2.2) =ᶠ[𝓝 0] fun _ => (1:ℝ) :=
    hu.mono fun _ h => (h.2 h.1).2
  have hq' : HasDerivAt (fun t => (Y (γ t)).2.1) (fderiv ℝ Y p b).2.1 0 := hy.snd.fst
  refine ⟨hq'.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq he),?_⟩
  have hq := (hasDerivAt_dot hy.snd.snd hy.snd.snd).unique
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq hh)
  rw [Function.comp_apply,hγ,dotProduct_comm (Y p).2.2] at hq
  unfold Tan
  linarith only [hq]

/-- The intrinsic differential and pullback of the physical metric on the
graph. No assumption about the rank of this restriction enters here. -/
structure Transfer (A : Data) (S : Source) (P : Cyl → Event) (p : X) : Prop where
  input : p.2 ∈ S2
  output : (P (A.atGraph p)).2.2 ∈ S2
  positive : 0 < (P (A.atGraph p)).1
  incidence : (P (A.atGraph p)).2.1 = 0
  diff : DifferentiableAt ℝ (P ∘ A.atGraph) p
  tangent : ∀ b : X, p.2 ⬝ᵥ b.2 = 0 → (fderiv ℝ (P ∘ A.atGraph) p b).2.1 = 0 ∧
    Tan (P (A.atGraph p)).2.2 (fderiv ℝ (P ∘ A.atGraph) p b)
  pullback : ∀ u v : X, p.2 ⬝ᵥ u.2 = 0 → p.2 ⬝ᵥ v.2 = 0 →
    A.physical (A.atGraph p) (fderiv ℝ A.atGraph p u) (fderiv ℝ A.atGraph p v) =
      S.M.g (P (A.atGraph p)) (fderiv ℝ (P ∘ A.atGraph) p u) (fderiv ℝ (P ∘ A.atGraph) p v)

theorem transfer (h : Immersion A S P) : ∀ᶠ p in collar, Transfer A S P p := by
  have hx : ∀ᶠ p in collar, p.2 ∈ S2 := forall_sky fun _ x => pt_dot_self x
  have hy : ∀ᶠ p in collar, (P (A.atGraph p)).2.1 = 0 ∧ (P (A.atGraph p)).2.2 ∈ S2 := by
    filter_upwards [hx,h.sheet,h.metric] with p hp hs hm
    exact ⟨hs.2,(hm.self_of_nhds hp).1⟩
  filter_upwards [hx,h.sheet,h.metric,h.regular,nearby hy,A.graph_diff,A.graph.differentiable]
    with p hp hs hm hr ht hd hφ
  have hf := hr.differentiableAt (by norm_num)
  have hg := hf.comp p hd
  have hu := hm.self_of_nhds hp
  refine ⟨hp,hu.1,hs.1,hs.2,hg,fun b hb => along hp hg ht hb,?_⟩
  intro u v hu' hv'
  rw [fderiv_comp p hf hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  apply hu.2
  · rw [← A.liftGraph_eq_fderiv hφ hu']
    exact (dotProduct_comm ..).trans hu'
  · rw [← A.liftGraph_eq_fderiv hφ hv']
    exact (dotProduct_comm ..).trans hv'

lemma Transfer.screen {p : X} (h : Transfer A S P p)
    {u v : X} (hu : p.2 ⬝ᵥ u.2 = 0) (hv : p.2 ⬝ᵥ v.2 = 0) :
    A.physical (A.atGraph p) (fderiv ℝ A.atGraph p u) (fderiv ℝ A.atGraph p v) =
      S.M.g (P (A.atGraph p)) (horizontal (fderiv ℝ (P ∘ A.atGraph) p u).2.2)
        (horizontal (fderiv ℝ (P ∘ A.atGraph) p v).2.2) := by
  let y := P (A.atGraph p)
  have he : atH (y.1,y.2.2) = y := Prod.ext rfl (Prod.ext h.incidence.symm rfl)
  have hs := S.split (y.1,y.2.2) h.output h.positive.le
  rw [he] at hs
  rw [h.pullback u v hu hv,pair_split hs,(h.tangent u hu).1,(h.tangent v hv).1,
    mul_zero,zero_mul,zero_add,neg_zero,zero_add]
  rfl

/-- A graph of dimension three mapping into a Gaussian null sheet
necessarily has a degenerate induced metric. -/
theorem isNull (h : Immersion A S P) : A.IsNull := by
  apply A.null_iff_physical.mpr
  filter_upwards [h.transfer] with p hp
  let Y := P ∘ A.atGraph
  let D := fderiv ℝ Y p
  let L : X →ₗ[ℝ] X :=
    { toFun := fun u => (p.2 ⬝ᵥ u.2,(D u).2.2)
      map_add' := by
        intro a b
        simp only [Prod.snd_add,dotProduct_add,map_add]
        rfl
      map_smul' := by
        intro a b
        rw [map_smul]
        exact Prod.ext (dotProduct_smul a p.2 b.2) rfl }
  have hall : ¬ Function.Surjective L := by
    intro hs
    obtain ⟨v,hv⟩ := hs (0,(Y p).2.2)
    have he : p.2 ⬝ᵥ v.2 = 0 := congrArg Prod.fst hv
    have hh := congrArg Prod.snd hv
    have hf : (D v).2.2 = (Y p).2.2 := hh
    have ht : (D v).2.2 ⬝ᵥ (Y p).2.2 = 0 := (hp.tangent _ he).2
    rw [hf] at ht
    exact one_ne_zero ((show (Y p).2.2 ⬝ᵥ (Y p).2.2 = 1 from hp.output).symm.trans ht)
  rw [← LinearMap.injective_iff_surjective,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hall
  push Not at hall
  obtain ⟨u,hu,hn⟩ := hall
  have ht : p.2 ⬝ᵥ u.2 = 0 := congrArg Prod.fst hu
  have hv : (fderiv ℝ (P ∘ A.atGraph) p u).2.2 = 0 := congrArg (fun y : X => y.2) hu
  refine ⟨u,hn,ht,fun v hw => ?_⟩
  rw [hp.screen hw ht,hv,show horizontal 0 = 0 from rfl,map_zero]

theorem generator (h : Immersion A S P) : ∀ᶠ p in collar,
    p.2 ⬝ᵥ A.velocity p = 0 ∧ ∀ v : X, p.2 ⬝ᵥ v.2 = 0 →
      A.physical (A.atGraph p) (fderiv ℝ A.atGraph p v)
        (fderiv ℝ A.atGraph p (1,A.velocity p)) = 0 := by
  filter_upwards [A.generator h.isNull,A.graph.differentiable] with p hg hd
  refine ⟨hg.1,fun v hv => ?_⟩
  rw [Data.physical,← A.liftGraph_eq_fderiv hd hv,
    ← A.liftGraph_eq_fderiv hd (u := (1,A.velocity p)) hg.1,hg.2 v,mul_zero]

theorem transported (h : Immersion A S P) : ∀ᶠ p in collar,
    (fderiv ℝ (P ∘ A.atGraph) p (1,A.velocity p)).2.2 = 0 := by
  filter_upwards [h.transfer,h.generator] with p hp hg
  let u : X := (1,A.velocity p)
  have hu : p.2 ⬝ᵥ u.2 = 0 := hg.1
  have hn := hg.2 u hu
  rw [hp.screen hu hu] at hn
  let y := P (A.atGraph p)
  have he : atH (y.1,y.2.2) = y := Prod.ext rfl (Prod.ext hp.incidence.symm rfl)
  by_contra hv
  have hh := S.spacelike (y.1,y.2.2) hp.output hp.positive.le _ (hp.tangent u hu).2 hv
  rw [he] at hh
  exact hh.ne' hn

theorem speed_ne (h : Immersion A S P) : ∀ᶠ p in collar,
    (fderiv ℝ (P ∘ A.atGraph) p (1,A.velocity p)).1 ≠ 0 := by
  filter_upwards [h.transfer,h.generator,h.transported,regular_points h.isNull,h.metric,h.regular]
    with p hp hg ht hr hm hd
  have hv := (hp.tangent (1,A.velocity p) hg.1).1
  intro he
  have hq : fderiv ℝ (P ∘ A.atGraph) p (1,A.velocity p) = 0 :=
    Prod.ext he (Prod.ext hv ht)
  rw [fderiv_comp p (hd.differentiableAt (by norm_num)) hr.graph,
    ContinuousLinearMap.comp_apply] at hq
  have hk := (hm.self_of_nhds hp.input).2 _ _ hr.tan_ell hr.tan_inward
  rw [hr.normalization] at hk
  rw [hr.graph_ell,map_smul,hq,smul_zero,map_zero,zero_apply] at hk
  exact neg_ne_zero.mpr one_ne_zero hk

end Immersion
end GaussianEnd

end NullPenrose.Uniformization.FG
end
