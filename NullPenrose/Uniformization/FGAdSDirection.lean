module

public import NullPenrose.Uniformization.FGAdSRigidity


/-!
# From common generator labels to the attached Gaussian chart

The given tangent null vector is forced by positivity of the angular
metric. The label equation and its value on the wall then determine the
generator labels uniquely. Each given ambient isometry can therefore be
used directly in the geometric last-cut theorem.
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


namespace AffineChart


/-- A local isometry for each cut, with its restriction to the null
graph. The transport equation is imposed on the given common angular
labels and the null direction is specified through metric degeneracy. -/
def Joined (A : Data) (S : Source) (F k : Base → V3) (T : ℝ → V3 → ℝ)
    (P : ℝ → Cyl → Event) : Prop :=
  ∀ᶠ z in 𝓝[>] (0:ℝ), ContDiff ℝ 6 (T z) ∧ ContDiff ℝ 2 (P z) ∧ ∀ x ∈ S2,
    let p := (z,x)
    let V := (1,k p)
    0 < T z x ∧ x ⬝ᵥ k p = 0 ∧
    (∀ b : Base, x ⬝ᵥ b.2 = 0 →
      A.physical (A.atGraph p) (fderiv ℝ A.atGraph p b) (fderiv ℝ A.atGraph p V) = 0) ∧
    fderiv ℝ F p V = 0 ∧ P z (A.atGraph p) = atH (T z (F p), F p) ∧
    (fderiv ℝ (P z ∘ A.atGraph) p V).1 < 0 ∧
    (∀ᶠ r in 𝓝 p, r.2 ∈ S2 → (P z (A.atGraph r)).2.1 = 0) ∧
    ∀ᶠ y in 𝓝 (A.atGraph p), y.2.2 ∈ S2 → (P z y).2.2 ∈ S2 ∧
      ∀ u w : Event, Tan y.2.2 u → Tan y.2.2 w →
        A.physical y u w = S.M.g (P z y) (fderiv ℝ (P z) y u) (fderiv ℝ (P z) y w)

namespace Joined

variable {A : Data} {S : Source} {F k : Base → V3} {T : ℝ → V3 → ℝ}
    {P : ℝ → Cyl → Event} (h : Joined A S F k T P)

include h

theorem isNull : A.IsNull := by
  apply A.null_iff_physical.mpr
  apply eventually_collar.mpr
  filter_upwards [h] with z hz
  intro x
  obtain ⟨_,ht,hg,_⟩ := hz.2.2 (pt x) (pt_dot_self x)
  exact ⟨(1,k (cut z x)),fun he => one_ne_zero (congrArg Prod.fst he),ht,hg⟩

theorem velocity : ∀ᶠ p in collar, k p = A.velocity p := by
  apply eventually_collar.mpr
  filter_upwards [h,eventually_collar.mp (A.generator h.isNull),eventually_collar.mp A.Q_positive,
    eventually_collar.mp A.graph.differentiable,self_mem_nhdsWithin] with z hz hg hq hd h₀
  intro x
  obtain ⟨_,ht,hf,_⟩ := hz.2.2 (pt x) (pt_dot_self x)
  let p := cut z x
  let u := k p - A.velocity p
  have hu : p.2 ⬝ᵥ u = 0 := by
    exact (dotProduct_sub ..).trans (sub_eq_zero.mpr (ht.trans (hg x).1.symm))
  have hdx : DifferentiableAt ℝ A.φ p := hd x
  have hl := A.length
  have hn : A.L^2/(A.atGraph p).1^2 ≠ 0 := by
    change 0 < z at h₀
    exact ne_of_gt (show 0 < A.L^2/z^2 by positivity)
  have h₁ := hf (0,u) hu
  have h₂ := (hg x).2 (0,u)
  change A.physical (A.atGraph p) (fderiv ℝ A.atGraph p (0,u))
    (fderiv ℝ A.atGraph p (1,k p)) = 0 at h₁
  rw [Data.physical,← A.liftGraph_eq_fderiv hdx (u := (1,k p)) ht,
    ← A.liftGraph_eq_fderiv hdx (u := (0,u)) hu,mul_eq_zero,or_iff_right hn] at h₁
  simp only [Data.metric_graph,zero_mul,zero_add,dotProduct_add] at h₁ h₂
  by_contra he
  have hu' := hq x u (sub_ne_zero.mpr he)
  have heq : u ⬝ᵥ A.Q p *ᵥ u = 0 := by
    rw [show A.Q p *ᵥ u = A.Q p *ᵥ k p - A.Q p *ᵥ A.velocity p from Matrix.mulVec_sub ..,
      dotProduct_sub]
    exact sub_eq_zero.mpr (add_left_cancel (h₁.trans h₂.symm))
  exact hu'.ne' heq

end Joined

def AtWall (O : Observer) (F : Base → V3) : Prop :=
  ∀ x ∈ S2, F (0,x) = (Boost.raw O.v O.t x)⁻¹ • Boost.num O.v O.t x

namespace Joined

variable {A : Data} {S : Source} {F k : Base → V3} {T : ℝ → V3 → ℝ}
    {P : ℝ → Cyl → Event} (h : Joined A S F k T P) {O : Observer}
    (hF : ContDiff ℝ 1 F) (hw : AtWall O F) (G : A.GeneratorFlow 5)

include h hF hw

lemma fromWall :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph, F (cut z (G.remap z x)) = SmoothSky.boost O (pt x) := by
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Sph,
      HasDerivAt (fun t => F (cut t (G.remap t x))) 0 s := by
    filter_upwards [G.solve,h,eventually_collar.mp h.velocity] with s hs he hv
    intro x
    let p := cut s (G.remap s x)
    have hd := ((hF.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hs x)))
    exact hd.congr_deriv (by
      rw [← hv]
      exact (he.2.2 (pt (G.remap s x)) (pt_dot_self _)).2.2.2.1)
  obtain ⟨r,hr,ht'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  filter_upwards [Ioo_mem_nhdsGT hr] with z hz
  intro x
  let f := fun t => F (cut t (G.remap t x))
  have hc : Continuous f := hF.continuous.comp
    (continuous_id.prodMk (G.from_regular.continuous.comp (continuous_id.prodMk continuous_const)))
  have he : f z = f 0 := by
    funext i
    let g : ℝ → ℝ := fun t => f t i
    have hc' : Continuous g := (continuous_apply i).comp hc
    have hd (s) (hs : s ∈ Ioo 0 z) : HasDerivAt g 0 s := by
      have ha := ht' (show s ∈ Ioo 0 r from ⟨hs.1,hs.2.trans hz.2⟩) x
      exact ((ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
        ha).congr_deriv (map_zero _)
    obtain ⟨_,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hz.1 hc'.continuousOn hd
    rw [sub_zero,eq_div_iff hz.1.ne',zero_mul] at he
    exact sub_eq_zero.mp he.symm
  have h₀ : f 0 = F (0,pt x) := by
    change F (0,G.fromWall (cut 0 x)) = _
    rw [show G.fromWall (cut 0 x) = pt x from G.from_zero _]
  exact he.trans (h₀.trans (by
    rw [hw _ (pt_dot_self x),SmoothSky.boost_eq,Observer.y,Boost.act,
      Boost.fac_eq O.unit O.t (pt_dot_self x)]))

theorem labels :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ x : Sph, F (cut z x) = endLabel O G z (pt x) := by
  filter_upwards [h.fromWall hF hw G] with z hz
  intro x
  have he := hz ((G.remap z).symm x)
  rw [Homeomorph.apply_symm_apply] at he
  exact he

theorem samples {B : A.Atlas}
    (hc : ∀ᶠ z in 𝓝[>] (0:ℝ), Nonempty (SmoothSky.Coordinates B z)) :
    ∃ f : ℝ → Sample B S O G, Exhausts f ∧
      ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).match_chart.transition.f = P z := by
  classical
  have hr : ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ s : Sample B S O G, s.atZ = z ∧
      s.match_chart.transition.f = P z := by
    filter_upwards [h,h.labels hF hw G,eventually_collar.mp h.velocity,good h.isNull B,hc,
      eventually_collar.mp (regular_points h.isNull),self_mem_nhdsWithin]
      with z hj hl hv hg hc hp hz
    let K : Source.Cut := ⟨T z,hj.1,fun _ hx => (hj.2.2 _ hx).1⟩
    let Y : Change := ⟨P z,hj.2.1⟩
    have hy : ∀ x : Sph, Y.f (A.atGraph (cut z x)) = K.event (endLabel O G z (pt x)) := by
      intro x
      rw [← hl]
      exact (hj.2.2 (pt x) (pt_dot_self x)).2.2.2.2.1
    have ho : ∀ x : Sph, 0 < (Y.D (A.atGraph (cut z x)) (A.ell (cut z x))).1 := by
      intro x
      have hu : (fderiv ℝ (Y.f ∘ A.atGraph) (cut z x) (1,k (cut z x))).1 < 0 :=
        (hj.2.2 (pt x) (pt_dot_self x)).2.2.2.2.2.1
      rw [hv,fderiv_comp _ (Y.diff _) (hp x).graph,ContinuousLinearMap.comp_apply] at hu
      rw [(hp x).graph_ell,map_smul,Prod.smul_fst,smul_eq_mul]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos hz A.length)) hu
    let Jn : Junction S O G K z :=
      ⟨Y,fun x => (hj.2.2 (pt x) (pt_dot_self x)).2.2.2.2.2.2.2,hy,
        fun x => (hj.2.2 (pt x) (pt_dot_self x)).2.2.2.2.2.2.1,ho⟩
    exact ⟨⟨z,hg,hc.some,K,Jn⟩,rfl,rfl⟩
  obtain ⟨_,s₀,_⟩ := hr.exists
  let f : ℝ → Sample B S O G := fun z =>
    if h : ∃ s : Sample B S O G, s.atZ = z ∧ s.match_chart.transition.f = P z
    then h.choose else s₀
  have hf : ∀ᶠ z in 𝓝[>] (0:ℝ), (f z).atZ = z ∧ (f z).match_chart.transition.f = P z :=
    hr.mono fun z hz => by
      rw [show f z = hz.choose from dite_eq_left hz]
      exact hz.choose_spec
  exact ⟨f,hf.mono (fun _ h => h.1),hf.mono (fun _ h => h.2)⟩

end Joined
end AffineChart
end GaussianEnd

end NullPenrose.Uniformization.FG
end
