module

public import NullPenrose.Uniformization.FGCollarIncidence

/-!
# Angular trace of a Gaussian isometry

Transport along the compactified generator flow reduces the angular
labels to their values on a single interior slice. In particular the
trace is smooth and its derivatives stay bounded even when the original
coordinate map has no extension across the boundary.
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

lemma representative {K : Set Cyl} (hK : IsCompact K)
    (hf : ∀ y ∈ K, ContDiffAt ℝ 6 P y) :
    ∃ F : Cyl → Event, ContDiff ℝ 6 F ∧ ∀ y ∈ K, F =ᶠ[𝓝 y] P := by
  let U := {p | ContDiffAt ℝ 6 P p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun p h =>
    (show ContDiffAt ℝ 6 P p from h).eventually (by norm_num)
  obtain ⟨D,hD,hJ,hU⟩ := exists_compact_between hK ho (show K ⊆ U from hf)
  obtain ⟨C,hC,hL,hC'⟩ := exists_compact_between hK isOpen_interior hJ
  obtain ⟨χ,hχ,_,he,h₁⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 6) isOpen_interior hC.isClosed hC'
  refine ⟨χ • P,?_,fun y hy => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hd : p ∈ D
    · exact (hχ.contDiffAt (x := p)).smul (hU hd)
    · refine (contDiffAt_const (c := (0:Event))).congr_of_eventuallyEq ?_
      filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hd] with q hq
      have hz : χ q = 0 := by
        apply Function.notMem_support.mp
        rw [he]
        exact fun h => hq (interior_subset h)
      change χ q • P q = 0
      rw [hz,zero_smul]
  · filter_upwards [isOpen_interior.mem_nhds (hL hy)] with q hq
    change χ q • P q = _
    rw [(h₁ q).mp (interior_subset hq),one_smul]

theorem regularize (h : Immersion A S P) : ∃ D : X → Cyl, ∃ R : ℝ → Cyl → Event,
    ContDiff ℝ 6 D ∧ ∀ᶠ z in 𝓝[>] (0:ℝ), ContDiff ℝ 6 (R z) ∧ ∀ x : Sph,
      D =ᶠ[𝓝 (cut z x)] A.atGraph ∧ R z =ᶠ[𝓝 (A.atGraph (cut z x))] P := by
  obtain ⟨χ,hχ,_,he⟩ := wall_cutoff 6 A.atGraph_smooth
  let D := χ • A.atGraph
  have hd : ∀ᶠ p in collar, D =ᶠ[𝓝 p] A.atGraph := by
    apply collar_of_near
    intro x
    filter_upwards [(he x).eventually_nhds] with p hp
    filter_upwards [hp] with q hq
    change χ q • A.atGraph q = _
    rw [hq,one_smul]
  have hr : ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ F : Cyl → Event,
      ContDiff ℝ 6 F ∧ ∀ x : Sph, F =ᶠ[𝓝 (A.atGraph (cut z x))] P := by
    filter_upwards [eventually_collar.mp hd,eventually_collar.mp h.regular] with z h₁ h₂
    have hc : Continuous (fun x : Sph => A.atGraph (cut z x)) := by
      have hq : (fun x : Sph => A.atGraph (cut z x)) = fun x => D (cut z x) :=
        funext fun x => (h₁ x).self_of_nhds.symm
      rw [hq]
      exact hχ.continuous.comp (continuous_const.prodMk continuous_pt)
    obtain ⟨F,hF,hg⟩ := representative (isCompact_range hc) (P := P) (by
      rintro y ⟨x,rfl⟩
      exact h₂ x)
    exact ⟨F,hF,fun x => hg _ (mem_range_self x)⟩
  obtain ⟨a,ha,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  choose! R hR hR' using (fun z (hz : z ∈ Ioo 0 a) => hb hz)
  refine ⟨D,R,hχ,?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha,eventually_collar.mp hd] with z hF hz
  exact ⟨hR z hF,fun x => ⟨hz x,hR' z hF x⟩⟩

theorem angular_extension (h : Immersion A S P) (G : A.GeneratorFlow 5) :
    ∃ b : V3 → V3, ContDiff ℝ 6 b ∧ ∀ᶠ p in collar, (P (A.atGraph p)).2.2 = b (G.toWall p) := by
  obtain ⟨D,R,hD,hR⟩ := h.regularize
  let f (x : Sph) (t : ℝ) := (P (A.atGraph (cut t (G.remap t x)))).2.2
  have hf : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Sph, HasDerivAt (f x) 0 s := by
    filter_upwards [G.solve,eventually_collar.mp h.transfer,eventually_collar.mp h.transported]
      with s hs hh ht
    intro x
    let y := G.remap s x
    have hd := (hh y).diff.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hs x))
    have ha : HasDerivAt (f x)
        (fderiv ℝ (P ∘ A.atGraph) (cut s y) (1,A.velocity (cut s y))).2.2 s := hd.snd.snd
    exact ha.congr_deriv (ht y)
  obtain ⟨a,ha,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf
  obtain ⟨r,⟨hc,hk⟩,hr⟩ := (hR.and (show ∀ᶠ z in 𝓝[>] (0:ℝ), z ∈ Ioo 0 a from Ioo_mem_nhdsGT ha)).exists
  let b (u : V3) := (R r (D (r,G.fromWall (r,u)))).2.2
  have he (x : Sph) : b (pt x) = f x r := by
    have hd := (hk (G.remap r x)).1.self_of_nhds
    have hr' := (hk (G.remap r x)).2.self_of_nhds
    change (R r (D (cut r (G.remap r x)))).2.2 = _
    rw [hd,hr']
  refine ⟨b,(hc.comp (hD.comp (contDiff_const.prodMk
    (G.from_regular.comp (contDiff_const.prodMk contDiff_id))))).snd.snd,eventually_collar.mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ha] with z hz
  intro x
  let y := (G.remap z).symm x
  have hq : f y z = f y r :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hb hs y).differentiableAt.differentiableWithinAt)
      (fun s hs => (hb hs y).deriv) hz hr
  rw [← he] at hq
  simpa only [f,y,Homeomorph.apply_symm_apply,G.remap_inv_pt] using hq

lemma labels_derivative (h : Immersion A S P) {F : X → V3}
    (hF : ContDiff ℝ 1 F) (he : ∀ᶠ p in collar, (P (A.atGraph p)).2.2 = F p) :
    ∀ᶠ p in collar, ∀ u : X, p.2 ⬝ᵥ u.2 = 0 →
      (fderiv ℝ (P ∘ A.atGraph) p u).2.2 = fderiv ℝ F p u := by
  filter_upwards [h.transfer,nearby he] with p hp hg
  intro u hu
  obtain ⟨γ,hγ,hg',hs⟩ := path hp.input hu
  have hd := hp.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg' hγ.symm
  have hf := (hF.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg' hγ.symm
  have hc : Tendsto γ (𝓝 0) (𝓝 p) := hγ ▸ hg'.continuousAt
  have he' : (fun t => (P (A.atGraph (γ t))).2.2) =ᶠ[𝓝 0] F ∘ γ :=
    (hs.and (hc.eventually hg)).mono fun _ hb => hb.2 hb.1
  have ha : HasDerivAt (fun t => (P (A.atGraph (γ t))).2.2)
      (fderiv ℝ (P ∘ A.atGraph) p u).2.2 0 := hd.snd.snd
  exact ha.unique (hf.congr_of_eventuallyEq he')

theorem trace (h : Immersion A S P) (G : A.GeneratorFlow 5) :
    ∃ b : V3 → V3, ContDiff ℝ 6 b ∧ (∀ x : Sph,
      Tendsto (fun z => (P (A.atGraph (cut z x))).2.2) (𝓝[>] 0) (𝓝 (b (pt x)))) ∧
      ∀ᶠ p in collar, (P (A.atGraph p)).2.2 = b (G.toWall p) := by
  obtain ⟨b,hb,he⟩ := h.angular_extension G
  refine ⟨b,hb,fun x => ?_,he⟩
  have hc : Continuous (fun z => b (G.toWall (cut z x))) :=
    hb.continuous.comp (G.to_regular.continuous.comp (continuous_id.prodMk continuous_const))
  have he' := ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    ((eventually_collar.mp he).mono fun z hz => (hz x).symm)
  simpa only [cut,G.to_zero] using he'

end Immersion
end GaussianEnd

end NullPenrose.Uniformization.FG
end
