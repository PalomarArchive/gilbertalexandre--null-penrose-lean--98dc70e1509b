module

public import NullPenrose.Uniformization.FGCollarTrace

/-!
# Escape and orientation in the Gaussian end

On any bounded affine strip, the smooth angular labels give a bounded
pullback screen metric. The AdS screen has strictly positive rescaled
limit. This forces uniform escape, and Darboux's theorem and nonzero
speed fix the orientation of every generator.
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


lemma lower_comparison (A : Data) (S : Source) {F : X → V3}
    (hF : ContDiff ℝ 1 F) (R : ℝ) :
    ∀ᶠ p in collar, ∀ s ∈ Icc 0 R, ∃ v : V3, p.2 ⬝ᵥ v = 0 ∧
      let u := horizontal (fderiv ℝ F p (0,v))
      p.1^2 * S.M.g (atH (s,F p)) u u < A.L^2 * (v ⬝ᵥ A.Q p *ᵥ v) := by
  suffices he : ∀ᶠ p in collar, ∀ s ∈ Icc 0 R, ∃ w : V3,
      let v := CK.project p.2 w
      let u := horizontal (fderiv ℝ F p (0,v))
      p.1^2 * S.M.g (atH (s,F p)) u u < A.L^2 * (v ⬝ᵥ A.Q p *ᵥ v) by
    have hx : ∀ᶠ p in collar, p.2 ∈ S2 := forall_sky fun _ x => pt_dot_self x
    filter_upwards [he,hx] with p h hp
    intro s hs
    obtain ⟨w,hw⟩ := h s hs
    refine ⟨CK.project p.2 w,?_,hw⟩
    rw [CK.project_apply,dotProduct_sub,dotProduct_smul,show p.2 ⬝ᵥ p.2 = 1 from hp,
      smul_eq_mul,mul_one,sub_self]
  apply collar_of_near
  intro x
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s _
  obtain ⟨θ,φ,hx⟩ := exists_nVec_eq (pt_dot_self x)
  let V (p : X) := CK.project p.2 (eθ θ φ)
  let U (p : X) := horizontal (fderiv ℝ F p (0,V p))
  let q (p : X) := V p ⬝ᵥ A.Q p *ᵥ V p
  have hv : ContDiff ℝ ∞ V :=
    (Diffeo.smooth_project.comp contDiff_snd).clm_apply contDiff_const
  have hs : SmoothVector V := fun i => Regular.smooth ((ContinuousLinearMap.proj i : V3 →L[ℝ] ℝ).contDiff.comp hv)
  have hq : Regular q := hs.dot (A.smooth_Q.mulVec hs)
  have hu : Continuous U := continuous_const.prodMk (continuous_const.prodMk
    ((hF.continuous_fderiv one_ne_zero).clm_apply (continuous_const.prodMk hv.continuous)))
  have hg : Continuous (fun y : X × ℝ =>
      y.1.1^2 * S.M.g (atH (y.2,F y.1)) (U y.1) (U y.1)) := by
    have ha := atH_smooth (k := 1)
    exact ((continuous_fst.comp continuous_fst).pow 2).mul
      (((S.smooth.continuous.comp (ha.continuous.comp
        (continuous_snd.prodMk (hF.continuous.comp continuous_fst)))).clm_apply
          (hu.comp continuous_fst)).clm_apply (hu.comp continuous_fst))
  have hh : ContinuousAt (fun y : X × ℝ => A.L^2 * q y.1) (wall x,s) :=
    continuousAt_const.mul ((hq x).continuousAt.comp (f := Prod.fst) (x := (wall x,s)) continuousAt_fst)
  have h₀ : q (wall x) = 1 := by
    have he : V (wall x) = eθ θ φ := CK.project_eq (show pt x ⬝ᵥ eθ θ φ = 0 from hx ▸ nVec_dot_eθ θ φ)
    rw [show q (wall x) = V (wall x) ⬝ᵥ A.Q (wall x) *ᵥ V (wall x) from rfl,
      A.Q_wall,one_mulVec,he,eθ_dot_self]
  have hp := hg.continuousAt.eventually_lt hh (by
    rw [h₀,mul_one,show (wall x).1 = 0 from rfl]
    have := A.length
    simpa using sq_pos_of_pos this)
  filter_upwards [hp] with y hy
  exact ⟨eθ θ φ,hy⟩

/-- Uniform escape of the affine coordinate follows from the diverging
induced angular metric and smoothness of the finite Gaussian strips. -/
theorem escape (h : Immersion A S P) : Tendsto (fun p => (P (A.atGraph p)).1) collar atTop := by
  obtain ⟨G⟩ := Data.generatorFlow h.isNull 5
  obtain ⟨b,hb,he⟩ := h.angular_extension G
  let F := b ∘ G.toWall
  have hF : ContDiff ℝ 1 F := (hb.comp G.to_regular).of_le (by norm_num)
  rw [tendsto_atTop]
  intro R
  filter_upwards [lower_comparison A S hF R,h.transfer,h.labels_derivative hF he,
    he,A.graph.differentiable,collar_pos] with p hm hp hd hy hs hz
  by_contra! hr
  let y := P (A.atGraph p)
  obtain ⟨v,hv,hg⟩ := hm y.1 ⟨hp.positive.le,hr.le⟩
  have hn : p.2 ⬝ᵥ ((0,v):X).2 = 0 := hv
  have hy' : atH (y.1,F p) = y := Prod.ext rfl (Prod.ext hp.incidence.symm hy.symm)
  have hk := hp.screen hn hn
  rw [Data.physical,← A.liftGraph_eq_fderiv hs hn,A.angular_metric,hd _ hn] at hk
  change A.L^2/p.1^2 * _ = S.M.g y _ _ at hk
  dsimp only at hg
  rw [hy',← hk] at hg
  field_simp at hg
  exact lt_irrefl _ hg

lemma negative_derivative {a : ℝ} {r v : ℝ → ℝ}
    (hr : Tendsto r (𝓝[>] 0) atTop)
    (hv : ∀ s ∈ Ioo 0 a, HasDerivAt r (v s) s ∧ v s ≠ 0)
    {z : ℝ} (hz : z ∈ Ioo 0 a) : v z < 0 := by
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := ((hr.eventually (eventually_gt_atTop (r z))).and
    (show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 z from Ioo_mem_nhdsGT hz.1)).exists
  have hd (t : ℝ) (ht : t ∈ Icc s z) : HasDerivAt r (v t) t :=
    (hv t ⟨hs'.1.trans_le ht.1,ht.2.trans_lt hz.2⟩).1
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope r v hs'.2
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hc' : v c < 0 := he.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hs) (sub_pos.mpr hs'.2))
  obtain ⟨d,h₁,h₂⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hc.2.le
    (fun t ht => (hd t ⟨hc.1.le.trans ht.1,ht.2⟩).hasDerivWithinAt)
    hc' (lt_of_le_of_ne h (hv z hz).2.symm)
  exact (hv d ⟨hs'.1.trans (hc.1.trans h₁.1),h₁.2.trans hz.2⟩).2 h₂

/-- The sign of the affine derivative is forced by escape and the local
isometry. In particular one need not specify the outgoing generator. -/
theorem outward (h : Immersion A S P) : ∀ᶠ p in collar,
    (fderiv ℝ (P ∘ A.atGraph) p (1,A.velocity p)).1 < 0 := by
  obtain ⟨G⟩ := Data.generatorFlow h.isNull 5
  let r (x : Sph) (t : ℝ) := (P (A.atGraph (cut t (G.remap t x)))).1
  let v (x : Sph) (t : ℝ) := (fderiv ℝ (P ∘ A.atGraph) (cut t (G.remap t x))
    (1,A.velocity (cut t (G.remap t x)))).1
  have hr (x : Sph) : Tendsto (r x) (𝓝[>] 0) atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [eventually_collar.mp (tendsto_atTop.mp h.escape C)] with t ht
    exact ht (G.remap t x)
  have hv : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x : Sph,
      HasDerivAt (r x) (v x s) s ∧ v x s ≠ 0 := by
    filter_upwards [G.solve,eventually_collar.mp h.transfer,eventually_collar.mp h.speed_ne]
      with s hs hh ht
    intro x
    have hd := (hh (G.remap s x)).diff.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hs x))
    exact ⟨hd.fst,ht (G.remap s x)⟩
  obtain ⟨a,ha,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  apply eventually_collar.mpr
  filter_upwards [Ioo_mem_nhdsGT ha] with z hz
  intro x
  let y := (G.remap z).symm x
  have hq := negative_derivative (v := v y) (hr y) (fun _ ht => hb ht y) hz
  simpa only [v,y,Homeomorph.apply_symm_apply] using hq

end Immersion
end GaussianEnd

end NullPenrose.Uniformization.FG
end
