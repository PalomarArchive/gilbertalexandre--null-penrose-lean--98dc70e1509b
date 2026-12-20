module

public import NullPenrose.ShearedComplete.D3Layers

/-!
# Uniform angular derivative bounds from smooth compositions
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


section Control

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A uniform bound for the value and two derivatives at a point. -/
structure JetBound (f : E → F) (x : E) (a : ℝ) : Prop where
  val : ‖f x‖ ≤ a
  fst : ‖fderiv ℝ f x‖ ≤ a
  snd : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ a

namespace JetBound

variable {f : E → F} {g : F → G} {x : E} {a b : ℝ}

lemma mono (h : JetBound f x a) (hab : a ≤ b) : JetBound f x b :=
  ⟨h.val.trans hab,h.fst.trans hab,h.snd.trans hab⟩

lemma of_apply (ha : 0 ≤ a) (hf : ‖f x‖ ≤ a) (hd : ‖fderiv ℝ f x‖ ≤ a)
    (h₂ : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖fderiv ℝ (fderiv ℝ f) x u v‖ ≤ a) :
    JetBound f x a :=
  ⟨hf,hd,ContinuousLinearMap.opNorm_le_of_unit_norm ha fun u hu =>
    ContinuousLinearMap.opNorm_le_of_unit_norm ha fun v hv => h₂ u v hu.le hv.le⟩

lemma on_compactAt {K : Set E} (hk : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ C, 1 ≤ C ∧ ∀ x ∈ K, JetBound f x C := by
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn (f := f)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ f)
    (fun x hx => ((hf x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f))
    (fun x hx => (((hf x hx).fderiv_right (m := 1) le_rfl).continuousAt_fderiv
      one_ne_zero).continuousWithinAt)
  exact ⟨max 1 (max a (max b c)),le_max_left _ _,fun x hx => ⟨(ha x hx).trans (by simp),
    (hb x hx).trans (by simp),(hc x hx).trans (by simp)⟩⟩

lemma on_compact {K : Set E} (hk : IsCompact K) (hf : ContDiff ℝ 2 f) :
    ∃ C, 1 ≤ C ∧ ∀ x ∈ K, JetBound f x C :=
  on_compactAt hk fun _ _ => hf.contDiffAt

lemma apply (h : JetBound f x a) {u : E} (hu : ‖u‖ ≤ 1) :
    ‖fderiv ℝ f x u‖ ≤ a :=
  ((fderiv ℝ f x).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hu).trans h.fst)

lemma apply₂ (h : JetBound f x a) {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖fderiv ℝ (fderiv ℝ f) x u v‖ ≤ a :=
  ((fderiv ℝ (fderiv ℝ f) x u).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
      (((fderiv ℝ (fderiv ℝ f) x).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hu).trans h.snd)))

lemma chain (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (u v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ f)) x u v =
      fderiv ℝ g (f x) (fderiv ℝ (fderiv ℝ f) x u v) +
        fderiv ℝ (fderiv ℝ g) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x]
      fun t => (fderiv ℝ g (f t)).comp (fderiv ℝ f t) := by
    filter_upwards [hf.eventually (by norm_num),
      hf.continuousAt.eventually (hg.eventually (by norm_num))] with t ht ht'
    exact fderiv_comp _ (ht'.differentiableAt (by norm_num)) (ht.differentiableAt (by norm_num))
  rw [he.fderiv_eq]
  have h₃ := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h₄ := (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h₅ := (h₄.hasFDerivAt.comp x (hf.differentiableAt (by norm_num)).hasFDerivAt).clm_comp h₃.hasFDerivAt
  exact congrArg (fun D : E →L[ℝ] E →L[ℝ] G => D u v) h₅.fderiv


lemma comp (hg : JetBound g (f x) b) (hf : JetBound f x a) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (sf : ContDiffAt ℝ 2 f x) (sg : ContDiffAt ℝ 2 g (f x)) :
    JetBound (g ∘ f) x (b*a+b*a*a) := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hb' : 0 ≤ b := zero_le_one.trans hb
  have hba : b ≤ b*a := le_mul_of_one_le_right hb' ha
  have hp : 0 ≤ b*a*a := by positivity
  apply of_apply (by positivity)
  · exact hg.val.trans (by linarith)
  · rw [fderiv_comp _ (sg.differentiableAt (by norm_num)) (sf.differentiableAt (by norm_num))]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hg.fst hf.fst (norm_nonneg _) hb').trans (le_add_of_nonneg_right hp))
  intro u v hu hv
  rw [chain sf sg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((fderiv ℝ g (f x)).le_opNorm _).trans
      (mul_le_mul hg.fst (hf.apply₂ hu hv) (norm_nonneg _) hb')
  · refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ?_ (hf.apply hv) (norm_nonneg _) (mul_nonneg hb' ha'))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hg.snd (hf.apply hu) (norm_nonneg _) hb')


lemma prod {k : E → G} (hf : JetBound f x a) (hk : JetBound k x a)
    (sf : ContDiffAt ℝ 2 f x) (sk : ContDiffAt ℝ 2 k x) :
    JetBound (fun t => (f t,k t)) x a := by
  have ha := (norm_nonneg _).trans hf.val
  have h₁ : fderiv ℝ (fun t => (f t,k t)) =ᶠ[𝓝 x]
      fun t => (fderiv ℝ f t).prod (fderiv ℝ k t) := by
    filter_upwards [sf.eventually (by norm_num),sk.eventually (by norm_num)] with t hf hk
    exact ((hf.differentiableAt (by norm_num)).hasFDerivAt.prodMk
      (hk.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  apply of_apply ha
  · exact max_le hf.val hk.val
  · rw [h₁.eq_of_nhds]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm ha
    exact fun _ hv => max_le (hf.apply hv.le) (hk.apply hv.le)
  intro u v hu hv
  let L : ((E →L[ℝ] F) × (E →L[ℝ] G)) ≃L[ℝ] (E →L[ℝ] F × G) :=
    ContinuousLinearMap.prodL ℝ
  have hd := ((sf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.prodMk
    ((sk.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have H := L.toContinuousLinearMap.hasFDerivAt.comp x hd
  rw [h₁.fderiv_eq]
  change ‖fderiv ℝ (L.toContinuousLinearMap ∘ fun y => (fderiv ℝ f y,fderiv ℝ k y)) x u v‖ ≤ a
  rw [H.fderiv]
  exact max_le (hf.apply₂ hu hv) (hk.apply₂ hu hv)

end JetBound


/-- Joint regularity in the affine and ambient variables, with only the
ambient derivatives bounded uniformly on the complete positive ray. -/
structure Controlled (f : ℝ → E → F) : Prop where
  smooth : ContDiff ℝ 2 f.uncurry
  bound : ∀ K : Set E, IsCompact K → ∃ C, 1 ≤ C ∧
    ∀ s, 0 ≤ s → ∀ x ∈ K, JetBound (f s) x C

namespace Controlled

variable {f : ℝ → E → F} {g : ℝ → F → G}

lemma fixed (h : Controlled f) (s : ℝ) : ContDiff ℝ 2 (f s) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma static {k : E → F} (h : ContDiff ℝ 2 k) : Controlled (fun _ => k) where
  smooth := h.comp contDiff_snd
  bound _ hk := by
    obtain ⟨C,hp,hC⟩ := JetBound.on_compact hk h
    exact ⟨C,hp,fun _ _ => hC⟩

lemma prod {k : ℝ → E → G} (hf : Controlled f) (hk : Controlled k) :
    Controlled (fun s x => (f s x,k s x)) where
  smooth := hf.smooth.prodMk hk.smooth
  bound K hc := by
    obtain ⟨A,ha,hA⟩ := hf.bound K hc
    obtain ⟨B,_,hB⟩ := hk.bound K hc
    exact ⟨max A B,ha.trans (le_max_left _ _),fun s hs x hx =>
      ((hA s hs x hx).mono (le_max_left _ _)).prod
        ((hB s hs x hx).mono (le_max_right _ _)) (hf.fixed s).contDiffAt (hk.fixed s).contDiffAt⟩

lemma comp [FiniteDimensional ℝ F] (hg : Controlled g) (hf : Controlled f) :
    Controlled (fun s x => g s (f s x)) where
  smooth := hg.smooth.comp (contDiff_fst.prodMk hf.smooth)
  bound K hc := by
    obtain ⟨A,ha,hA⟩ := hf.bound K hc
    obtain ⟨B,hb,hB⟩ := hg.bound _ (isCompact_closedBall (0:F) A)
    have ha' := zero_le_one.trans ha
    have hb' := zero_le_one.trans hb
    refine ⟨B*A+B*A*A,hb.trans ((le_mul_of_one_le_right hb' ha).trans
      (le_add_of_nonneg_right (by positivity))),fun s hs x hx => ?_⟩
    have hp : f s x ∈ Metric.closedBall (0:F) A := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (hA s hs x hx).val
    exact (hB s hs _ hp).comp (hA s hs x hx) ha hb (hf.fixed s).contDiffAt (hg.fixed s).contDiffAt

end Controlled

end Control


namespace Residual

variable (B : Residual)

lemma controlled : Controlled (fun s x => B.D (s,x)) where
  smooth := B.hD
  bound K hk := by
    obtain ⟨C,hC⟩ := B.bound K hk
    refine ⟨max 1 C,le_max_left _ _,fun s hs x hx => ?_⟩
    obtain ⟨h₀,h₁,h₂⟩ := hC s hs x hx
    exact (JetBound.of_apply (f := fun y => B.D (s,y)) ((norm_nonneg _).trans h₀) h₀ h₁ h₂).mono (le_max_right _ _)

def ofControlled {f : ℝ → V3 → Endo} (h : Controlled f) : Residual where
  D := f.uncurry
  hD := h.smooth
  bound K hk := by
    obtain ⟨C,_,hC⟩ := h.bound K hk
    exact ⟨C,fun s hs x hx => ⟨(hC s hs x hx).val,(hC s hs x hx).fst,
      fun _ _ hu hv => (hC s hs x hx).apply₂ hu hv⟩⟩

def tangential : Residual :=
  ofControlled ((Controlled.static
    (show ContDiff ℝ 2 (fun p : V3 × Endo => tangentPart p.1 p.2) from
      smooth_tangentPart contDiff_fst contDiff_snd)).comp
        ((Controlled.static contDiff_id).prod B.controlled))

lemma tangential_apply (s : ℝ) (x : V3) :
    B.tangential.D (s,x) = tangentPart x (B.D (s,x)) := rfl

end Residual

end RN


end

end NullPenrose.ShearedFit
