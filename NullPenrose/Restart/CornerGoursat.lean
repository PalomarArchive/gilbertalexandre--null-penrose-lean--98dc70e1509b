module

public import NullPenrose.Restart.CornerSlabExact
public import NullPenrose.Characteristic.QuasilinearWavePrepared

/-!
# The smooth characteristic initial-value theorem on a finite slab
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem through_first {f g : Slice → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : Through 1 f g)
    (z : ℝ × Plane) :
    f (0,z) = g (0,z) ∧ fderiv ℝ f (0,z) = fderiv ℝ g (0,z) := by
  refine ⟨h z 0 (by decide), ?_⟩
  have hn : fderiv ℝ f (0,z) (eU Plane) = fderiv ℝ g (0,z) (eU Plane) :=
    h z 1 le_rfl
  have ht : tangent f (0,z) = tangent g (0,z) := h.tangent hf hg z 0 (by decide)
  apply ContinuousLinearMap.ext
  intro y
  have he : y = y.1 • eU Plane + (0,y.2) := by ext <;> simp [eU]
  have ht' : fderiv ℝ f (0,z) (0,y.2) = fderiv ℝ g (0,z) (0,y.2) :=
    DFunLike.congr_fun ht y.2
  rw [he,map_add,map_add,map_smul,map_smul,hn,ht']

theorem retained_first {f g : Slice → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ k ≤ 1, jetU k f = jetU k g ∧ jetV k f = jetV k g)
    {p : Slice} (hp : p ∈ axes) : f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p := by
  rcases p with ⟨u,v,x⟩
  rcases (show u = 0 ∨ v = 0 from hp) with rfl | rfl
  · exact through_first hf hg ((through_iff hf hg).mpr (fun k hk => (h k hk).1)) _
  have h₁ := exchange_smooth hf
  have h₂ := exchange_smooth hg
  obtain ⟨he,hd⟩ := through_first h₁ h₂
    ((through_iff h₁ h₂).mpr (fun k hk => (h k hk).2)) (u,x)
  refine ⟨he,?_⟩
  apply ContinuousLinearMap.ext
  intro y
  have he' : D (swapL y) (exchange f) (0,u,x) = D (swapL y) (exchange g) (0,u,x) :=
    DFunLike.congr_fun hd _
  rw [D_exchange hf,D_exchange hg] at he'
  exact he'

theorem extend_near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W U : Set E} {w : E → F}
    (hk : IsCompact W) (ho : IsOpen U) (hi : W ⊆ U) (hw : ContDiffOn ℝ ∞ w U) :
    ∃ g, ContDiff ℝ ∞ g ∧ ∀ p ∈ W, g =ᶠ[𝓝 p] w := by
  obtain ⟨L,hL,h₁,h₂⟩ := exists_compact_between hk ho hi
  obtain ⟨g,hg,_,he,_⟩ := localize_flat (S := ∅) hL ho h₂ hw
    (fun _ _ hp => False.elim hp.1)
  exact ⟨g,hg,fun p hp => mem_of_superset (mem_interior_iff_mem_nhds.mp (h₁ hp)) (fun _ h => he h)⟩

theorem Formula.op_congr {f g : Slice → F} {p : Slice}
    (P : Formula F) (h : f =ᶠ[𝓝 p] g) : P.op f p = P.op g p := by
  have h₁ {y : Slice} (he : f =ᶠ[𝓝 y] g) (v : Slice) : D v f y = D v g y := by
    rw [D,D,he.fderiv_eq]
  have h₂ (v : Slice) : D v f =ᶠ[𝓝 p] D v g :=
    h.eventuallyEq_nhds.mono fun _ hy => h₁ hy v
  have ht : first f p = first g p := funext fun i => h₁ h _
  have hs : second f p = second g p := by
    funext i j
    rw [second,second,D,D,(h₂ _).fderiv_eq]
  rw [op,op,h.eq_of_nhds,hs,ht]

theorem Prepared.leg_flat [FiniteDimensional ℝ F] {P : Formula F} {f : Slice → F}
    {K : Set Plane} {L V ε δ : ℝ} (H : Prepared P f L V K) (hL : Size K V L)
    (hε : 0 < ε) (ht : ε < 1) {w : Point → F}
    (hw : H.perturbation.Interior L (H.forcing ε) (-1) (V+1) 0 δ w)
    {p : Slice} (hp : p ∈ slab ε V K) (ha : p ∈ axes) :
    ∀ n, iteratedFDeriv ℝ n w (encode L p) = 0 := by
  obtain ⟨hs,hx⟩ := hL.encoded ht hp
  have hv : (encode L p).1 < V+1 := hs.1.2
  have hz : |(encode L p).2 0| ≤ 1/4 :=
    (norm_le_pi_norm (encode L p).2 0).trans hx
  apply prepared_legs H hL.positive (by norm_num) hv (by linarith [hL.time,hL.positive]) hε hw
    ⟨add_nonneg hp.1.1 hp.2.1.1, le_rfl⟩
  · exact abs_le.mp (hz.trans (by norm_num))
  rw [encode_apply]
  change p.1+p.2.1 ≤ L * |(p.2.1-p.1)/L|
  rw [abs_div,abs_of_pos hL.positive,mul_div_cancel₀ _ hL.positive.ne']
  rcases ha with h | h
  · rw [h,zero_add,sub_zero,abs_of_nonneg hp.2.1.1]
  rw [h,add_zero,zero_sub,abs_neg,abs_of_nonneg hp.1.1]

theorem Prepared.solve_patch [FiniteDimensional ℝ F] {P : Formula F} {f : Slice → F}
    {K : Set Plane} {L V ε δ : ℝ} (H : Prepared P f L V K)
    (hk : IsCompact K) (hL : Size K V L)
    (hε : 0 < ε) (ht : ε < 1) (hr : ε ≤ H.radius) (hδ : δ ≤ H.radius)
    {w : Point → F} (hw : H.perturbation.Interior L (H.forcing ε) (-1) (V+1) 0 δ w) :
    ∃ u : Slice → F, ContDiff ℝ ∞ u ∧ Flat (u - H.function) (slab ε V K ∩ axes) ∧
      ∀ p ∈ slab ε V K, ‖u p - H.function p‖ ≤ δ ∧
        (p,u p) ∈ P.domain ∧ P.op u p = 0 := by
  have hc : IsCompact (slab ε V K) := isCompact_Icc.prod (isCompact_Icc.prod hk)
  have ho : IsOpen (region (-1) (V+1)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨g,hg,he⟩ := extend_near (hc.image (encode L).continuous) ho
    (image_subset_iff.mpr fun _ h => (hL.encoded ht h).1)
    (show ContDiffOn ℝ ∞ w (region (-1) (V+1)) from fun p hp => (hw.smooth p hp).contDiffWithinAt)
  let u := H.function + g ∘ encode L
  refine ⟨u,H.approximation.smooth.add (hg.comp (encode L).contDiff),?_,?_⟩
  · rw [show u - H.function = g ∘ encode L from add_sub_cancel_left _ _]
    intro n p hp
    rw [(encode L).iteratedFDeriv_comp_right hg p (by simp),
      ((he _ (mem_image_of_mem _ hp.1)).iteratedFDeriv ℝ n).eq_of_nhds,
      H.leg_flat hL hε ht hw hp.1 hp.2 n]
    ext
    simp
  intro p hp
  have hx : u =ᶠ[𝓝 p] H.actual w := by
    filter_upwards [(encode L).continuous.continuousAt.eventually
      (he _ (mem_image_of_mem _ hp))] with y hy
    rw [H.actual_eq hL.positive,← hy]
    rfl
  obtain ⟨hs,hy⟩ := hL.encoded ht hp
  rw [hx.eq_of_nhds,P.op_congr hx]
  exact (Prepared.physical hL.positive hε ht.le hδ hr hw hp hs hy).2

theorem flat_first {f g : Slice → F} {S : Set Slice} {p : Slice}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Flat (f - g) S) (hp : p ∈ S) :
    f p = g p ∧ fderiv ℝ f p = fderiv ℝ g p := by
  constructor
  · apply sub_eq_zero.mp
    change (f - g) p = 0
    rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := f-g) (x := p) (m := fun _ => 0),h 0 p hp]
    rfl
  apply sub_eq_zero.mp
  rw [← fderiv_sub (hf.differentiable (by simp) p) (hg.differentiable (by simp) p)]
  apply ContinuousLinearMap.ext
  intro v
  have he := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := f-g) (x := p) (fun _ => v)
  rw [h 1 p hp] at he
  exact he.symm

/-- A single smooth two-leg jet satisfying the reduced equations on the axes
extends to a smooth solution for the full prescribed affine time, uniformly
over any compact angular patch inside the coordinate chart. The first jet is
retained on both closed legs, including the corner. -/
theorem Formula.goursat [FiniteDimensional ℝ F] (P : Formula F)
    {f : Slice → F} {K : Set Plane} {Z : Set Slice} {V : ℝ}
    (hf : ContDiff ℝ ∞ f) (hV : 0 < V) (ho : IsOpen Z) (h : P.Initial f Z)
    (hk : IsCompact K) (ha : longLeg V K ⊆ Z) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ u : Slice → F, ContDiff ℝ ∞ u ∧
      ∀ p ∈ slab ε V K, (p,u p) ∈ P.domain ∧ P.op u p = 0 ∧
        (p ∈ axes → u p = f p ∧ fderiv ℝ u p = fderiv ℝ f p) := by
  obtain ⟨L,hL⟩ := size_exists hk V
  obtain ⟨H⟩ := prepared P hL.positive hV hf ho h hk ha
  have hc : (0:ℝ) ∈ Ioo (-1) (V+1) := ⟨by norm_num,by linarith⟩
  have hs := prepared_solve H hL.positive hc H.positive
  filter_upwards [hs,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds H.positive)] with ε he hε ht hr
  obtain ⟨w,hw⟩ := he
  obtain ⟨u,hu,hh,hp⟩ := H.solve_patch hk hL hε ht (le_of_lt hr) le_rfl hw
  refine ⟨u,hu,?_⟩
  intro p hz
  refine ⟨(hp p hz).2.1,(hp p hz).2.2,fun hx => ?_⟩
  have hs' := H.approximation.smooth
  have ha' := flat_first hu hs' hh (p := p) ⟨hz,hx⟩
  have he' := retained_first hs' hf H.approximation.retained hx
  exact ⟨ha'.1.trans he'.1,ha'.2.trans he'.2⟩

end Chart

end

end NullPenrose.Characteristic.Goursat
