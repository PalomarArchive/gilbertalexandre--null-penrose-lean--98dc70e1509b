module

public import NullPenrose.ShearedComplete.MovingDerivative

/-!
# Extremal restart across a moving join

The endpoint of the inner interval is the positive part of the translated
break. The extremal comparison kernels and the coframe difference make the
value and first differential of the moment density vanish at a crossing.
The signed primitive therefore has a zero two-jet there and clipping its
support preserves joint C² regularity, without changing the geometric data.
-/

@[expose] public section

namespace NullPenrose.Restart

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.ShearedFit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E → ℝ} {x : E}

private def clip (T : E → ℝ) (F₀ : E → F) (y : E) : F := if 0 < T y then F₀ y else 0

private theorem clip_deriv {G : E → F} {G' : E → E →L[ℝ] F}
    (hT : ContinuousAt T x) (hG : HasFDerivAt G (G' x) x)
    (hz : T x = 0 → G x = 0 ∧ G' x = 0) :
    HasFDerivAt (clip T G) (clip T G' x) x := by
  rcases lt_trichotomy (T x) 0 with h | h | h
  · rw [clip, ite_eq_right (not_lt.mpr h.le)]
    apply (hasFDerivAt_const (𝕜 := ℝ) (0 : F) x).congr_of_eventuallyEq
    filter_upwards [hT.eventually (gt_mem_nhds h)] with y hy
    exact ite_eq_right (not_lt.mpr (le_of_lt hy))
  · obtain ⟨h₀,h₁⟩ := hz h
    rw [clip, ite_eq_right (by simp [h])]
    apply HasFDerivAt.of_isLittleO
    have hl := hG.isLittleO
    simp only [h₀,h₁,zero_apply,sub_zero] at hl
    simp only [show clip T G x = 0 by simp [clip,h], zero_apply,sub_zero]
    apply Asymptotics.IsBigO.trans_isLittleO _ hl
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with y
    by_cases hy : 0 < T y <;> simp [clip, hy]
  · rw [clip, ite_eq_left h]
    apply hG.congr_of_eventuallyEq
    filter_upwards [hT.eventually (lt_mem_nhds h)] with y hy
    exact ite_eq_left hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem clip_continuous {G : E → F} (hT : ContinuousAt T x) (hG : ContinuousAt G x)
    (hz : T x = 0 → G x = 0) : ContinuousAt (clip T G) x := by
  rcases lt_trichotomy (T x) 0 with h | h | h
  · apply (continuousAt_const (y := (0:F))).congr
    filter_upwards [hT.eventually (gt_mem_nhds h)] with y hy
    exact (ite_eq_right (not_lt.mpr (le_of_lt hy))).symm
  · rw [ContinuousAt, show clip T G x = 0 by simp [clip,h]]
    apply tendsto_iff_forall_eventually_mem.mpr
    intro U hU
    filter_upwards [hG.eventually (show U ∈ 𝓝 (G x) by rwa [hz h])] with y hy
    unfold clip
    split
    · exact hy
    · exact mem_of_mem_nhds hU
  · apply hG.congr
    filter_upwards [hT.eventually (lt_mem_nhds h)] with y hy
    exact (ite_eq_left hy).symm

private theorem clip_smooth {G : E → F} {G' : E → E →L[ℝ] F}
    (hT : ContDiffAt ℝ 2 T x)
    (hG : ∀ᶠ y in 𝓝 x, HasFDerivAt G (G' y) y)
    (hd : ContDiffAt ℝ 1 G' x)
    (hz : ∀ᶠ y in 𝓝 x, T y = 0 → G y = 0 ∧ G' y = 0 ∧ fderiv ℝ G' y = 0) :
    ContDiffAt ℝ 2 (clip T G) x := by
  have ht := (hT.eventually (by norm_num)).mono fun _ hy => hy.continuousAt
  have hl := hd.eventually (by norm_num)
  refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr ⟨clip T G', ⟨_, hG.and (ht.and hz), ?_⟩, ?_⟩
  · rintro y ⟨hg, ht', hz'⟩
    exact clip_deriv ht' hg fun h => ⟨(hz' h).1,(hz' h).2.1⟩
  · refine contDiffAt_one_iff.mpr ⟨clip T (fderiv ℝ G'), _, hl.and (ht.and hz), ?_, ?_⟩
    · rintro y ⟨hy, ht', hz'⟩
      exact (clip_continuous ht' (hy.fderiv_right (m := 0) (by norm_num)).continuousAt
        (fun h => (hz' h).2.2)).continuousWithinAt
    · rintro y ⟨hy, ht', hz'⟩
      exact clip_deriv ht' (hy.differentiableAt (by norm_num)).hasFDerivAt fun h => (hz' h).2

private theorem clip_mul {H : E → ℝ} (hT : ContDiffAt ℝ 2 T x) (hH : ContDiffAt ℝ 2 H x)
    (hz : ∀ᶠ y in 𝓝 x, T y = 0 → H y = 0 ∧ fderiv ℝ H y = 0) :
    ContDiffAt ℝ 2 (clip T (T * H)) x := by
  let G' := fun y => T y • fderiv ℝ H y + H y • fderiv ℝ T y
  apply clip_smooth (G' := G') hT
  · filter_upwards [hT.eventually (by norm_num),hH.eventually (by norm_num)] with y ht hh
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.mul
      (hh.differentiableAt (by norm_num)).hasFDerivAt
  · exact ((hT.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).smul
      (hH.fderiv_right (by norm_num))).add
        ((hH.of_le (by norm_num)).smul (hT.fderiv_right (by norm_num)))
  · filter_upwards [hT.eventually (by norm_num),hH.eventually (by norm_num),hz] with y ht hh he hy
    obtain ⟨h₀,h₁⟩ := he hy
    refine ⟨by simp [hy], by simp [G',hy,h₀], ?_⟩
    have t := (ht.differentiableAt (by norm_num)).hasFDerivAt
    have u := (hh.differentiableAt (by norm_num)).hasFDerivAt
    have dt := ((ht.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have du := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hd : HasFDerivAt (𝕜 := ℝ) G' 0 y := by
      convert (t.smul du).add (u.smul dt) using 1
      simp [hy,h₀,h₁]
    exact hd.fderiv

variable {f : E → ℝ → ℝ}

private theorem rescale_zero (hT : ContDiffAt ℝ 2 T x) (h : T x = 0)
    (hf : ContDiffAt ℝ 2 f.uncurry (x,0)) (hz : f x 0 = 0)
    (hd : fderiv ℝ f.uncurry (x,0) = 0) :
    (∫ t in (0:ℝ)..1, f x (T x * t)) = 0 ∧
      fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, f y (T y * t)) x = 0 := by
  refine ⟨by simp [h,hz],?_⟩
  let F₁ := fun y t => f y (T y * t)
  have hc : ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ 2 F₁.uncurry (x,t) := by
    intro t _
    have ht : ContDiffAt ℝ 2 (fun z : E × ℝ => (z.1,T z.1 * z.2)) (x,t) :=
      contDiffAt_fst.prodMk ((hT.comp _ contDiffAt_fst).mul contDiffAt_snd)
    exact (show ContDiffAt ℝ 2 f.uncurry (x,T x * t) by simpa [h] using hf).comp (x,t) ht
  obtain ⟨U,hU,hx,hsm⟩ := smooth_tube hc
  have hD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU.mem_nhds hx) (hsm.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hd₀ (t : ℝ) : fderiv ℝ (fun y => F₁ y t) x = 0 := by
    have ht := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
      ((hT.differentiableAt (by norm_num)).hasFDerivAt.mul_const t)
    have hq : HasFDerivAt f.uncurry (0 : E × ℝ →L[ℝ] ℝ) (id x,T x * t) := by
      simpa [h,hd] using (hf.differentiableAt (by norm_num)).hasFDerivAt
    exact (hq.comp x ht).fderiv
  change fderiv ℝ (fun y => ∫ t in (0:ℝ)..1, F₁ y t) x = 0
  rw [hD.fderiv]
  simp [hd₀]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem rescale_clip (T : E → ℝ) (f : E → ℝ → ℝ) :
    (fun y => ∫ s in (0:ℝ)..max 0 (T y), f y s) =
      clip T (T * fun y => ∫ t in (0:ℝ)..1, f y (T y * t)) := by
  funext y
  rcases le_or_gt (T y) 0 with h | h
  · simp [clip, max_eq_left h, not_lt.mpr h]
  · simp only [clip, ite_eq_left h, max_eq_right h.le, Pi.mul_apply]
    simp

private theorem clipped_zero (hT : DifferentiableAt ℝ T x)
    (hz : T x = 0 → f x 0 = 0) (ht : T x ≤ 0)
    (hf : ContDiffAt ℝ 2 f.uncurry (x,0)) :
    HasFDerivAt (𝕜 := ℝ) (fun y => ∫ s in (0:ℝ)..max 0 (T y), f y s) 0 x := by
  rcases ht.eq_or_lt with h | h
  · rw [rescale_clip]
    have h₁ : ContinuousAt (fun y => ∫ t in (0:ℝ)..1, f y (T y * t)) x := by
      have H := smooth_integral (x := (x, (0:ℝ))) (f := fun z t => f z.1 (z.2*t)) (fun t _ =>
        (show ContDiffAt ℝ 2 f.uncurry (x,0*t) by simpa using hf).comp
          (f := fun z : (E × ℝ) × ℝ => (z.1.1,z.1.2*z.2)) ((x,(0:ℝ)),t)
          (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.mul contDiffAt_snd)))
      exact H.continuousAt.comp_of_eq (continuousAt_id.prodMk hT.continuousAt) (by simp [h])
    apply HasFDerivAt.of_isLittleO
    simp only [show clip T (T * fun y => ∫ t in (0:ℝ)..1, f y (T y * t)) x = 0 by simp [clip, h], zero_apply, sub_zero]
    have hl : (fun y => ∫ t in (0:ℝ)..1, f y (T y * t)) =o[𝓝 x] (fun _ => (1:ℝ)) :=
      (Asymptotics.isLittleO_const_iff one_ne_zero).mpr (by simpa [h,hz h] using h₁.tendsto)
    have ho := hT.isBigO_sub.norm_right.smul_isLittleO hl
    simp only [h,sub_zero,smul_eq_mul,mul_one,Asymptotics.isLittleO_norm_right] at ho
    refine Asymptotics.IsBigO.trans_isLittleO ?_ ho
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with y
    by_cases hy : 0 < T y <;> simp [clip,hy]
  · apply (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq
    filter_upwards [hT.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [max_eq_left (le_of_lt hy)]

/-- C² regularity of the exact truncated moment, including at a crossing of
the new origin by the break graph. -/
theorem smooth_clipped (hT : ContDiffAt ℝ 2 T x)
    (hf : ∀ s ∈ Icc 0 (max 0 (T x)), ContDiffAt ℝ 2 f.uncurry (x,s))
    (hz : ∀ᶠ y in 𝓝 x, T y = 0 → f y 0 = 0 ∧ fderiv ℝ f.uncurry (y,0) = 0) :
    ContDiffAt ℝ 2 (fun y => ∫ s in (0:ℝ)..max 0 (T y), f y s) x := by
  rcases lt_or_ge (T x) 0 with h | h
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hT.continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [max_eq_left (le_of_lt hy)]
  rw [rescale_clip]
  apply clip_mul hT
  · apply smooth_integral
    intro t ht
    have hm : T x * t ∈ Icc 0 (max 0 (T x)) := by
      rw [max_eq_right h]
      exact ⟨mul_nonneg h ht.1, mul_le_of_le_one_right h ht.2⟩
    have ht' : ContDiffAt ℝ 2 (fun z : E × ℝ => (z.1,T z.1 * z.2)) (x,t) :=
      contDiffAt_fst.prodMk ((hT.comp _ contDiffAt_fst).mul contDiffAt_snd)
    exact (hf _ hm).comp (x,t) ht'
  · have hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f.uncurry (y,0) :=
      (continuousAt_id.prodMk continuousAt_const).eventually
        ((hf 0 ⟨le_rfl, le_max_left _ _⟩).eventually (by norm_num))
    filter_upwards [hT.eventually (by norm_num),hp,hz] with y ht hp' he hy
    exact rescale_zero ht hy hp' (he hy).1 (he hy).2

private theorem endpoint (hf : ∀ s ∈ uIcc 0 (T x), ContDiffAt ℝ 2 f.uncurry (x,s))
    :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..t, f x s) (f x (T x)) (T x) := by
  have h : ContDiffAt ℝ 2 (f x) (T x) :=
    (hf _ right_mem_uIcc).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have ho : IsOpen {s : ℝ | ContDiffAt ℝ 2 (f x) s} :=
    isOpen_iff_mem_nhds.mpr fun s (hs : ContDiffAt ℝ 2 (f x) s) => hs.eventually (by norm_num)
  exact intervalIntegral.integral_hasDerivAt_right (segment_integrable hf)
    (ContinuousAt.stronglyMeasurableAtFilter ho
      (fun t (ht : ContDiffAt ℝ 2 (f x) t) => ht.continuousAt) _ h) h.continuousAt

private theorem derivative_full (hT : DifferentiableAt ℝ T x)
    (hf : ∀ s ∈ uIcc 0 (T x), ContDiffAt ℝ 2 f.uncurry (x,s))
    (q : E) :
    fderiv ℝ (fun z => ∫ s in (0:ℝ)..T z, f z s) x q =
      (∫ s in (0:ℝ)..T x, fderiv ℝ (fun z => f z s) x q) + f x (T x) * fderiv ℝ T x q := by
  let H (p : E × ℝ) := ∫ s in (0:ℝ)..p.2, f p.1 s
  have hH : ContDiffAt ℝ 2 H (x,T x) := by
    apply smooth_primitive (f := fun p => f p.1) contDiffAt_const contDiffAt_snd
    intro s hs
    exact (hf s hs).comp ((x,T x),s) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have h := (hH.differentiableAt (by norm_num)).hasFDerivAt
  have hu := h.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk hT.hasFDerivAt)
  have ht := (h.comp (T x) (hasFDerivAt_prodMk_right x (T x))).unique
    (endpoint hf).hasFDerivAt
  obtain ⟨U, hU, hx, hc⟩ := smooth_tube hf
  have hv := h.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (T x))
  have hw := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU.mem_nhds hx) (hc.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  have hp := hw.unique hv
  have ht' (t : ℝ) : fderiv ℝ H (x,T x) (0,t) = f x (T x) * t := by
    simpa [mul_comm] using congrArg (fun L : ℝ →L[ℝ] ℝ => L t) ht
  rw [← ContinuousLinearMap.intervalIntegral_apply (segment_diff_integrable hf), hp]
  change fderiv ℝ (H ∘ fun z => (id z,T z)) x q = _
  rw [hu.fderiv]
  change fderiv ℝ H (x,T x) (q,fderiv ℝ T x q) = fderiv ℝ H (x,T x) (q,0) + _
  rw [show (q,fderiv ℝ T x q) = (q,(0:ℝ)) + (0,fderiv ℝ T x q) by simp,
    map_add, ht']


/-- Leibniz formula including the endpoint current. The graph term vanishes
at the crossing even though the clipped upper limit need not be differentiable. -/
theorem derivative_clipped_full (hT : ContDiffAt ℝ 2 T x)
    (hf : ∀ s ∈ Icc 0 (max 0 (T x)), ContDiffAt ℝ 2 f.uncurry (x,s))
    (hz : ∀ᶠ y in 𝓝 x, T y = 0 → f y 0 = 0 ∧ fderiv ℝ f.uncurry (y,0) = 0)
    (q : E) :
    fderiv ℝ (fun z => ∫ s in (0:ℝ)..max 0 (T z), f z s) x q =
      (∫ s in (0:ℝ)..max 0 (T x), fderiv ℝ (fun z => f z s) x q) +
        if 0 < T x then f x (T x) * fderiv ℝ T x q else 0 := by
  rcases le_or_gt (T x) 0 with h | h
  · have hd := clipped_zero (hT.differentiableAt (by norm_num))
      (fun he => (hz.self_of_nhds he).1) h (hf 0 ⟨le_rfl,le_max_left _ _⟩)
    simp [hd.fderiv,max_eq_left h,not_lt.mpr h]
  · have he : (fun z => ∫ s in (0:ℝ)..max 0 (T z), f z s) =ᶠ[𝓝 x]
        fun z => ∫ s in (0:ℝ)..T z, f z s := by
      filter_upwards [hT.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp [max_eq_right (le_of_lt hy)]
    rw [max_eq_right h.le] at hf
    rw [he.fderiv_eq, max_eq_right h.le, ite_eq_left h]
    exact derivative_full (hT.differentiableAt (by norm_num))
      (by rwa [uIcc_of_le h.le]) q

/-- At a matched endpoint the clipped integral differentiates at fixed affine
parameter with no graph term. -/
theorem derivative_clipped (hT : ContDiffAt ℝ 2 T x)
    (hf : ∀ s ∈ Icc 0 (max 0 (T x)), ContDiffAt ℝ 2 f.uncurry (x,s))
    (hz : ∀ᶠ y in 𝓝 x, T y = 0 → f y 0 = 0 ∧ fderiv ℝ f.uncurry (y,0) = 0)
    (he : f x (T x) = 0) (q : E) :
    fderiv ℝ (fun z => ∫ s in (0:ℝ)..max 0 (T z), f z s) x q =
      ∫ s in (0:ℝ)..max 0 (T x), fderiv ℝ (fun z => f z s) x q := by
  simp [derivative_clipped_full hT hf hz, he]

end

end NullPenrose.Restart
