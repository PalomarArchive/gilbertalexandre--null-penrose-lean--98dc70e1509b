module

public import NullPenrose.ShearedComplete.ImpactRegularity

/-!
# Joint regularity of the finite-radius comparison kernels

The travel integral depends smoothly on the scale, the squared impact and both
endpoints. Its radial derivative stays strictly positive through the horizon, so
the local implicit solution agrees with the global canonical ray there too.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional



section Primitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smooth_tube {x : E} {f : E → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 f.uncurry (x,t)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 f.uncurry (U ×ˢ uIcc a b) := by
  let W := {q : E × ℝ | ContDiffAt ℝ 2 f.uncurry q}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun q hq =>
    (show ContDiffAt ℝ 2 f.uncurry q from hq).eventually (by norm_num)
  have hsub : {x} ×ˢ uIcc a b ⊆ W := by
    rintro ⟨y,t⟩ ⟨rfl : y = x, ht⟩
    exact hf t ht
  obtain ⟨U, V, hU, -, hx, ht, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc ho hsub
  refine ⟨U, hU, hx rfl, fun q hq => ?_⟩
  exact (show ContDiffAt ℝ 2 f.uncurry q from hUV ⟨hq.1, ht hq.2⟩).contDiffWithinAt

lemma smooth_integral {x : E} {f : E → ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f.uncurry (x,t)) :
    ContDiffAt ℝ 2 (fun y => ∫ t in (0:ℝ)..1, f y t) x := by
  obtain ⟨U, hU, hx, hc⟩ := smooth_tube (a := 0) (b := 1) (f := f) (x := x)
    (by rwa [uIcc_of_le zero_le_one])
  rw [uIcc_of_le zero_le_one] at hc
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact (ContDiffOn.parametric_integral (n := 2) hU isCompact_Icc Ioc_subset_Icc_self hc
    measure_Ioc_lt_top.ne).contDiffAt (hU.mem_nhds hx)

lemma smooth_primitive {x : E} {A B : E → ℝ} {f : E → ℝ → ℝ}
    (ha : ContDiffAt ℝ 2 A x) (hb : ContDiffAt ℝ 2 B x)
    (hf : ∀ t ∈ uIcc (A x) (B x), ContDiffAt ℝ 2 f.uncurry (x,t)) :
    ContDiffAt ℝ 2 (fun y => ∫ t in A y..B y, f y t) x := by
  let F : E → ℝ → ℝ := fun y t => f y (A y + (B y - A y) * t)
  have hF : ContDiffAt ℝ 2 (fun y => ∫ t in (0:ℝ)..1, F y t) x := by
    refine smooth_integral (fun t ht => ?_)
    have hm : A x + (B x - A x) * t ∈ uIcc (A x) (B x) := by
      rcases le_total (A x) (B x) with h | h
      · rw [uIcc_of_le h]
        constructor <;> nlinarith [ht.1, ht.2]
      · rw [uIcc_of_ge h]
        constructor <;> nlinarith [ht.1, ht.2]
    have hA : ContDiffAt ℝ 2 (fun p : E × ℝ => A p.1) (x,t) := ha.comp _ contDiffAt_fst
    have hB : ContDiffAt ℝ 2 (fun p : E × ℝ => B p.1) (x,t) := hb.comp _ contDiffAt_fst
    exact (hf _ hm).comp (x,t) (contDiffAt_fst.prodMk (hA.add ((hB.sub hA).mul contDiffAt_snd)))
  refine ((hb.sub ha).smul hF).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change _ = (B y - A y) • ∫ t in (0:ℝ)..1, F y t
  rw [show F y = fun t => f y (A y + (B y - A y) * t) from rfl,
    intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one, add_sub_cancel]

end Primitive

abbrev Triple := ℝ × ℝ × ℝ

variable {a y s R : ℝ}

lemma smooth_DY (ha : 0 < a) (hy : y ∈ YD a) (hR : a / 2 ≤ R) :
    ContDiffAt ℝ 2 (fun p : Triple => DY p.1 p.2.1 p.2.2) (a,y,R) := by
  have h : R ≠ 0 := (lt_of_lt_of_le (half_pos ha) hR).ne'
  refine ContDiffAt.sqrt ?_ (QY_pos ha hy hR).ne'
  unfold QY f
  fun_prop (disch := simp [h])

lemma smooth_travel (ha : 0 < a) (hy : y ∈ YD a) (hR : a / 2 ≤ R) :
    ContDiffAt ℝ 2 (fun p : Triple => travelY p.1 p.2.1 p.2.2) (a,y,R) := by
  apply smooth_primitive (f := fun p t => 1 / DY p.1 p.2.1 t) contDiffAt_fst contDiffAt_snd.snd
  intro t ht
  have ht' : a / 2 ≤ t := (le_inf (by linarith) hR).trans ht.1
  have hD := (smooth_DY ha hy ht').comp ((a,y,R),t)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  exact contDiffAt_const.div hD (DY_pos ha hy ht').ne'

lemma smooth_lker (ha : 0 < a) (hy : y ∈ YD a) (hR : a / 2 ≤ R) :
    ContDiffAt ℝ 2 (fun p : Triple => lkerY p.1 p.2.1 p.2.2) (a,y,R) := by
  apply smooth_primitive (f := fun p t => lDensY p.1 p.2.1 t) contDiffAt_fst contDiffAt_snd.snd
  intro t ht
  have ht' : a / 2 ≤ t := (le_inf (by linarith) hR).trans ht.1
  have ht0 : t ≠ 0 := (lt_of_lt_of_le (half_pos ha) ht').ne'
  have hD := (smooth_DY ha hy ht').comp ((a,y,R),t)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  exact (contDiffAt_const.sub (contDiffAt_fst.fst.div contDiffAt_snd ht0)).div
    ((contDiffAt_snd.pow 2).mul (hD.pow 3))
    (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 3 (DY_pos ha hy ht').ne'))



lemma partial_invertible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {x : E} {t c : ℝ} (hF : ContDiffAt ℝ 2 F (x,t))
    (hd : HasDerivAt (fun r => F (x,r)) c t) (hc : c ≠ 0) :
    (fderiv ℝ F (x,t) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
  have he := ((hF.differentiableAt (by norm_num)).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_right x t)).unique hd.hasFDerivAt
  rw [he]
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    ?_ ?_ <;> ext <;> simp [hc]

/-- Joint smoothness up to the initial radius, including zero impact. -/
lemma smooth_ray (ha : 0 < a) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => rayY p.1 p.2.1 p.2.2) (a,y,s) := by
  let x : Triple := (a,y,s)
  let r := rayY a y s
  let F : Triple × ℝ → ℝ := fun p => travelY p.1.1 p.1.2.1 p.2 - p.1.2.2
  obtain ⟨hr, ht⟩ := rayY_spec ha hy ((travelY_half_neg ha hy).trans_le hs)
  have hc := (smooth_travel ha hy hr.le).comp (x,r)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  have hF : ContDiffAt ℝ 2 F (x,r) := hc.sub contDiffAt_fst.snd.snd
  have hd : HasDerivAt (fun R => F (x,R)) (1 / DY a y r) r :=
    (hasDerivAt_travelY_R ha hy hr).sub_const s
  have hi := partial_invertible hF hd (one_div_ne_zero (DY_pos ha hy hr.le).ne')
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let G := hF.implicitFunction hn hi
  have hG : ContDiffAt ℝ 2 G x := hF.contDiffAt_implicitFunction hn hi
  have hx : G x = r := hF.implicitFunction_apply_self hn hi
  have hR : ∀ᶠ p in 𝓝 x, p.1 / 2 < G p := by
    exact (show ContinuousAt (fun p : Triple => p.1 / 2) x by fun_prop).eventually_lt
      hG.continuousAt (by rw [hx]; exact hr)
  have hY : ∀ᶠ p in 𝓝 x, 0 < p.1 ∧ p.2.1 ∈ YD p.1 := by
    have ho : IsOpen {p : Triple | 0 < p.1 ∧ p.2.1 ∈ YD p.1} := by
      unfold YD dc
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
    exact ho.mem_nhds ⟨ha, hy⟩
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [hR, hY, hF.eventually_apply_implicitFunction hn hi] with p hp hpy heq
  have he : travelY p.1 p.2.1 (G p) = p.2.2 := by
    change travelY p.1 p.2.1 (G p) - p.2.2 = travelY a y (rayY a y s) - s at heq
    rw [ht, sub_self] at heq
    exact sub_eq_zero.mp heq
  exact he ▸ rayY_travelY hpy.1 hpy.2 hp


/-- The isotropic weight evaluated on the canonical ray. -/
def kY (a y s : ℝ) := k a (rayY a y s)

/-- The regular coefficient of the rank-one anisotropy, including at zero impact.
The full anisotropic weight in the aligned frame is `y * hY`. -/
def hY (a y s : ℝ) :=
  3 * a * DY a y (rayY a y s) * lkerY a y (rayY a y s) / rayY a y s ^ 4

lemma smooth_kY (ha : 0 < a) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => kY p.1 p.2.1 p.2.2) (a,y,s) := by
  have hr := smooth_ray ha hy hs
  have h0 : 0 < rayY a y s := ha.trans_le (a_le_rayY ha hy hs)
  exact contDiffAt_fst.div (hr.pow 3) (pow_ne_zero _ h0.ne')

lemma smooth_hY (ha : 0 < a) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    ContDiffAt ℝ 2 (fun p : Triple => hY p.1 p.2.1 p.2.2) (a,y,s) := by
  have hr := smooth_ray ha hy hs
  have h0 : 0 < rayY a y s := ha.trans_le (a_le_rayY ha hy hs)
  have hh : a / 2 ≤ rayY a y s := (half_le_self ha.le).trans (a_le_rayY ha hy hs)
  have hp := (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hr))
  have hD := (smooth_DY ha hy hh).comp (a,y,s) hp
  have hL := (smooth_lker ha hy hh).comp (a,y,s) hp
  exact (((contDiffAt_const.mul contDiffAt_fst).mul hD).mul hL).div
    (hr.pow 4) (pow_ne_zero 4 h0.ne')

lemma Kker_eq_kY_hY (hy0 : 0 ≤ y) :
    Kker a (Real.sqrt y) (rayY a y s) = kY a y s + y * hY a y s := by
  unfold kY hY Kker
  rw [D_eq, lker_eq, Real.sq_sqrt hy0]
  ring

lemma kY_nonneg (ha : 0 < a) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    0 ≤ kY a y s := by
  have h0 : 0 < rayY a y s := ha.trans_le (a_le_rayY ha hy hs)
  unfold kY k
  positivity

lemma hY_nonneg (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y ∈ YD a) (hs : 0 ≤ s) :
    0 ≤ hY a y s := by
  have hS : Subcrit a (Real.sqrt y) := ⟨ha, Real.sqrt_nonneg _, RoundRay.sqrt_lt_dc ha hy.2⟩
  have hL := hS.lker_nonneg (a_le_rayY ha hy hs)
  rw [lker_eq, Real.sq_sqrt hy0] at hL
  unfold hY DY
  positivity


/-- Every truncated integral bounded by the trace kernel admits a scale-free
bound after normalization by the full delay. -/
lemma trace_bound (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y < dc a ^ 2)
    {T C : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) {f : ℝ → ℝ}
    (hiF : IntervalIntegrable f volume 0 T)
    (hf : ∀ s ∈ Ioc (0 : ℝ) T, |f s| ≤ (kY a y s + y * hY a y s) * C) :
    |(∫ s in (0:ℝ)..T, f s) / (2 * LY a y)| ≤ C := by
  have hYd := SkyTransport.YD_of_sub ha hy0 hy
  have hS : Subcrit a (Real.sqrt y) := ⟨ha, Real.sqrt_nonneg _, RoundRay.sqrt_lt_dc ha hy⟩
  have he (s : ℝ) : kK a y s = kY a y s + (kY a y s + y * hY a y s) := by
    rw [kK, Kray_eq_Kker, Kker_eq_kY_hY hy0]
    rfl
  have hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ kK a y s := by
    intro s hs
    rw [he]
    have := kY_nonneg ha hYd hs
    have := hY_nonneg ha hy0 hYd hs
    positivity
  have hi : IntegrableOn (kK a y) (Ioi 0) := by
    refine ((integrableOn_kK_σ ha hy0 hy 2 two_pos).sub
      (integrableOn_kK_σ ha hy0 hy 1 one_pos)).congr_fun ?_ measurableSet_Ioi
    intro s hs
    simp only [Pi.sub_apply]
    ring
  have hiC : IntegrableOn (fun s => kK a y s * C) (Ioi 0) := hi.mul_const C
  have hsub : Ioc 0 T ⊆ Ioi 0 := fun _ hs => hs.1
  rw [LY_eq hy0, abs_div, abs_of_pos (mul_pos two_pos hS.Lker_pos),
    div_le_iff₀ (mul_pos two_pos hS.Lker_pos), intervalIntegral.integral_of_le ht,
    ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ s in Ioc (0 : ℝ) T, kK a y s * C := by
      apply (norm_integral_le_integral_norm _).trans
      refine setIntegral_mono_on (intervalIntegrable_iff_integrableOn_Ioc_of_le ht |>.mp hiF).norm
        (hiC.mono_set hsub) measurableSet_Ioc (fun s hs => ?_)
      rw [Real.norm_eq_abs, he]
      exact (hf s hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (kY_nonneg ha hYd hs.1.le)) hc)
    _ ≤ ∫ s in Ioi (0 : ℝ), kK a y s * C := by
      refine setIntegral_mono_set hiC ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (hn _ (le_of_lt hs)) hc
    _ = _ := by rw [integral_mul_const, ← Bmom_eq ha hy0 hy, Bmom, mul_comm C]

end

end NullPenrose.ShearedFit
