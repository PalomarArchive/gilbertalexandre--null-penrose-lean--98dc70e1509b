module

public import NullPenrose.ShearedComplete.Rigidity

/-!
# Equality for a sheared coframe fitted at zero impact

The positive potential in the Picone bulk forces the complex-linear primitive
to vanish. The remaining Dirichlet square and the antilinear moment then force
the second primitive to vanish. Both columns obey a scalar transport equation
whose terminal value is fixed by the round tail. This argument uses no
regularity in the sky variable and concludes almost everywhere in that variable.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.GeneralCoframeReduction

open MeasureTheory Set Filter Topology
open NullPenrose.Picone NullPenrose.PerRayDerivations NullPenrose.SphereCalculus
open NullPenrose.Matrix2x2 NullPenrose.CoframeTransport

namespace ShearRay

variable (X : ShearRay) {a : ℝ}

/-- Convergence of the nonnegative Picone remainder, including the singular endpoint. -/
theorem integrableOn_bulkNM (ha : 0 < a) : IntegrableOn (X.bulkNM a) (Ioi 0) :=
  ((X.picone_core ha).1.sub (X.integrableOn_PJ ha)).congr_fun (fun s hs => by
    simp only [Pi.sub_apply]; rw [X.bulkJ_eq ha hs]; ring) measurableSet_Ioi

private lemma vanishing_potential (ha : 0 < a) {s : ℝ} (hs : 0 < s)
    (h : X.bulkNM a s = 0) : X.qα a s = 0 := by
  have hF := F_R0_pos ha hs
  have hF' : 0 < F1 a 0 (R0 a) s := by rw [F1_R0]; positivity
  by_contra hn
  have hy : X.Yc a s ≠ 0 := by
    unfold Yc vhat
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (X.ϖ_pos hs.le)).ne') (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) hn)
  have hp := Complex.normSq_pos.mpr hy
  refine (ne_of_gt ?_) h
  unfold bulkNM bulk
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (div_nonneg (sq_nonneg _) hF.le) (Complex.normSq_nonneg _))
    (mul_pos (div_pos hp hF) (by positivity))

/-- The non-matter Picone term vanishes only when the normalized primitive vanishes. -/
theorem qα_zero_of_PicBulk (ha : 0 < a) (h : X.PicBulk a = 0) :
    ∀ s, 0 < s → X.qα a s = 0 := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] X.bulkNM a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact X.bulkNM_nonneg ha hs
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (X.integrableOn_bulkNM ha)).mp h
  have hq : X.qα a =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ => 0 := by
    filter_upwards [he, ae_restrict_mem measurableSet_Ioi] with s heq hs
    exact X.vanishing_potential ha hs heq
  have hc : ContinuousOn (X.qα a) (Ioi 0) := fun _ hs =>
    (X.hasDerivAt_qα ha hs).continuousAt.continuousWithinAt
  exact fun _ hs => Measure.eqOn_open_of_ae_eq hq isOpen_Ioi hc continuousOn_const hs

private lemma flux_zero (ha : 0 < a) (hq : ∀ s, 0 < s → X.qα a s = 0) :
    ∀ s, 0 < s → X.Ψα a s = 0 := by
  intro s hs
  have hd : HasDerivAt (X.qα a) 0 s := by
    refine (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact hq t ht
  have hk : (κ a s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold κ; positivity)
  exact (mul_eq_zero.mp (neg_eq_zero.mp ((X.hasDerivAt_qα ha hs).unique hd))).resolve_left hk

private lemma second_flux_zero (ha : 0 < a)
    (hq : ∀ s, 0 < s → X.qα a s = 0) (hβ : X.Tβ a = 0)
    (hZ : (X.dir a ha).QzMu = 0) :
    EqOn (X.Ψβ a) (fun _ => 0) (Ioo 0 X.T) := by
  have hm : ∀ s, 0 < s → X.wm a s = 0 := fun s hs => by
    simp [wm, hq s hs, X.flux_zero ha hq s hs]
  have hz : (X.dir a ha).Qz = 0 := by
    rw [← hZ, RayDirichlet.Qz, RayDirichlet.QzMu]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [show (X.dir a ha).wm s = 0 from hm s hs, sub_zero]
  rw [X.dir_Qz ha, hβ, map_zero, mul_zero, sub_zero] at hz
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] X.QB a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (κ_nonneg ha (le_of_lt hs)) (Complex.normSq_nonneg _)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (X.integrableOn_QB ha)).mp hz
  have he' : X.Ψβ a =ᵐ[volume.restrict (Ioo 0 X.T)] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self he,
      ae_restrict_mem measurableSet_Ioo] with s heq hs
    have hk : 0 < κ a s := by have := hs.1; unfold κ; positivity
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hk.ne')
  exact Measure.eqOn_open_of_ae_eq he' isOpen_Ioo
    (X.continuousOn_Ψβ.mono Ioo_subset_Icc_self) continuousOn_const

private lemma from_terminal {T : ℝ} {x x₁ : ℝ → ℂ} (ha : 0 < a) (hT : 0 < T)
    (hc : ContinuousOn x (Icc 0 T)) (hc₁ : ContinuousOn x₁ (Icc 0 T))
    (hd : ∀ s ∈ Ico 0 T, HasDerivAt x (x₁ s) s)
    (hΨ : EqOn (Ψf a x x₁) (fun _ => 0) (Ioo 0 T)) :
    ∀ s ∈ Icc 0 T, x s / ((s + a : ℝ) : ℂ) = x T / ((T + a : ℝ) : ℂ) := by
  have hΨc : ContinuousOn (Ψf a x x₁) (Icc 0 T) :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.add continuousOn_const)).mul
      hc₁).sub hc
  have he := hΨ.of_subset_closure hΨc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])
  have hden : ∀ s ∈ Icc 0 T, ((s + a : ℝ) : ℂ) ≠ 0 :=
    fun _ hs => Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos hs.1 ha).ne'
  have hq : ContinuousOn (fun s => x s / ((s + a : ℝ) : ℂ)) (Icc 0 T) :=
    hc.div (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.add continuousOn_const)) hden
  have hconst := constant_of_has_deriv_right_zero hq (fun s hs => by
    have hs' := Ico_subset_Icc_self hs
    have h := (hd s hs).div (hasDerivAt_tail_lin a s) (hden s hs')
    have hh : ((s + a : ℝ) : ℂ) * x₁ s - x s = 0 := he hs'
    rw [mul_one, mul_comm (x₁ s), hh, zero_div] at h
    exact h.hasDerivWithinAt)
  exact fun s hs => (hconst s hs).trans (hconst T ⟨hT.le, le_rfl⟩).symm

/-- Equality determines the two coframe components, including the left endpoint
and the break. The twist equation then excludes null matter on the entire ray. -/
theorem rigid_of_zero_squares (ha : 0 < a) (hP : X.PicBulk a = 0)
    (hZ : (X.dir a ha).QzMu = 0) (hβ : X.Tβ a = 0) :
    X.u = a ∧ ∀ s, 0 ≤ s → X.α s = ((s + a : ℝ) : ℂ) ∧ X.β s = 0 ∧ X.j s = 0 := by
  have hq := X.qα_zero_of_PicBulk ha hP
  have hA := X.flux_zero ha hq
  have hB := X.second_flux_zero ha hq hβ hZ
  have hu : X.u = a := by
    have h := hA X.T X.hT
    rw [X.Ψα_tail le_rfl, Complex.ofReal_eq_zero, sub_eq_zero] at h
    exact h.symm
  have hα := from_terminal ha X.hT (X.continuousOn_α.mono Icc_subset_Ici_self)
    (X.hα₁c.mono Icc_subset_Ici_self) (fun t ht => X.hα t ht.1) (fun {t} ht => hA t ht.1)
  have hβ' := from_terminal ha X.hT X.hβc X.hβ₁c X.hβ hB
  have hj : EqOn X.j (fun _ => 0) (Ioo 0 X.T) := by
    intro s hs
    have hdz : HasDerivAt (X.Ψα a) 0 s :=
      (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun t ht => hA t ht)
    have hdz' : HasDerivAt (X.Ψβ a) 0 s :=
      (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun _ ht => hB ht)
    have hn := Complex.ofReal_ne_zero.mpr (add_pos hs.1 ha).ne'
    have ha₂ := (mul_eq_zero.mp
      ((X.hasDerivAt_Ψα_gen hs.1.le (X.hα₂ s hs)).unique hdz)).resolve_left hn
    have hb₂ := (mul_eq_zero.mp ((X.hasDerivAt_Ψβ_in hs).unique hdz')).resolve_left hn
    have ht := X.htwist s hs
    rw [ha₂, hb₂, mul_zero, mul_zero, sub_zero, eq_comm, Complex.ofReal_eq_zero,
      neg_eq_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_right (X.ρ_pos hs.1.le).ne'
  have hj' := hj.of_subset_closure X.hjc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo X.hT.ne])
  refine ⟨hu, fun s hs => ?_⟩
  rcases le_or_gt s X.T with h | h
  · have h₁ := hα s ⟨hs, h⟩
    have h₂ := hβ' s ⟨hs, h⟩
    have hn := Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos hs ha).ne'
    rw [X.hαtail X.T le_rfl, hu, div_self (Complex.ofReal_ne_zero.mpr
      (add_pos X.hT ha).ne'), div_eq_iff hn, one_mul] at h₁
    rw [X.hβtail X.T le_rfl, zero_div, div_eq_iff hn, zero_mul] at h₂
    exact ⟨h₁, h₂, hj' ⟨hs,h⟩⟩
  · exact ⟨by rw [X.hαtail s h.le, hu], X.hβtail s h.le, X.hjtail s h⟩

end ShearRay

namespace ShearCone

variable (C : ShearCone)

/-- For measurable sky data equality holds precisely on the round vacuum cone
up to null sets. In the radial variable the coframe is determined pointwise. -/
theorem equality_iff (hp : ∀ ω, 0 ≤ C.p0 ω) :
    C.Estar2 = C.aC ↔ C.a = C.aC ∧ C.ζ = 0 ∧
      ∀ᵐ ω ∂skyProb, C.p0 ω = 0 ∧ (C.ray ω).u = C.a ∧
        (∀ s, 0 ≤ s → (C.ray ω).α s = ((s + C.a : ℝ) : ℂ) ∧
          (C.ray ω).β s = 0 ∧ (C.ray ω).j s = 0) ∧
        ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), C.w ω s = 0 ∧ C.e ω s = 0 ∧ C.Jm ω s = 0 := by
  constructor
  · intro heq
    have hpB := fun ω => (C.ray ω).PicBulk_nonneg C.ha
    have hj := fun ω s (_ : 0 < s) => (C.ray ω).hj0 s
    have hG := C.toFittedCone.G_nonneg hpB hj
    obtain ⟨haC, hζ, hae⟩ := C.squaresHyp.rigidity_full hp C.Cm_nonneg hG C.squaresHyp.hL heq
    refine ⟨haC, hζ, ?_⟩
    filter_upwards [hae] with ω hω
    have hr : C.ri ω ^ 2 ≠ 0 := (pow_pos ((C.ray ω).r_pos le_rfl) 2).ne'
    have hp0 : C.p0 ω = 0 := (mul_eq_zero.mp hω.1).resolve_left hr
    have h₀ : (C.rayD ω).QzMu + (C.ray ω).PicBulk C.a + (C.rayD ω).MatSq = 0 := hω.2.2.1
    have h₁ := (C.rayD ω).QzMu_nonneg
    have h₂ := hpB ω
    have h₃ := (C.rayD ω).MatSq_nonneg (hj ω)
    have hb : minus (C.M ω) = 0 := hω.2.2.2.1
    rw [M, ShearRay.Mmat, minus_ofPM] at hb
    obtain ⟨hu, hf⟩ := (C.ray ω).rigid_of_zero_squares C.ha (by linarith)
      (show (C.rayD ω).QzMu = 0 by linarith) hb
    exact ⟨hp0, hu, hf, (C.Cm_eq_zero_iff ω).mp hω.2.1⟩
  · rintro ⟨haC, -, hae⟩
    rw [Estar2, ← haC, ← C.mean_u]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [hω.1, (C.Cm_eq_zero_iff ω).mpr hω.2.2.2, mul_zero, add_zero, add_zero]

end ShearCone

end NullPenrose.GeneralCoframeReduction
