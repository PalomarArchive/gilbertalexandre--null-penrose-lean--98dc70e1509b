module

public import NullPenrose.ShearedComplete.ProfileKernel

/-!
# Scale-independent estimates for the normalized graph moments

Both a trial impact and its angular variation can be divided by the impact
length before estimating the amplitudes. The zero-impact case uses zero
variations. The missing square of that length is precisely the factor in the
trace kernel, whose integral is twice the delay.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional



lemma unit_dilate {p q : Arg} (hx : p.1 ∈ S2) (hq : ‖q.1‖ ≤ 1)
    (hv : ‖q.2‖ ≤ Real.sqrt (impact p)) :
    ∃ r t : Arg, ‖r‖ ≤ 1 ∧ ‖t‖ ≤ 1 ∧
      dilate (Real.sqrt (impact p)) r = p ∧ dilate (Real.sqrt (impact p)) t = q := by
  have h1 := norm_le_one_of_dot hx
  let d := Real.sqrt (impact p)
  have h0 : 0 ≤ d := Real.sqrt_nonneg _
  by_cases hd : d = 0
  · have hp : p.2 = 0 := eq_zero_of_dot_self_le (Real.sqrt_eq_zero'.mp hd)
    have hq0 : q.2 = 0 := norm_le_zero_iff.mp (hv.trans hd.le)
    exact ⟨(p.1,0), (q.1,0), by simpa [Prod.norm_def] using h1,
      by simpa [Prod.norm_def] using hq, by simp [dilate, Prod.ext_iff, hp], by simp [dilate, Prod.ext_iff, hq0]⟩
  have hnp : p.2 ⬝ᵥ p.2 ≠ 0 := fun h => hd (by simp [d, impact, h])
  have h2 := norm_le_one_of_dot (nrm_dot_self hnp)
  have h3 : ‖d⁻¹ • q.2‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0, inv_mul_le_iff₀ (h0.lt_of_ne (Ne.symm hd)), mul_one]
    exact hv
  refine ⟨(p.1,nrm p.2), (q.1,d⁻¹ • q.2), ?_, ?_, ?_, ?_⟩
  · exact max_le h1 h2
  · exact max_le hq h3
  · change (p.1,d • d⁻¹ • p.2) = p
    rw [smul_inv_smul₀ hd]
  · change (q.1,d • d⁻¹ • q.2) = q
    rw [smul_inv_smul₀ hd]

variable {T : V3 → ℝ} {A : Arg → ℝ → ℝ}

lemma diff_fixed (hA : ContDiff ℝ 2 A.uncurry) (p : Arg) (s : ℝ) :
    HasFDerivAt (fun z => A z s)
      (fderiv ℝ A.uncurry (p,s) ∘L ContinuousLinearMap.inl ℝ Arg ℝ) p := by
  have h := (hA.differentiable (by norm_num) (p,s)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p s)
  exact h

lemma dilate_deriv (hA : ContDiff ℝ 2 A.uncurry) {d m : ℝ}
    (he : ∀ p s, A (dilate d p) s = m * A p s) (p q : Arg) (s : ℝ) :
    fderiv ℝ (fun z => A z s) (dilate d p) (dilate d q) =
      m * fderiv ℝ (fun z => A z s) p q := by
  have hl : HasDerivAt (fun t : ℝ => dilate d (p + t • q)) (dilate d q) 0 := by
    refine (line_deriv (dilate d p) (dilate d q)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [dilate, smul_add, smul_comm d t]
  have hu := (diff_fixed hA (dilate d p) s).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  have hv := (diff_fixed hA p s).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0:ℝ) (line_deriv p q) (by simp)
  exact hu.unique ((hv.const_mul m).congr_of_eventuallyEq (Eventually.of_forall fun t => he _ _))

def BoundedAmplitude (T : V3 → ℝ) (A : Arg → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ p : Arg, ‖p‖ ≤ 1 → ∀ s ∈ Icc 0 (T p.1), |A p s| ≤ C ∧
    ∀ q : Arg, ‖q‖ ≤ 1 → |fderiv ℝ (fun z => A z s) p q| ≤ C

lemma bounded_amplitude (hT : ContDiff ℝ 2 T) (hA : ContDiff ℝ 2 A.uncurry) :
    ∃ C : ℝ, 0 ≤ C ∧ BoundedAmplitude T A C := by
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : V3) 1).exists_bound_of_continuousOn
    hT.continuous.continuousOn
  have hk := (isCompact_closedBall (0 : Arg) 1).prod (isCompact_Icc (a := (0:ℝ)) (b := t))
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hA.continuous.continuousOn
  obtain ⟨N, hN⟩ := hk.exists_bound_of_continuousOn
    (hA.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max 0 (max M N), le_max_left _ _, fun p hp s hs => ?_⟩
  have hp1 : ‖p.1‖ ≤ 1 := (norm_fst_le p).trans hp
  have ht1 : T p.1 ≤ t := (le_abs_self _).trans (ht p.1 (by simpa using hp1))
  have hm : (p,s) ∈ Metric.closedBall (0 : Arg) 1 ×ˢ Icc (0:ℝ) t :=
    ⟨by simpa using hp, hs.1, hs.2.trans ht1⟩
  constructor
  · exact (hM _ hm).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro q hq
  rw [(diff_fixed hA p s).fderiv]
  change ‖fderiv ℝ A.uncurry (p,s) (q,0)‖ ≤ _
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right
    (norm_nonneg _) (by simpa [Prod.norm_def] using hq))).trans
    ((hN _ hm).trans ((le_max_right _ _).trans (le_max_right _ _)))



lemma BoundedAmplitude.mono {C C' : ℝ} (h : BoundedAmplitude T A C)
    (hc : C ≤ C') : BoundedAmplitude T A C' :=
  fun p hp s hs => ⟨(h p hp s hs).1.trans hc, fun q hq => ((h p hp s hs).2 q hq).trans hc⟩

namespace Profile

variable (P : Profile) {a y s C : ℝ} {p q : Arg}

lemma weights_bound {A B : ℝ} (ha : 0 < a) (hy0 : 0 ≤ y) (hy : y ∈ YD a)
    (hs : 0 ≤ s) (hA : |A| ≤ C) (hB : |B| ≤ C) :
    |kY a y s * A + hY a y s * (y * B)| ≤ (kY a y s + y * hY a y s) * C := by
  have hk := kY_nonneg ha hy hs
  have hh := hY_nonneg ha hy0 hy hs
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg hh, abs_of_nonneg hy0,
    add_mul, mul_comm y (hY a y s), mul_assoc (hY a y s)]
  exact add_le_add (mul_le_mul_of_nonneg_left hA hk)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hy0) hh)

lemma density_diff (a y : ℝ) (p q : Arg) (s : ℝ) :
    fderiv ℝ (fun z => P.density a y z s) p q =
      kY a y s * fderiv ℝ (fun z => P.A z s) p q +
      hY a y s * fderiv ℝ (fun z => P.B z s) p q := by
  have h1 := (diff_fixed P.hA p s).differentiableAt.hasFDerivAt.const_mul (kY a y s)
  have h2 := (diff_fixed P.hB p s).differentiableAt.hasFDerivAt.const_mul (hY a y s)
  exact congrArg (fun L : Arg →L[ℝ] ℝ => L q) (h1.add h2).fderiv

lemma density_bound (ha : 0 < a) (hp : p ∈ domain a) (hx : p.1 ∈ S2)
    (hA : BoundedAmplitude P.T P.A C) (hB : BoundedAmplitude P.T P.B C)
    (hq : ‖q.1‖ ≤ 1) (hv : ‖q.2‖ ≤ Real.sqrt (impact p)) (hs : s ∈ Icc 0 (P.T p.1)) :
    |P.density a (impact p) p s| ≤ (kY a (impact p) s + impact p * hY a (impact p) s) * C ∧
    |fderiv ℝ (fun z => P.density a (impact p) z s) p q| ≤
      (kY a (impact p) s + impact p * hY a (impact p) s) * C := by
  have hy : 0 ≤ impact p := dot_self_nonneg' _
  have hyd : impact p ∈ YD a := SkyTransport.YD_of_sub ha hy hp
  let d := Real.sqrt (impact p)
  have hsq : d ^ 2 = impact p := Real.sq_sqrt hy
  obtain ⟨r,t,hr,ht,hrp,htq⟩ := unit_dilate hx hq hv
  have hsr : s ∈ Icc 0 (P.T r.1) := by
    rw [← hrp] at hs
    exact hs
  have rA := hA r hr s hsr
  have rB := hB r hr s hsr
  have ha0 : P.A p s = P.A r s := (congrArg (fun z => P.A z s) hrp.symm).trans (P.A_deg _ _ _)
  have hb0 : P.B p s = impact p * P.B r s := by
    exact (congrArg (fun z => P.B z s) hrp.symm).trans ((P.B_deg _ _ _).trans (by rw [hsq]))
  have ha1 := dilate_deriv P.hA (d := d) (m := 1) (fun z u => by rw [P.A_deg, one_mul]) r t s
  have hb1 := dilate_deriv P.hB (P.B_deg d) r t s
  change dilate d r = p at hrp
  change dilate d t = q at htq
  rw [hrp,htq,one_mul] at ha1
  rw [hrp,htq,hsq] at hb1
  constructor
  · rw [density, ha0, hb0]
    exact weights_bound ha hy hyd hs.1 rA.1 rB.1
  · rw [P.density_diff, ha1, hb1]
    exact weights_bound ha hy hyd hs.1 (rA.2 t ht) (rB.2 t ht)

lemma kernel_of_bounds (hc : 0 ≤ C) (hA : BoundedAmplitude P.T P.A C)
    (hB : BoundedAmplitude P.T P.B C) : ∃ K : Kernel C, K.Q = P.correction := by
  refine ⟨⟨P.correction, P.continuous_correction, fun _ => P.smooth_correction, ?_, ?_⟩, rfl⟩
  · intro a ha p hp hx
    have h0 : 0 ≤ impact p := dot_self_nonneg' _
    have hi := P.density_slice (p := p) ha (SkyTransport.YD_of_sub ha h0 hp)
    exact trace_bound ha h0 hp (P.pos _).le hc (segment_integrable hi)
      fun s hs => (P.density_bound ha hp hx hA hB (q := 0) (by simp) (by simp)
        (Ioc_subset_Icc_self hs)).1
  · intro a ha p hp hx q ho hq hv
    rw [P.correction_angular ha hp ho]
    have h0 : 0 ≤ impact p := dot_self_nonneg' _
    have hi := P.density_slice (p := p) ha (SkyTransport.YD_of_sub ha h0 hp)
    have hd := segment_diff_integrable hi
    let L := ContinuousLinearMap.apply ℝ ℝ q
    exact trace_bound ha h0 hp (P.pos _).le hc
      ⟨L.integrable_comp hd.1, L.integrable_comp hd.2⟩
      fun s hs => (P.density_bound ha hp hx hA hB hq hv (Ioc_subset_Icc_self hs)).2

theorem kernel : ∃ C : ℝ, ∃ K : Kernel C, K.Q = P.correction := by
  obtain ⟨M, hm, hA⟩ := bounded_amplitude P.hT P.hA
  obtain ⟨N, -, hB⟩ := bounded_amplitude P.hT P.hB
  exact ⟨max M N, P.kernel_of_bounds (hm.trans (le_max_left _ _))
    (hA.mono (le_max_left _ _)) (hB.mono (le_max_right _ _))⟩

theorem fit (R I : Profile) {u : V3 → ℝ} (hu : ContDiff ℝ 2 u)
    (hp : ∀ x : V3, x ⬝ᵥ x = 1 → 0 < u x) :
    Nonempty (Solution u R.correction I.correction) := by
  obtain ⟨_, K, hk⟩ := R.kernel
  obtain ⟨_, L, hl⟩ := I.kernel
  rw [← hk, ← hl]
  exact exists_solution hu hp K L

end Profile

end

end NullPenrose.ShearedFit
