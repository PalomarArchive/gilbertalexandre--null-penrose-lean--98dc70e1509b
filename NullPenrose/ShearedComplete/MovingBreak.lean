module

public import NullPenrose.ShearedComplete.AngularMomentum

/-!
# Angular integration by parts across a moving break

If an inner correction `F(s,x)` vanishes at `s=T(x)`, the integral up to the break has
angular derivative `∫₀ᵀ Dₓ F(s,x) ds`. The extra interval from moving the upper limit has
length `O(|δx|)` and mean value tending to zero. We apply Stokes to this integrated field.
In particular there is no continuity assumption on the divergence through the moving graph.
-/

@[expose] public section

namespace NullPenrose.Characteristic.Momentum

noncomputable section

open Real MeasureTheory Set Filter Topology Asymptotics
open NullPenrose.SphereCalculus NullPenrose.SkyTransport
open NullPenrose.ShearedSkyTransport (divZS)

section Integrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set V3} {F : ℝ → V3 → E} {T : V3 → ℝ} {x : V3}

/-- Continuity up to a moving upper limit, locally in the spatial variables. -/
lemma continuousOn_primitive
    (hF : ContinuousOn (fun p : V3 × ℝ => F p.2 p.1) (U ×ˢ univ))
    (hT : ContinuousOn T U) (a : ℝ) :
    ContinuousOn (fun x => ∫ s in a..T x, F s x) U := by
  rw [continuousOn_iff_continuous_domRestrict] at hT ⊢
  have hf : Continuous (Function.uncurry fun y : U => fun s : ℝ => F s y.val) :=
    hF.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, trivial⟩)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf hT

omit [NormedSpace ℝ E] in
lemma continuous_slice
    (hF : ContinuousOn (fun p : V3 × ℝ => F p.2 p.1) (U ×ˢ univ)) (hx : x ∈ U) :
    Continuous fun s => F s x :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hx, trivial⟩)

/-- Differentiability of the contribution from the moving endpoint at a zero trace. -/
lemma endpoint_deriv [CompleteSpace E] (hx : U ∈ 𝓝 x)
    (hF : ContinuousOn (fun p : V3 × ℝ => F p.2 p.1) (U ×ˢ univ))
    (hT : ContDiff ℝ 1 T) (hz : F (T x) x = 0) :
    HasFDerivAt (fun y => ∫ s in T x..T y, F s y) (0 : V3 →L[ℝ] E) x := by
  let G (t : ℝ) (y : V3) := F (T x + (T y - T x) * t) y
  let m (y : V3) := ∫ t in (0:ℝ)..1, G t y
  have hg : ContinuousOn (fun p : V3 × ℝ => G p.2 p.1) (U ×ˢ univ) :=
    hF.comp (continuous_fst.prodMk (continuous_const.add
      (((hT.continuous.comp continuous_fst).sub continuous_const).mul
        continuous_snd))).continuousOn (fun _ h => ⟨h.1, trivial⟩)
  have hm : ContinuousAt m x :=
    (continuousOn_primitive hg continuousOn_const 0).continuousAt hx
  have hm0 : m x = 0 := by simp [m, G, hz]
  have he : ∀ y, (T y - T x) • m y = ∫ s in T x..T y, F s y := by
    intro y
    simpa [m, G] using intervalIntegral.smul_integral_comp_add_mul
      (a := 0) (b := 1) (fun s => F s y) (T y - T x) (T x)
  have hl : m =o[𝓝 x] fun _ => (1:ℝ) :=
    (isLittleO_const_iff one_ne_zero).mpr (hm0 ▸ hm.tendsto)
  have hs := (hT.differentiable one_ne_zero x).isBigO_sub.norm_right.smul_isLittleO hl
  apply HasFDerivAt.of_isLittleO
  simpa only [he, smul_eq_mul, mul_one, isLittleO_norm_right, intervalIntegral.integral_same,
    zero_apply, sub_zero] using hs

/-- Joint continuity in the radial parameter and one continuous angular derivative. -/
structure Regular (U : Set V3) (F : ℝ → V3 → E) : Prop where
  continuous : ContinuousOn (fun p : V3 × ℝ => F p.2 p.1) (U ×ˢ univ)
  diff : ∀ s, ∀ x ∈ U, DifferentiableAt ℝ (F s) x
  derivative : ContinuousOn (fun p : V3 × ℝ => fderiv ℝ (F p.2) p.1) (U ×ˢ univ)

namespace Regular

variable (hF : Regular U F)
include hF

lemma slice (hx : x ∈ U) : Continuous fun s => F s x :=
  continuous_slice hF.continuous hx

lemma dslice (hx : x ∈ U) : Continuous fun s => fderiv ℝ (F s) x :=
  continuous_slice (F := fun t y => fderiv ℝ (F t) y) hF.derivative hx

lemma fixed_deriv (hx : U ∈ 𝓝 x) {t : ℝ} (ht : 0 ≤ t) :
    HasFDerivAt (fun y => ∫ s in (0:ℝ)..t, F s y) (∫ s in (0:ℝ)..t, fderiv ℝ (F s) x) x := by
  simp only [intervalIntegral.integral_of_le ht]
  refine hasFDerivAt_integral_of_continuousOn_fderiv (F := fun y s => F s y) hx
    isCompact_Icc measurableSet_Ioc (measure_Ioc_lt_top.ne) Ioc_subset_Icc_self
    (hF.continuous.mono (prod_mono_right (subset_univ _))) ?_
    (hF.derivative.mono (prod_mono_right (subset_univ _)))
  exact fun s _ y hy => (hF.diff s y hy).differentiableWithinAt

/-- The angular derivative commutes with the integral up to the graph. -/
theorem moving_deriv [CompleteSpace E] (hx : U ∈ 𝓝 x) (hT : ContDiff ℝ 1 T)
    (ht : 0 ≤ T x) (hz : F (T x) x = 0) :
    HasFDerivAt (fun y => ∫ s in (0:ℝ)..T y, F s y)
      (∫ s in (0:ℝ)..T x, fderiv ℝ (F s) x) x := by
  have h := (hF.fixed_deriv hx ht).add (endpoint_deriv hx hF.continuous hT hz)
  rw [add_zero] at h
  refine h.congr_of_eventuallyEq (eventually_of_mem hx fun y hy => ?_)
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((hF.slice hy).intervalIntegrable _ _) ((hF.slice hy).intervalIntegrable _ _)).symm

end Regular

end Integrals


/-! ## Sphere integration by parts for a moving break -/

def dotCLM (v : V3) : V3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x ⬝ᵥ v
    map_add' := fun _ _ => add_dotProduct _ _ _
    map_smul' := fun _ _ => smul_dotProduct _ _ _
  }

lemma integral_dot {G : ℝ → V3} {p q : ℝ} (hG : IntervalIntegrable G volume p q) (v : V3) :
    (∫ s in p..q, G s) ⬝ᵥ v = ∫ s in p..q, G s ⬝ᵥ v :=
  ((dotCLM v).intervalIntegral_comp_comm hG).symm

lemma integral_div {D : ℝ → Endo} (hD : Continuous D) (p q : ℝ) (v w : V3) :
    ((∫ s in p..q, D s) v ⬝ᵥ v + (∫ s in p..q, D s) w ⬝ᵥ w) =
      ∫ s in p..q, (D s v ⬝ᵥ v + D s w ⬝ᵥ w) := by
  have hc (u : V3) : Continuous fun s => D s u := hD.clm_apply continuous_const
  have hd (u : V3) : Continuous fun s => D s u ⬝ᵥ u := (hc u).dotProduct continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable _ _),
    ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable _ _),
    integral_dot ((hc v).intervalIntegrable _ _), integral_dot ((hc w).intervalIntegrable _ _),
    intervalIntegral.integral_add ((hd v).intervalIntegrable _ _) ((hd w).intervalIntegrable _ _)]

/-- Mean zero and integrability for `ω ↦ ∫₀^{T(ω)} div_S F(s,ω) ds`. -/
theorem moving_stokes {F : ℝ → V3 → V3} {U : Set V3} {T : V3 → ℝ}
    (hU : ∀ θ φ, U ∈ 𝓝 (nVec θ φ)) (hF : Regular U F) (hT : ContDiff ℝ 1 T)
    (hpos : ∀ θ φ, 0 ≤ T (nVec θ φ)) (hz : ∀ θ φ, F (T (nVec θ φ)) (nVec θ φ) = 0)
    (htan : ∀ s, 0 ≤ s → ∀ θ φ, s ≤ T (nVec θ φ) → F s (nVec θ φ) ⬝ᵥ nVec θ φ = 0) :
    Integrable (fun ω : ℝ × ℝ =>
      ∫ s in (0:ℝ)..T (nVec ω.1 ω.2), divZS F s ω) skyProb ∧
    (∫ ω : ℝ × ℝ, (∫ s in (0:ℝ)..T (nVec ω.1 ω.2), divZS F s ω) ∂skyProb) = 0 := by
  let A (x : V3) := ∫ s in (0:ℝ)..T x, F s x
  let D (x : V3) := ∫ s in (0:ℝ)..T x, fderiv ℝ (F s) x
  let H (θ φ : ℝ) := D (nVec θ φ)
  have hd : ∀ θ φ, HasFDerivAt A (H θ φ) (nVec θ φ) := fun θ φ =>
    hF.moving_deriv (hU θ φ) hT (hpos θ φ) (hz θ φ)
  have ht : ∀ θ φ, A (nVec θ φ) ⬝ᵥ nVec θ φ = 0 := by
    intro θ φ
    have hc := hF.slice (mem_of_mem_nhds (hU θ φ))
    unfold A
    rw [integral_dot (hc.intervalIntegrable _ _), intervalIntegral.integral_of_le (hpos θ φ)]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => htan s hs.1.le θ φ hs.2)]
    simp
  have hD : ContinuousOn D U :=
    continuousOn_primitive (F := fun t x => fderiv ℝ (F t) x) hF.derivative
      hT.continuous.continuousOn 0
  have hH : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
    hD.comp_continuous continuous_nVec (fun p => mem_of_mem_nhds (hU p.1 p.2))
  have he : (fun ω : ℝ × ℝ => ∫ s in (0:ℝ)..T (nVec ω.1 ω.2), divZS F s ω) =
      fun ω => divD H ω.1 ω.2 := by
    funext ω
    exact (integral_div (hF.dslice (mem_of_mem_nhds (hU ω.1 ω.2))) 0 _
      (eθ ω.1 ω.2) (eφ ω.1 ω.2)).symm
  rw [he]
  have htθ := hH.clm_apply continuous_eθ
  have htφ := hH.clm_apply continuous_eφ
  exact ⟨integrable_skyProb (((htθ.dotProduct continuous_eθ).add
    (htφ.dotProduct continuous_eφ)).continuousOn),
    integral_divD_skyProb hd htθ htφ ht⟩


/-! ## Regularity of the fields in the angular pairing -/

open NullPenrose.Schwarzschild NullPenrose.RayFamily

lemma Regular.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set V3} {F : ℝ → V3 → E} (h : Regular U F) (hv : V ⊆ U) :
    Regular V F :=
  ⟨h.continuous.mono (prod_mono_left hv), fun s x hx => h.diff s x (hv hx),
    h.derivative.mono (prod_mono_left hv)⟩

lemma Regular.apply {U : Set V3} {D : ℝ → V3 → Endo} {F : ℝ → V3 → V3}
    (hd : Regular U D) (hf : Regular U F) :
    Regular U (fun s x => D s x (F s x)) where
  continuous := hd.continuous.clm_apply hf.continuous
  diff s x hx := (hd.diff s x hx).clm_apply (hf.diff s x hx)
  derivative := by
    refine continuousOn_clm_apply.mpr (fun v => ?_)
    refine ((hd.continuous.clm_apply (hf.derivative.clm_apply (continuousOn_const (c := v)))).add
      ((hd.derivative.clm_apply (continuousOn_const (c := v))).clm_apply hf.continuous)).congr ?_
    intro p hp
    exact congrArg (fun M : Endo => M v) (fderiv_clm_apply (hd.diff p.2 _ hp.1)
      (hf.diff p.2 _ hp.1))

lemma Regular.weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set V3} {D : ℝ → V3 → E} {T : V3 → ℝ}
    (hd : Regular U D) (hT : ContDiff ℝ 1 T) :
    Regular U (fun s x => (T x - s) • D s x) where
  continuous := ((hT.continuous.comp continuous_fst).sub continuous_snd).continuousOn.smul
    hd.continuous
  diff s x hx := ((hT.differentiable one_ne_zero x).sub_const s).smul (hd.diff s x hx)
  derivative := by
    refine continuousOn_clm_apply.mpr (fun v => ?_)
    have hc : Continuous fun p : V3 × ℝ => T p.1 - p.2 :=
      (hT.continuous.comp continuous_fst).sub continuous_snd
    have hf : Continuous fun p : V3 × ℝ => fderiv ℝ T p.1 v :=
      ((hT.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const
    refine ((hc.continuousOn.smul (hd.derivative.clm_apply (continuousOn_const (c := v)))).add
      (hf.continuousOn.smul hd.continuous)).congr ?_
    intro p hp
    have h := ((hT.differentiable one_ne_zero p.1).hasFDerivAt.sub_const p.2).smul
      (hd.diff p.2 p.1 hp.1).hasFDerivAt
    exact congrArg (fun M : V3 →L[ℝ] E => M v) h.fderiv

/-- A neighborhood where the impact parameter is subcritical. -/
def subcritical (a : ℝ) (b : V3 → V3) : Set V3 := {x | b x ⬝ᵥ b x ∈ YD a}

lemma subcritical_nhds {a : ℝ} {b : V3 → V3} {x : V3} (hb : Continuous b)
    (h : b x ⬝ᵥ b x ∈ YD a) : subcritical a b ∈ 𝓝 x :=
  (hb.dotProduct hb).continuousAt.preimage_mem_nhds ((isOpen_YD a).mem_nhds h)

/-- Clamp the radial parameter at zero only to work on an open product. -/
lemma regular_test {a : ℝ} {b : V3 → V3} (ha : 0 < a) (hb : ContDiff ℝ 1 b) :
    Regular (subcritical a b) (fun s => test a b (max s 0)) := by
  have hmap : MapsTo (fun p : V3 × ℝ => (b p.1 ⬝ᵥ b p.1, p.2))
      (subcritical a b ×ˢ univ) (YD a ×ˢ univ) := fun _ h => ⟨h.1, trivial⟩
  have hcont := ((hb.continuous.dotProduct hb.continuous).comp continuous_fst).prodMk
    (continuous_snd : Continuous (@Prod.snd V3 ℝ))
  have hk := (continuousOn_kapC ha).comp hcont.continuousOn hmap
  have hk' := (continuousOn_kap'C ha).comp hcont.continuousOn hmap
  have hb' := hb.continuous.comp (continuous_fst : Continuous (@Prod.fst V3 ℝ))
  refine ⟨hk.smul hb'.continuousOn, fun s _ hx => dtest ha hb (le_max_right _ _) hx, ?_⟩
  refine continuousOn_clm_apply.mpr (fun v => ?_)
  have hd : Continuous fun p : V3 × ℝ => fderiv ℝ b p.1 v :=
    ((hb.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const
  refine ((hk.smul hd.continuousOn).add
    ((hk'.mul (((continuous_const (y := (2 : ℝ))).mul (hd.dotProduct hb')).continuousOn)).smul
      hb'.continuousOn)).congr ?_
  intro p hp
  exact dtest_apply ha hb (le_max_right p.2 0) hp.1 v

end

end NullPenrose.Characteristic.Momentum
