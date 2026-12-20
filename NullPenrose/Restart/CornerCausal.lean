module

public import NullPenrose.Restart.CornerBarrier
public import NullPenrose.Restart.CornerCrossing

/-!
# Causal speed estimates from a smooth Lorentzian metric on a null axis
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff


namespace Barrier

open Transverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A quadratic form on a collar in the full component gauge of the
initial null leg. The affine coordinates are u and v. -/
structure Axis (G : Tube E → Tube E → ℝ) (K : Set (ℝ × E)) : Prop where
  compact : IsCompact K
  regular : ContDiff ℝ 1 G.uncurry
  quadratic : ∀ p w (r : ℝ), G p (r • w) = r^2 * G p w
  shape : ∀ z ∈ K, ∀ a b y, G (0,z) (a,b,y) = -2*a*b + G (0,z) (0,0,y)
  spacelike : ∀ z ∈ K, ∀ y ≠ 0, 0 < G (0,z) (0,0,y)

namespace Axis

variable {G : Tube E → Tube E → ℝ} {K : Set (ℝ × E)} (A : Axis G K)
include A

omit [FiniteDimensional ℝ E] in
theorem zero (p : Tube E) : G p 0 = 0 := by
  simpa using A.quadratic p 0 0

theorem coercive :
    ∃ m > 0, ∀ z ∈ K, ∀ y : E, m * ‖y‖^2 ≤ G (0,z) (0,0,y) := by
  have hc : Continuous (fun z : (ℝ × E) × E => G (0,z.1) (0,0,z.2)) :=
    A.regular.continuous.comp (show Continuous
      (fun z : (ℝ × E) × E => (((0:ℝ),z.1),((0:ℝ),(0:ℝ),z.2))) by fun_prop)
  have hk := A.compact.prod (isCompact_sphere (0:E) 1)
  have hh (p : (ℝ × E) × E) (hp : p ∈ K ×ˢ Metric.sphere 0 1) :
      0 < G (0,p.1) (0,0,p.2) := by
    apply A.spacelike _ hp.1
    have ht := hp.2
    intro h
    simp [h] at ht
  obtain ⟨m,hm,hb⟩ := hk.exists_forall_le' hc.continuousOn hh
  refine ⟨m,hm,fun z hz y => ?_⟩
  by_cases hy : y = 0
  · subst y
    change m * ‖(0:E)‖^2 ≤ G _ 0
    simp [A.zero]
  have hp := norm_pos_iff.mpr hy
  have h : m ≤ G (0,z) (‖y‖⁻¹ • (0,0,y)) := by
    simpa [Prod.smul_mk] using hb (z,‖y‖⁻¹ • y)
      ⟨hz,by simp [norm_smul,hp.ne']⟩
  rw [A.quadratic,inv_pow,inv_mul_eq_div] at h
  exact (le_div_iff₀ (pow_pos hp 2)).mp h


theorem variation :
    ∃ C > 0, ∀ z ∈ K, ∀ u ∈ Icc (-1:ℝ) 1, ∀ w : Tube E,
      |G (u,z) w - G (0,z) w| ≤ C * |u| * ‖w‖^2 := by
  have hc := (isCompact_Icc (a := (-1:ℝ)) (b := (1:ℝ))).prod A.compact
  obtain ⟨B,hB⟩ := (hc.prod (isCompact_sphere (0 : Tube E) 1)).exists_bound_of_continuousOn
    (A.regular.continuous_fderiv (by norm_num)).continuousOn
  let C := max B 1
  have hp : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have ht (z : ℝ × E) (hz : z ∈ K) (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1)
      (w : Tube E) (hw : ‖w‖ = 1) : |G (u,z) w - G (0,z) w| ≤ C * |u| := by
    let S := (Icc (-1:ℝ) 1 ×ˢ ({z} : Set (ℝ × E))) ×ˢ ({w} : Set (Tube E))
    have hS : Convex ℝ S :=
      ((convex_Icc _ _).prod (convex_singleton _)).prod (convex_singleton _)
    have he (p) (hp : p ∈ S) : ‖fderiv ℝ G.uncurry p‖ ≤ C := by
      have h₁ : p.1.2 = z := hp.1.2
      have h₂ : p.2 = w := hp.2
      exact (hB p ⟨⟨hp.1.1,h₁.symm ▸ hz⟩,by simp [h₂,hw]⟩).trans (le_max_left _ _)
    have hr := hS.norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => A.regular.differentiable (by simp) _) he
      (x := ((0,z),w)) (y := ((u,z),w))
      ⟨⟨by constructor <;> norm_num,rfl⟩,rfl⟩ ⟨⟨hu,rfl⟩,rfl⟩
    simpa [Prod.norm_def,Prod.mk_sub_mk,Real.norm_eq_abs] using hr
  refine ⟨C,hp,fun z hz u hu w => ?_⟩
  by_cases hw : w = 0
  · simp [hw,A.zero]
  have hr := norm_pos_iff.mpr hw
  have hd := ht z hz u hu (‖w‖⁻¹ • w) (by simp [norm_smul,hr.ne'])
  rw [A.quadratic,A.quadratic,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),
    inv_pow,inv_mul_eq_div] at hd
  exact (div_le_iff₀ (pow_pos hr 2)).mp hd


omit A [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem velocity_bound (a b : ℝ) (y : E) :
    ‖(a,b,y)‖^2 ≤ a^2+b^2+‖y‖^2 := by
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  have h₁ := sq_nonneg a
  have h₂ := sq_nonneg b
  have h₃ := sq_nonneg ‖y‖
  rcases max_choice |a| (max |b| ‖y‖) with h|h
  · rw [h,sq_abs]; linarith
  rw [h]
  rcases max_choice |b| ‖y‖ with hh|hh
  · rw [hh,sq_abs]; linarith
  rw [hh]
  linarith

/-- A compact leg admits a common causal speed estimate in a whole
collar, with both constants independent of the direction and generator. -/
theorem bound :
    ∃ C > 0, ∃ δ > 0, ∀ z ∈ K, ∀ u : ℝ, |u| < δ →
      ∀ a b y, a + b = 1 → G (u,z) (a,b,y) ≤ 0 → -C * |u| ≤ a := by
  obtain ⟨m,hm,hq⟩ := A.coercive
  obtain ⟨C,hC,hv⟩ := A.variation
  let δ := min 1 (min m (1/2) / C)
  refine ⟨C,hC,δ,by dsimp [δ]; positivity,?_⟩
  intro z hz u hu a b y ht hg
  have he := lt_min_iff.mp hu
  have hl := (lt_div_iff₀' hC).mp he.2
  have hw := hv z hz u (abs_lt.mp he.1 |>.imp le_of_lt le_of_lt) (a,b,y)
  rw [A.shape z hz] at hw
  have hp : 0 ≤ C*|u| := by positivity
  rw [neg_mul]
  apply speed ht (sq_nonneg ‖y‖) hp (lt_min_iff.mp hl).1.le (lt_min_iff.mp hl).2.le
  exact le_trans (by linarith only [neg_le_abs (G (u,z) (a,b,y) -
    (-2*a*b+G (0,z) (0,0,y))),hw,hg,hq z hz y])
    (mul_le_mul_of_nonneg_left (velocity_bound a b y) hp)


end Axis

def exchange (p : Tube E) : Tube E := (p.2.1,p.1,p.2.2)

def reversed (G : Tube E → Tube E → ℝ) (p w : Tube E) := G (exchange p) (exchange w)

/-- Causal curves parametrized by T = u+v in the slab. -/
structure Causal (G : Tube E → Tube E → ℝ) (K L : Set (ℝ × E)) (a b : ℝ)
    (γ : ℝ → Tube E) : Prop where
  time : ∀ t ∈ Icc a b, (γ t).1 + (γ t).2.1 = t
  first : ∀ t ∈ Icc a b, (γ t).2 ∈ K
  second : ∀ t ∈ Icc a b, ((γ t).1,(γ t).2.2) ∈ L
  continuous : ContinuousOn γ (Icc a b)
  smooth : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t
  causal : ∀ t ∈ Ioo a b, G (γ t) (deriv γ t) ≤ 0

namespace Causal

variable {G : Tube E → Tube E → ℝ} {K L : Set (ℝ × E)} {a b : ℝ}
  {γ : ℝ → Tube E} (h : Causal G K L a b γ)
include h

omit [FiniteDimensional ℝ E] in
theorem tangent {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun x => (γ x).1) (deriv γ t).1 t ∧
    HasDerivAt (fun x => (γ x).2.1) (deriv γ t).2.1 t ∧
    (deriv γ t).1 + (deriv γ t).2.1 = 1 := by
  have hd := (h.smooth t ht).hasDerivAt
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × E)).hasFDerivAt.comp_hasDerivAt _ hd
  have h₂ := ((ContinuousLinearMap.fst ℝ ℝ E).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))).hasFDerivAt.comp_hasDerivAt _ hd
  refine ⟨h₁,h₂,(h₁.fun_add h₂).unique ?_⟩
  apply (hasDerivAt_id' t).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact h.time x (Ioo_subset_Icc_self hx)

end Causal

theorem causal_paths {G : Tube E → Tube E → ℝ} {K L : Set (ℝ × E)}
    (hu : Axis G K) (hv : Axis (reversed G) L) :
    ∃ C > 0, ∃ δ > 0, ∀ a b γ, Causal G K L a b γ →
      ∃ P : Path C δ a b, P.u = (fun t => (γ t).1) ∧ P.v = (fun t => (γ t).2.1) := by
  obtain ⟨A,hA,r,hr,h₁⟩ := hu.bound
  obtain ⟨B,hB,s,hs,h₂⟩ := hv.bound
  refine ⟨max A B,by positivity,min r s,by positivity,?_⟩
  intro a b γ h
  refine ⟨⟨_,_,by positivity,by positivity,h.time,h.continuous.fst,h.continuous.snd.fst,
    fun t ht => (h.tangent ht).1.differentiableAt,
    fun t ht => (h.tangent ht).2.1.differentiableAt,?_,?_⟩,rfl,rfl⟩
  · intro t ht hlt
    have hw := h₁ _ (h.first t (Ioo_subset_Icc_self ht)) _ (lt_min_iff.mp hlt).1 _ _
      (deriv γ t).2.2 (h.tangent ht).2.2 (h.causal t ht)
    rw [(h.tangent ht).1.deriv]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left A B)) (abs_nonneg _)).trans hw
  · intro t ht hlt
    have hw := h₂ _ (h.second t (Ioo_subset_Icc_self ht)) _ (lt_min_iff.mp hlt).2 _ _
      (deriv γ t).2.2 ((add_comm _ _).trans (h.tangent ht).2.2) (h.causal t ht)
    rw [(h.tangent ht).2.1.deriv]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right A B)) (abs_nonneg _)).trans hw

end Barrier

end

end NullPenrose.Characteristic.Goursat
