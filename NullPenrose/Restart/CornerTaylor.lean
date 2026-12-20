module

public import Mathlib

/-!
# Compressing a Taylor coefficient in the transverse coordinate
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff


namespace Transverse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Stretch only the transverse coordinate. -/
def dilation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) :
    ℝ × E →L[ℝ] ℝ × E :=
  (r • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

theorem norm_dilation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}
    (hr : 1 ≤ r) : ‖dilation E r‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hr)
  intro z
  change ‖(r*z.1,z.2)‖ ≤ r * ‖z‖
  rw [Prod.norm_def,norm_mul,norm_of_nonneg (zero_le_one.trans hr)]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le z) (zero_le_one.trans hr))
    ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg z) hr))

def cutoff : ContDiffBump (0:ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

/-- The normalization makes the m-th derivative at zero equal to f. -/
def seed (m : ℕ) (f : E → F) (z : ℝ × E) :=
  (cutoff z.1 * z.1 ^ m) • ((m.factorial:ℝ)⁻¹ • f z.2)

def term (m : ℕ) (f : E → F) (r : ℝ) :=
  (r ^ m)⁻¹ • (seed m f ∘ dilation E r)

theorem seed_smooth (m : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (seed m f) :=
  ((cutoff.contDiff.comp contDiff_fst).mul (contDiff_fst.pow m)).smul
    (contDiff_const.smul (hf.comp contDiff_snd))

theorem term_smooth (m : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (term m f r) := contDiff_const.smul
      ((seed_smooth m hf).comp (dilation E r).contDiff)


omit [NormedSpace ℝ E] in
theorem seed_compact (m : ℕ) {f : E → F} (hf : HasCompactSupport f) :
    HasCompactSupport (seed m f) := by
  apply HasCompactSupport.of_support_subset_isCompact (cutoff.hasCompactSupport.prod hf)
  intro z hz
  change seed m f z ≠ 0 at hz
  constructor
  · apply subset_tsupport _
    intro he
    apply hz
    simp [seed,he]
  · apply subset_tsupport _
    intro he
    apply hz
    simp [seed,he]

theorem seed_bound (m k : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ k (seed m f) z‖ ≤ C :=
  ((seed_compact m hc).iteratedFDeriv k).exists_bound_of_continuous
    ((seed_smooth m hf).continuous_iteratedFDeriv (by simp))

theorem compressed_bound (m k : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) {C r : ℝ}
    (hC : ∀ z, ‖iteratedFDeriv ℝ k (seed m f) z‖ ≤ C) (hr : 1 ≤ r) (z : ℝ × E) :
    ‖iteratedFDeriv ℝ k (term m f r) z‖ ≤ (r^m)⁻¹ * (C * r^k) := by
  have hd := seed_smooth m hf
  have he : ContDiffAt ℝ k (seed m f ∘ dilation E r) z :=
    (hd.comp (dilation E r).contDiff).contDiffAt.of_le (by simp)
  have hp := zero_lt_one.trans_le hr
  rw [term,iteratedFDeriv_const_smul_apply he,norm_smul,
    norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.le _)),
    (dilation E r).iteratedFDeriv_comp_right hd z (by simp)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) (norm_dilation E hr) _)
    (by positivity) ((norm_nonneg _).trans (hC 0))


theorem scale_exists (m : ℕ) (A : ℕ → ℝ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ k < m, (r^m)⁻¹ * (A k * r^k) ≤ (1/2:ℝ)^m := by
  have h : ∀ᶠ r : ℝ in atTop, ∀ k ∈ Finset.range m,
      A k / (1/2:ℝ)^m ≤ r := by
    rw [eventually_all_finset]
    exact fun _ _ => eventually_ge_atTop _
  obtain ⟨r,hr,h⟩ := ((eventually_ge_atTop (1:ℝ)).and h).exists
  have hp : 0 < r := zero_lt_one.trans_le hr
  refine ⟨r,hr,fun k hk => ?_⟩
  have hc := (div_le_iff₀ (by positivity : (0:ℝ) < (1/2:ℝ)^m)).mp
    (h k (Finset.mem_range.mpr hk))
  rw [inv_mul_le_iff₀ (pow_pos hp m)]
  calc
    _ ≤ (r * (1/2:ℝ)^m) * r^k := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = r^(k+1) * (1/2:ℝ)^m := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hk) (by positivity)

theorem series_bounds {f : ℕ → E → F} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hc : ∀ n, HasCompactSupport (f n)) :
    ∃ (r : ℕ → ℝ) (B : ℕ → ℕ → ℝ), (∀ n, 1 ≤ r n) ∧
      (∀ k, Summable (B k)) ∧
      ∀ k n z, ‖iteratedFDeriv ℝ k (term n (f n) (r n)) z‖ ≤ B k n := by
  choose A hA using fun n k => seed_bound n k (hf n) (hc n)
  choose r hr hs using fun n => scale_exists n (A n)
  let B := fun k n => if k < n then (1/2:ℝ)^n else (r n ^ n)⁻¹ * (A n k * r n^k)
  refine ⟨r,B,hr,?_,?_⟩
  · intro k
    apply (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).congr_atTop
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [B,hn]
  · intro k n z
    refine (compressed_bound n k (hf n) (hA n k) (hr n) z).trans ?_
    by_cases h : k < n
    · simpa [B,h] using hs n k h
    · simp [B,h]


theorem power_jet (m k : ℕ) :
    iteratedDeriv k (fun t : ℝ => t ^ m) 0 = if k = m then (m.factorial:ℝ) else 0 := by
  rw [iteratedDeriv_pow]
  rcases lt_trichotomy k m with h|rfl|h
  · rw [ite_eq_right h.ne,zero_pow (Nat.sub_pos_of_lt h).ne',mul_zero]
  · simp [Nat.descFactorial_self]
  · rw [ite_eq_right h.ne',Nat.descFactorial_eq_zero_iff_lt.mpr h,Nat.cast_zero,zero_mul]

theorem term_jet (m k : ℕ) (f : E → F) {r : ℝ} (hr : 1 ≤ r) (z : E) :
    iteratedDeriv k (fun t => term m f r (t,z)) 0 = if k = m then f z else 0 := by
  have hh : (fun t => term m f r (t,z)) =ᶠ[𝓝 0]
      (fun t => t ^ m • ((m.factorial:ℝ)⁻¹ • f z)) := by
    have ht : Tendsto (fun t : ℝ => r*t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => r*t) by fun_prop).tendsto 0
    filter_upwards [ht.eventually cutoff.eventuallyEq_one] with t ht'
    change (r ^ m)⁻¹ • ((cutoff (r*t) * (r*t)^m) • ((m.factorial:ℝ)⁻¹ • f z)) = _
    change cutoff (r*t) = 1 at ht'
    have hp : 0 < r := zero_lt_one.trans_le hr
    rw [ht',one_mul,mul_pow,smul_smul,inv_mul_cancel_left₀ (pow_pos hp m).ne']
  rw [hh.iteratedDeriv_eq,iteratedDeriv_smul_const (by fun_prop),power_jet]
  split
  · exact smul_inv_smul₀ (by positivity) _
  · exact zero_smul _ _


theorem line_jet (k : ℕ) {g : E → F} (hg : ContDiff ℝ ∞ g) (p v : E) :
    iteratedDeriv k (fun t : ℝ => g (p+t • v)) 0 =
      iteratedFDeriv ℝ k g p (fun _ => v) := by
  let A : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hh : ContDiff ℝ ∞ (fun z => g (p+z)) :=
    hg.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv k ((fun z => g (p+z)) ∘ A) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,A.iteratedFDeriv_comp_right hh _ (by simp),
    iteratedFDeriv_comp_add_left,map_zero,add_zero]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,A]


variable [CompleteSpace F]

theorem line_series {g : ℕ → E → F} (hg : ∀ n, ContDiff ℝ ∞ (g n))
    {B : ℕ → ℕ → ℝ} (hB : ∀ k, Summable (B k))
    (hb : ∀ k n z, ‖iteratedFDeriv ℝ k (g n) z‖ ≤ B k n)
    (k : ℕ) (p v : E) :
    iteratedDeriv k (fun t : ℝ => ∑' n, g n (p+t • v)) 0 =
      ∑' n, iteratedDeriv k (fun t : ℝ => g n (p+t • v)) 0 := by
  have hs : ContDiff ℝ ∞ (fun z => ∑' n, g n z) :=
    contDiff_tsum hg (fun k _ => hB k) (fun k n z _ => hb k n z)
  have hc : Summable (fun n => iteratedFDeriv ℝ k (g n) p) :=
    .of_norm_bounded (hB k) (fun n => hb k n p)
  rw [line_jet k hs,iteratedFDeriv_tsum_apply hg (fun k _ => hB k)
    (fun k n z _ => hb k n z) (by simp),tsum_apply hc]
  exact tsum_congr fun n => (line_jet k (hg n) p v).symm

/-- Parametric Borel extension with preservation of vanishing derivatives
along every other affine direction. The latter lets a second extension
match another initial leg without disturbing the first one. -/
theorem extend {f : ℕ → E → F} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hc : ∀ n, HasCompactSupport (f n)) :
    ∃ G : ℝ × E → F, ContDiff ℝ ∞ G ∧
      (∀ k z, iteratedDeriv k (fun t => G (t,z)) 0 = f k z) ∧
      ∀ k p v, (∀ n, iteratedDeriv k (fun t : ℝ => f n (p+t • v)) 0 = 0) →
        ∀ s, iteratedDeriv k (fun t : ℝ => G (s,p+t • v)) 0 = 0 := by
  obtain ⟨r,B,hr,hB,hb⟩ := series_bounds hf hc
  let g := fun n => term n (f n) (r n)
  have hg (n) : ContDiff ℝ ∞ (g n) := term_smooth n (hf n) _
  have hs : ContDiff ℝ ∞ (fun z => ∑' n, g n z) :=
    contDiff_tsum hg (fun k _ => hB k) (fun k n z _ => hb k n z)
  refine ⟨_,hs,?_,?_⟩
  · intro k z
    have h := line_series hg hB hb k (0,z) (1,0)
    simp only [Prod.smul_mk,smul_eq_mul,mul_one,smul_zero,Prod.mk_add_mk,zero_add,add_zero] at h
    rw [h,tsum_eq_single k]
    · simpa [g] using term_jet k k (f k) (hr k) z
    · intro n hn
      simpa [g,hn.symm] using term_jet n k (f n) (hr n) z
  · intro k p v h s
    have ht := line_series hg hB hb k (s,p) (0,v)
    simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero] at ht
    rw [ht]
    refine Eq.trans (tsum_congr (g := fun _ => (0:F)) ?_) (by simp)
    intro n
    have hd : ContDiffAt ℝ k (fun t : ℝ => f n (p+t • v)) 0 :=
      ((hf n).comp (by fun_prop)).contDiffAt.of_le (by simp)
    let c := (r n ^ n)⁻¹ * ((cutoff (r n*s) * (r n*s)^n) * (n.factorial:ℝ)⁻¹)
    have he : (fun t : ℝ => g n (s,p+t • v)) = fun t : ℝ => c • f n (p+t • v) := by
      funext t
      dsimp only [g,term,seed,Function.comp_apply,Pi.smul_apply,c]
      rw [smul_smul,smul_smul]
      simp [dilation,mul_assoc]
    rw [he]
    change iteratedDeriv k (c • fun t : ℝ => f n (p+t • v)) 0 = _
    rw [iteratedDeriv_const_smul hd,h,smul_zero]

end Transverse

end

end NullPenrose.Characteristic.Goursat
