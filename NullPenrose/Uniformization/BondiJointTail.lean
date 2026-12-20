module

public import NullPenrose.Uniformization.BondiAffineCoordinate

/-!
# Joint derivatives of the terminal primitive

Uniform power bounds on compact angular patches provide integrable
majorants after radial translation. Consequently differentiation
commutes with the tail operator through the required two jets.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine

abbrev Base3 := ℝ × V3

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {n : ℕ} {F : Base3 → Y}

/-- A local angular bound, uniform for large radii. -/
def Uniform (n : ℕ) (F : Base3 → Y) : Prop :=
  ∀ x : V3, ∃ U ∈ 𝓝 x, ∃ C > 0, ∃ R ≥ 1, ∀ y ∈ U, ∀ r ≥ R,
    ‖F (r,y)‖ ≤ C * r ^ (-(n : ℝ))

def along (F : Base3 → Y) (x : V3) (r : ℝ) := F (r,x)
def primitive (F : Base3 → Y) (z : Base3) := tail (along F z.2) z.1

def shift (z : Base3) (t : ℝ) := z + (t,0)

lemma shift_eq (z : Base3) (t : ℝ) : shift z t = (t + z.1,z.2) := by
  ext1 <;> simp [shift, add_comm]

lemma primitive_eq (F : Base3 → Y) :
    primitive F = fun z => ∫ t in Ioi (0:ℝ), F (shift z t) := by
  funext z
  have he := (measurePreserving_add_right volume z.1).setIntegral_preimage_emb
    (MeasurableEquiv.addRight z.1).measurableEmbedding (along F z.2) (Ioi z.1)
  have h₁ : (fun t : ℝ => t + z.1) ⁻¹' Ioi z.1 = Ioi 0 := by ext; simp
  rw [h₁] at he
  simp_rw [shift_eq]
  exact he.symm

lemma Uniform.along (h : Uniform n F) (x : V3) : Power n (Affine.along F x) := by
  obtain ⟨U,hU,C,_,R,hR,hb⟩ := h x
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop R] with r hr
  have hp := lt_of_lt_of_le zero_lt_one (hR.trans hr)
  have hi := hb x (mem_of_mem_nhds hU) r hr
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv] at hi
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_one, mul_one, mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hi

lemma Uniform.integrable (hn : 0 < n) (hc : Continuous F) (h : Uniform (n+1) F)
    (z : Base3) : IntegrableOn (Affine.along F z.2) (Ioi z.1) :=
  (Power.primitive hn (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
    (h.along z.2)).1

lemma Uniform.primitive_order (hn : 0 < n) (hc : Continuous F) (h : Uniform (n+1) F) :
    Uniform n (primitive F) := by
  intro x
  obtain ⟨U,hU,C,hC,R,hR,hb⟩ := h x
  refine ⟨U,hU,C/n,by positivity,R,hR,fun y hy r hr => ?_⟩
  have hp := lt_of_lt_of_le zero_lt_one (hR.trans hr)
  have hi := (Power.tail_estimate (f := Affine.along F y) hn hp
    (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht => hb y hy t (hr.trans ht))).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm] at hi
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr hi

omit [NormedSpace ℝ Y] in
lemma Uniform.majorant (hn : 0 < n) (hc : Continuous F) (h : Uniform (n+1) F)
    (z : Base3) :
    ∃ V ∈ 𝓝 z, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ t > 0, ∀ y ∈ V, ‖F (shift y t)‖ ≤ B t := by
  obtain ⟨U,hU,C,hC,R,hR,hb⟩ := h z.2
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let T := 2 * max R (1-z.1)
  have hT : 0 < T := by dsimp [T]; linarith [le_max_left R (1-z.1)]
  have hTR : R ≤ T/2 := by dsimp [T]; linarith [le_max_left R (1-z.1)]
  have hTz : 1 - z.1 ≤ T/2 := by dsimp [T]; linarith [le_max_right R (1-z.1)]
  let V := Icc (z.1-1) (z.1+1) ×ˢ Metric.closedBall z.2 δ
  have hv : V ∈ 𝓝 z := prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
    (Metric.closedBall_mem_nhds _ hδ)
  have hvc : IsCompact V := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hfc : Continuous (fun p : Base3 × ℝ => F (shift p.1 p.2)) :=
    hc.comp (continuous_fst.add (continuous_snd.prodMk continuous_const))
  obtain ⟨M,hM⟩ := (hvc.prod (isCompact_Icc (a := 0) (b := T))).exists_bound_of_continuousOn
    hfc.continuousOn
  let d := -((n+1:ℕ) : ℝ)
  have hdn : d < -1 := by dsimp [d]; push_cast; exact neg_lt_neg (lt_add_of_pos_left _ (by positivity))
  let B := fun t : ℝ => if t ≤ T then M else (C / 2 ^ d) * t ^ d
  refine ⟨V,hv,B,?_,?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hT.le, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine (integrableOn_const (C := M) (s := Ioc 0 T) (by simp)).congr_fun
        (fun {t} ht => ?_) measurableSet_Ioc
      simp [B, ht.2]
    · refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hdn hT).const_mul (C / 2 ^ d))
        (fun {t} ht => ?_) measurableSet_Ioi
      simp [B, not_le.mpr (mem_Ioi.mp ht)]
  intro t ht y hy
  by_cases he : t ≤ T
  · rw [show B t = M from ite_eq_left he]
    exact hM (y,t) ⟨hy,ht.le,he⟩
  have h₀ := le_of_not_ge he
  have hi : t / 2 ≤ t + y.1 := by linarith [hy.1.1]
  rw [shift_eq, show B t = _ from ite_eq_right he]
  refine (hb _ (hd hy.2) _ (by linarith)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (half_pos ht) hi (show d ≤ 0 by linarith)) hC.le).trans_eq ?_
  rw [Real.div_rpow ht.le (by norm_num)]
  ring

omit [NormedSpace ℝ Y] in
lemma shift_continuous (hc : Continuous F) (z : Base3) :
    Continuous (fun t => F (shift z t)) :=
  hc.comp (continuous_const.add (continuous_id.prodMk continuous_const))

lemma primitive_continuous (hn : 0 < n) (hc : Continuous F) (h : Uniform (n+1) F) :
    Continuous (primitive F) := by
  rw [primitive_eq, continuous_iff_continuousAt]
  intro z
  obtain ⟨V,hV,B,hB,hb⟩ := h.majorant hn hc z
  refine continuousAt_of_dominated (Eventually.of_forall fun y =>
    (shift_continuous hc y).aestronglyMeasurable) ?_ hB ?_
  · filter_upwards [hV] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hb t ht y hy
  · exact Eventually.of_forall fun t =>
      (hc.comp (continuous_id.add (continuous_const (y := (t,(0:V3)))))).continuousAt

lemma primitive_deriv (hn : 0 < n) (hc : ContDiff ℝ 1 F)
    (h : Uniform (n+1) F) (hd : Uniform (n+1) (fderiv ℝ F)) (z : Base3) :
    HasFDerivAt (primitive F) (primitive (fderiv ℝ F) z) z := by
  have hf := hc.continuous_fderiv one_ne_zero
  obtain ⟨V,hV,B,hB,hb⟩ := hd.majorant hn hf z
  obtain ⟨U,hU,C,hC,hb₀⟩ := h.majorant hn hc.continuous z
  rw [primitive_eq, primitive_eq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (shift y t)) (F' := fun y t => fderiv ℝ F (shift y t)) hV
    (Eventually.of_forall fun y => (shift_continuous hc.continuous y).aestronglyMeasurable)
    ?_ (shift_continuous hf z).aestronglyMeasurable ?_ hB ?_
  · exact hC.mono' (shift_continuous hc.continuous z).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hb₀ t ht z (mem_of_mem_nhds hU))
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hb _ ht
  · refine Eventually.of_forall fun t y _ => ?_
    have hx := (hasFDerivAt_id (𝕜 := ℝ) y).add_const (t,(0:V3))
    exact ((hc.differentiable one_ne_zero _).hasFDerivAt.comp y hx).congr_fderiv
      (ContinuousLinearMap.comp_id _)

structure Uniform2 (n : ℕ) (F : Base3 → Y) : Prop where
  smooth : ContDiff ℝ 2 F
  value : Uniform n F
  first : Uniform n (fderiv ℝ F)
  second : Uniform n (fderiv ℝ (fderiv ℝ F))

namespace Uniform2

variable (h : Uniform2 (n+1) F) (hn : 0 < n)
include h hn

lemma derivative : fderiv ℝ (primitive F) = primitive (fderiv ℝ F) :=
  funext fun z => (primitive_deriv hn (h.smooth.of_le (by norm_num)) h.value h.first z).fderiv

lemma second_derivative : fderiv ℝ (fderiv ℝ (primitive F)) =
    primitive (fderiv ℝ (fderiv ℝ F)) := by
  rw [h.derivative hn]
  exact funext fun z => (primitive_deriv hn (h.smooth.fderiv_right (by norm_num))
    h.first h.second z).fderiv

theorem integrate : Uniform2 n (primitive F) := by
  have hd := h.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have hdd : ContDiff ℝ 1 (fderiv ℝ F) := h.smooth.fderiv_right (by norm_num)
  refine ⟨?_, h.value.primitive_order hn hd.continuous, ?_, ?_⟩
  · rw [show (2:WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (primitive_deriv hn hd h.value h.first z).differentiableAt,
      by simp, ?_⟩
    rw [show (1:WithTop ℕ∞) = 0 + 1 by simp, contDiff_succ_iff_fderiv]
    refine ⟨?_, by simp, ?_⟩
    · rw [h.derivative hn]
      exact fun z => (primitive_deriv hn hdd h.first h.second z).differentiableAt
    · rw [h.second_derivative hn, contDiff_zero]
      exact primitive_continuous hn (hdd.continuous_fderiv one_ne_zero) h.second
  · rw [h.derivative hn]
    exact h.first.primitive_order hn hdd.continuous
  · rw [h.second_derivative hn]
    exact h.second.primitive_order hn (hdd.continuous_fderiv one_ne_zero)

end Uniform2

lemma primitive_radial [CompleteSpace Y] (hn : 0 < n) (hc : ContDiff ℝ 1 F)
    (h : Uniform (n+1) F) (hd : Uniform (n+1) (fderiv ℝ F)) (z : Base3) :
    fderiv ℝ (primitive F) z (1,0) = -F z := by
  have hi : HasDerivAt (fun t => (t,z.2)) (1,0) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hh := ((primitive_deriv hn hc h hd z).differentiableAt.hasFDerivAt.comp_hasDerivAt
    z.1 hi)
  exact hh.unique (tail_derivative (a := z.1 - 1) (f := along F z.2)
    (h.integrable hn hc.continuous (z.1-1,z.2))
    (hc.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (sub_lt_self _ zero_lt_one))

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
