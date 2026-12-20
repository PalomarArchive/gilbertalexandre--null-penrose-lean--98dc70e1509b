module

public import NullPenrose.Uniformization.CZKernel

/-!
# The spherical Calderón–Zygmund estimate above two

The rotational derivative of a smooth function is continuous, so
its Green field is a genuine continuous function on the sphere.
The quadratic energy identity and the off-support kernel formula
apply separately to a smooth near and far decomposition. The
resulting estimate is uniform over the three generators.
-/

@[expose] public section

namespace NullPenrose.Uniformization.Calderon

noncomputable section

open MeasureTheory Set Filter Topology Function Metric
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder

variable {F G H : V3 → ℝ} {r b : ℝ} {x : Sph}

lemma rise_add (i : Fin 3) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hH : ContDiff ℝ 1 H) (he : F = G + H) :
    rise i hF = rise i hG + rise i hH := by
  have h : trace (rotD i F) (rotD_cont i hF) =
      trace (rotD i G) (rotD_cont i hG) + trace (rotD i H) (rotD_cont i hH) := by
    apply ContinuousMap.ext
    intro y
    change rotD i F (pt y) = rotD i G (pt y) + rotD i H (pt y)
    rw [he, rotD_add i hG hH]
  unfold rise
  rw [h, map_add]

/-- Smooth exterior cutoff in ambient coordinates. -/
def exterior (x : Sph) (r : ℝ) (v : V3) :=
  Real.smoothTransition (((v - pt x) ⬝ᵥ (v - pt x)) / (16 * r) ^ 2 - 1)

lemma exterior_C1 (x : Sph) (r : ℝ) : ContDiff ℝ 1 (exterior x r) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_dot_self (k := 1)).comp (contDiff_id.sub contDiff_const)).div_const _).sub
      contDiff_const)

lemma exterior_apply (x y : Sph) (r : ℝ) : exterior x r (pt y) =
    Real.smoothTransition (dist y x ^ 2 / (16*r) ^ 2 - 1) := by
  rw [exterior, chord, ← real_inner_self_eq_norm_sq, ← dotE_eq_inner]
  rfl

lemma exterior_inner (hr : 0 < r) {y : Sph} (hy : dist y x < 16*r) :
    exterior x r (pt y) = 0 := by
  rw [exterior_apply]
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_le_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ dist_nonneg hy.le _

lemma exterior_outer (hr : 0 < r) {y : Sph} (hy : 32*r ≤ dist y x) :
    exterior x r (pt y) = 1 := by
  rw [exterior_apply]
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) hy 2]

def localPart (x : Sph) (r : ℝ) (F : V3 → ℝ) (v : V3) := (1 - exterior x r v) * F v
def remotePart (x : Sph) (r : ℝ) (F : V3 → ℝ) (v : V3) := exterior x r v * F v

lemma decompose (x : Sph) (r : ℝ) (F : V3 → ℝ) :
    F = localPart x r F + remotePart x r F := by
  funext v
  rw [Pi.add_apply, localPart, remotePart]
  ring

lemma local_C1 (x : Sph) (r : ℝ) (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 (localPart x r F) :=
  (contDiff_const.sub (exterior_C1 x r)).mul hF

lemma remote_C1 (x : Sph) (r : ℝ) (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 (remotePart x r F) :=
  (exterior_C1 x r).mul hF

lemma local_bdd (x : Sph) (r : ℝ) (F : V3 → ℝ) (v : V3) :
    |localPart x r F v| ≤ |F v| := by
  have h₁ : 0 ≤ exterior x r v := Real.smoothTransition.nonneg _
  have h₂ : exterior x r v ≤ 1 := Real.smoothTransition.le_one _
  rw [localPart, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₂)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

lemma remote_bdd (x : Sph) (r : ℝ) (F : V3 → ℝ) (v : V3) :
    |remotePart x r F v| ≤ |F v| := by
  have h₁ : 0 ≤ exterior x r v := Real.smoothTransition.nonneg _
  have h₂ : exterior x r v ≤ 1 := Real.smoothTransition.le_one _
  rw [remotePart, abs_mul, abs_of_nonneg h₁]
  exact mul_le_of_le_one_left (abs_nonneg _) h₂

lemma local_energy (i : Fin 3) (hF : ContDiff ℝ 1 F) (hr : 0 < r)
    (hgood : Good x (fun y => |F (pt y)|) b) :
    (∫ y, ‖rise i (local_C1 x r hF) y‖ ^ 2 ∂skyMeasure) ≤
      1024 * b ^ 2 * skyMeasure.real (ball x r) := by
  let B := ball x (32*r)
  have hB : MeasurableSet B := measurableSet_ball
  have hi : (∫ y, |localPart x r F (pt y)| ^ 2 ∂skyMeasure) ≤
      ∫ y in B, |F (pt y)| ^ 2 ∂skyMeasure := by
    have h₁ := int_sq (g := fun y => |localPart x r F (pt y)|)
      ((local_C1 x r hF).continuous.comp continuous_pt).abs
    have h₂ := int_sq (g := fun y => |F (pt y)|) (hF.continuous.comp continuous_pt).abs
    rw [← integral_indicator hB]
    refine integral_mono h₁ (h₂.indicator hB) fun y => ?_
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact pow_le_pow_left₀ (abs_nonneg _) (local_bdd _ _ _ _) _
    · have hy' : 32*r ≤ dist y x := not_lt.mp hy
      rw [indicator_of_notMem hy, localPart, exterior_outer hr hy']
      simp
  refine (rise_energy i (local_C1 x r hF)).trans (hi.trans ((hgood (32*r) (by positivity)).trans ?_))
  exact (mul_le_mul_of_nonneg_left (cap_doubling x hr (by norm_num : (1:ℝ) ≤ 32))
    (sq_nonneg b)).trans_eq (by ring)

theorem rise_splits (i : Fin 3) (hF : ContDiff ℝ 1 F) :
    Splits (fun y => |F (pt y)|) (fun y => ‖rise i hF y‖) kernelCost := by
  intro x r b hr hb hgood
  let l := rise i (local_C1 x r hF)
  let u := rise i (remote_C1 x r hF)
  have he (y : Sph) : rise i hF y = l y + u y :=
    DFunLike.congr_fun (rise_add i hF (local_C1 x r hF) (remote_C1 x r hF) (decompose x r F)) y
  refine ⟨fun y => ‖l y‖, l.continuous.norm, local_energy i hF hr hgood,
    fun y hy z hz => ?_⟩
  have ho : ‖u y - u z‖ ≤ kernelCost * b := rise_oscillation i (remote_C1 x r hF)
    (hF.continuous.comp continuous_pt).abs (fun _ => abs_nonneg _) hgood hb hr
    (fun w hw => by rw [remotePart, exterior_inner hr hw, zero_mul])
    (fun w => remote_bdd x r F (pt w)) hy hz
  have h₁ : ‖rise i hF y‖ ≤ ‖l y‖ + ‖u y‖ := by rw [he]; exact norm_add_le _ _
  have h₂ : ‖u z‖ ≤ ‖rise i hF z‖ + ‖l z‖ := by
    simpa only [he, add_sub_cancel_left] using norm_sub_le (rise i hF z) (l z)
  linarith only [h₁, h₂, ho, norm_sub_norm_le (u y) (u z)]

/-- The three singular integral operators are simultaneously bounded
for every finite real exponent strictly above two. -/
theorem rise_lp {p : ℝ} (hp : 2 < p) :
    ∃ K > 0, ∀ F : V3 → ℝ, ∀ hF : ContDiff ℝ 1 F, ∀ i : Fin 3,
      (∫ x, ‖rise i hF x‖ ^ p ∂skyMeasure) ≤ K * ∫ x, |F (pt x)| ^ p ∂skyMeasure := by
  obtain ⟨K, hK, h⟩ := strong hp kernelCost_pos.le
  exact ⟨K, hK, fun F hF i => h _ _ (hF.continuous.comp continuous_pt).abs
    (fun _ => abs_nonneg _) (rise i hF).continuous.norm (fun _ => norm_nonneg _)
    (rise_splits i hF) (rise_energy i hF)⟩

end

end NullPenrose.Uniformization.Calderon
