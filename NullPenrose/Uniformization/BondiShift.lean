module

public import NullPenrose.Uniformization.BondiLapse

/-!
# The angular shift in a Bondi–Sachs chart

We solve the covector equation for the radial derivative of the shift
by applying the tangential cofactor. Testing the result against the
translation gradients gains the low-mode connection estimate.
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

variable {α : Exponent} [S : FunctionScale α]

variable {D : Gradient} {A : M} {Q : Scalar} {w U : OneForm} {r : ℝ}

/-- In the shift equation `U` denotes the derivative of the angular
shift in fixed background angular coordinates. -/
structure ShiftEquation (D : Gradient) (r : ℝ) (A : M) (Q : Scalar) (w U : OneForm) : Prop where
  tangent : Tangent U
  metric : ∀ᵐ x ∂skyMeasure,
    r ^ 2 • mat A x (ofLpL (U x)) = (2 * Q x) • ofLpL (w x) - ofLpL (D.op Q x)

lemma inverse_component_bound (h : ‖A - round‖ ≤ 1/24) (x : Sph)
    (u : Fit.E3) (i : Fin 3) :
    |mat (cofactor A) x (ofLpL u) i| ≤ 9 * ‖u‖ := by
  have he (j : Fin 3) : |cofactor A (j,i) x| ≤ 3 := by
    have h₀ := cofactor_entry_le (A - round) x j i
    rw [cofactor_sub_round, Pi.sub_apply, Scalar.sub_apply] at h₀
    have ht := norm_le_norm_sub_add (cofactor A (j,i) x) (round (j,i) x)
    simp only [Real.norm_eq_abs] at ht
    linarith only [ht, h₀, h, entry_round_le x j i]
  rw [mat_apply]
  refine (abs_sum3_le (c := 3 * ‖u‖) fun j => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (he j) (PiLp.norm_apply_le u _) (abs_nonneg _) (by norm_num)

lemma inverse_component_error (A : M) (x : Sph) (u : Fit.E3)
    (hu : inner ℝ (x:Fit.E3) u = 0) (i : Fin 3) :
    |mat (cofactor A) x (ofLpL u) i - u i| ≤ 21 * ‖A - round‖ * ‖u‖ := by
  have he : pt x ⬝ᵥ ofLpL u = 0 := (inner_eq_coordinates _ _).symm.trans hu
  have hm : mat (cofactor A) x (ofLpL u) i - u i =
      mat (cofactor (A - round)) x (ofLpL u) i := by
    rw [cofactor_sub_round, mat_sub, sub_apply, mat_round, project_eq he]
    rfl
  rw [hm, mat_apply]
  refine (abs_sum3_le (c := 7 * ‖A - round‖ * ‖u‖) fun j => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (cofactor_entry_le _ _ _ _) (PiLp.norm_apply_le u _) (abs_nonneg _)
    (by positivity)

lemma ShiftEquation.raised (h : ShiftEquation D r A Q w U)
    (ha : Covariant A) (hu : UnitArea A) :
    ∀ᵐ x ∂skyMeasure, r ^ 2 • ofLpL (U x) =
      (2 * Q x) • mat (cofactor A) x (ofLpL (w x)) - mat (cofactor A) x (ofLpL (D.op Q x)) := by
  filter_upwards [h.metric, h.tangent] with x hx ht
  have he : pt x ⬝ᵥ ofLpL (U x) = 0 := (inner_eq_coordinates _ _).symm.trans ht
  have hh := congrArg (mat (cofactor A) x) hx
  rwa [map_smul, cofactor_inverse ha hu, project_eq he, map_sub, map_smul] at hh

lemma ShiftEquation.pointwise (h : ShiftEquation D r A Q w U)
    (ha : Covariant A) (hu : UnitArea A) (hs : ‖A - round‖ ≤ 1/24) (hw : Tangent w)
    (i : Fin 3) :
    ∀ᵐ x ∂skyMeasure, |r ^ 2 * U x i - 2 * w x i| ≤
      (18 * ‖Q - 1‖ + 42 * ‖A - round‖) * ‖w x‖ + 9 * ‖D.op Q x‖ := by
  filter_upwards [h.raised ha hu, hw] with x hx ht
  let V := mat (cofactor A) x (ofLpL (w x)) i
  let B := mat (cofactor A) x (ofLpL (D.op Q x)) i
  have he : r ^ 2 * U x i - 2 * w x i =
      2 * (Q x - 1) * V + 2 * (V - w x i) - B := by
    have hi : r ^ 2 * U x i = 2 * Q x * V - B := congrFun hx i
    rw [hi]
    ring
  have h₀ : |Q x - 1| ≤ ‖Q - 1‖ := (Q - 1).norm_value x
  have h₁ : |2 * (Q x - 1) * V| ≤ 18 * ‖Q - 1‖ * ‖w x‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₀ (by norm_num : 0 ≤ (2:ℝ)))
      (inverse_component_bound hs x (w x) i) (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
  have h₂ : |2 * (V - w x i)| ≤ 42 * ‖A - round‖ * ‖w x‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    exact (mul_le_mul_of_nonneg_left (inverse_component_error A x (w x) ht i)
      (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)
  rw [he, add_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (inverse_component_bound hs x (D.op Q x) i))

lemma ShiftEquation.coordinate (h : ShiftEquation D r A Q w U)
    (ha : Covariant A) (hu : UnitArea A) (hs : ‖A - round‖ ≤ 1/24) (hw : Tangent w)
    (i : Fin 3) :
    |r ^ 2 * P U i - 2 * P w i| ≤
      (18 * ‖Q - 1‖ + 42 * ‖A - round‖) * ‖w‖ + 9 * ‖D.op‖ * ‖Q - 1‖ := by
  have hi (u : OneForm) : Integrable (fun x => u x i) skyMeasure :=
    (EuclideanSpace.proj i : Fit.E3 →L[ℝ] ℝ).integrable_comp (form_integrable _)
  have hd : ‖D.op Q‖ ≤ ‖D.op‖ * ‖Q - 1‖ := by
    simpa only [map_sub, D.constant, sub_zero] using D.op.le_opNorm (Q - 1)
  have hm := ((Majorant.form w).scale
    (by positivity : 0 ≤ 18 * ‖Q - 1‖ + 42 * ‖A - round‖)).add
    (((Majorant.form (D.op Q)).mono hd).scale (by norm_num : 0 ≤ (9:ℝ)))
  rw [P_coord, P_coord, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hi U).const_mul _) ((hi w).const_mul _), ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hm.integrable (h.pointwise ha hu hs hw i)).trans
    (hm.integral_le.trans_eq (by ring))

theorem ShiftEquation.projected (h : ShiftEquation D r A Q w U)
    (ha : Covariant A) (hu : UnitArea A) (hs : ‖A - round‖ ≤ 1/24) (hw : Tangent w) :
    r ^ 2 * ‖P U‖ ≤ 4 * ‖P w‖ + 84 * (‖A - round‖ * ‖w‖) +
      36 * (‖Q - 1‖ * ‖w‖) + (18 * ‖D.op‖) * ‖Q - 1‖ := by
  rw [← Real.norm_of_nonneg (sq_nonneg r), ← norm_smul]
  refine norm_vector_bound fun i => ?_
  have hi := PiLp.norm_apply_le (P w) i
  have ht := norm_le_norm_sub_add (r^2 * P U i) (2 * P w i)
  rw [norm_mul (2:ℝ), Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at ht
  simp only [Real.norm_eq_abs] at ht hi
  rw [PiLp.smul_apply, smul_eq_mul]
  linarith only [hi, ht, h.coordinate ha hu hs hw i]

lemma shift_terminal {a : ℝ} {U dU : ℝ → OneForm} (ha : 0 < a)
    (hd : ∀ r ∈ Ioi a, HasDerivAt U (dU r) r)
    (hi : IntegrableOn (fun r => r ^ 2 * ‖P (dU r)‖) (Ioi a))
    (hl : Tendsto (fun r => ∫ x, ‖U r x‖ ∂skyMeasure) atTop (𝓝 0)) :
    Tendsto (fun r => r ^ 2 • P (U r)) atTop (𝓝 0) := by
  have hp (r : ℝ) (hr : r ∈ Ioi a) :
      HasDerivAt (fun t => P (U t)) (P (dU r)) r :=
    P.hasFDerivAt.comp_hasDerivAt r (hd r hr)
  have hz : Tendsto (fun r => P (U r)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun _ => norm_integral_le_integral_norm _) hl
  have h₁ : IntegrableOn (fun t => t * ‖P (dU t)‖) (Ioi a) :=
    integrable_of_first_moment ha (by simpa only [sq, mul_assoc] using hi)
  have h₂ := (integrable_norm_iff (derivative_measurable hp)).mp
    (integrable_of_first_moment ha h₁)
  refine squeeze_zero_norm' ?_
    (tail_second_decay ha (fun _ _ => norm_nonneg _) hi)
  filter_upwards [eventually_gt_atTop a] with r hr
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_tail_bound hp h₂ hz hr) (sq_nonneg _)

namespace Evolution

variable {X : Evolution} {a R : ℝ} {q : ℝ → Scalar} {u du : ℝ → OneForm}

lemma Rates.connection_bounded (b : X.Rates R) (h : X.Solves a) (hR : a < R) :
    ∃ B : ℝ, ∀ r ∈ Ioi R, ‖X.W r‖ ≤ B := by
  have ht : Tendsto X.W atTop (𝓝 0) := by
    refine (b.connection.div_atTop Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ht).ne'
  obtain ⟨t,ht⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds one_pos))
  have hsub : Icc R t ⊆ Ioi a := fun _ hs => hR.trans_le hs.1
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.connection_continuous.mono hsub)
  refine ⟨max 1 B, fun r hr => ?_⟩
  rw [W, norm_norm]
  rcases le_total t r with hl|hl
  · exact le_max_of_le_left (le_of_lt (ht r hl))
  exact le_max_of_le_right (hB r ⟨(le_of_lt hr),hl⟩)

theorem Rates.shift_integrable (b : X.Rates R) (h : X.Solves a) (hR : a < R)
    (hs : ∀ r ∈ Ioi R, X.H r ≤ 1/24)
    (hq : IntegrableOn (fun r => ‖q r - 1‖) (Ioi R))
    (hd : ∀ r ∈ Ioi R, HasDerivAt u (du r) r)
    (he : ∀ r ∈ Ioi R, ShiftEquation X.D r (X.A r) (q r) (X.w r) (du r)) :
    IntegrableOn (fun r => r ^ 2 * ‖P (du r)‖) (Ioi R) := by
  have hsub := Ioi_subset_Ioi hR.le
  have hm := h.metric_measurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hw : AEStronglyMeasurable X.W (volume.restrict (Ioi R)) :=
    (h.connection_continuous.mono hsub).norm.aestronglyMeasurable measurableSet_Ioi
  have h₁ := integrable_mul_sq hm hw b.metric_int b.connection_int
  obtain ⟨B,hB⟩ := b.connection_bounded h hR
  have h₂ : IntegrableOn (fun t => ‖q t - 1‖ * X.W t) (Ioi R) :=
    Integrable.mul_bdd hq hw ((ae_restrict_mem measurableSet_Ioi).mono hB)
  have hi := (((b.projected_int.const_mul (4:ℝ)).add (h₁.const_mul (84:ℝ))).add
    (h₂.const_mul (36:ℝ))).add (hq.const_mul (18*‖X.D.op‖))
  have hp := P.continuous.comp_aestronglyMeasurable (derivative_measurable hd)
  refine Integrable.mono' hi ((measurable_id.pow_const (2:ℕ)).aestronglyMeasurable.mul hp.norm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hg := h.section_geom t (hsub ht)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))]
  exact (he t ht).projected hg.covariant hg.determinant (hs t ht) hg.tangent

end Evolution

end NullPenrose.Uniformization.Bondi
