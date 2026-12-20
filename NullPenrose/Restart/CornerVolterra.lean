module

public import NullPenrose.Restart.CornerParameter

/-!
# Invertibility of the triangular integral operator for matrix transport
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

namespace Transport

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def clip : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one

theorem clip_eq {s : ℝ} (h : s ∈ unitInterval) : clip s = ⟨s,h⟩ :=
  Set.projIcc_of_mem _ h

theorem continuous_clip : Continuous clip := continuous_projIcc

omit [NormedSpace ℝ F] in
theorem path_continuous (Y : Paths F) : Continuous fun s => Y (clip s) :=
  Y.continuous.comp continuous_clip

/-- Primitive of a continuous path with zero initial value. -/
def primitive : Paths F →L[ℝ] Paths F :=
  LinearMap.mkContinuous
    { toFun := fun Y => ⟨fun t => ∫ s in (0:ℝ)..t.val, Y (clip s),
        (intervalIntegral.continuous_primitive (path_continuous Y).intervalIntegrable 0).comp
          continuous_subtype_val⟩
      map_add' := by
        intro Y Z
        ext t
        exact intervalIntegral.integral_add
          ((path_continuous Y).intervalIntegrable _ _) ((path_continuous Z).intervalIntegrable _ _)
      map_smul' := by
        intro c Y
        ext t
        exact intervalIntegral.integral_smul c (fun s => Y (clip s)) }
    1 (fun Y => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg Y)).mpr fun t => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s => Y (clip s)) (fun s _ => Y.norm_coe_le_norm _)).trans ?_
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_right (norm_nonneg Y) t.2.2)

def multiply : Paths (E →L[ℝ] F) →L[ℝ] Paths E →L[ℝ] Paths F :=
  LinearMap.mkContinuous
    { toFun := fun A =>
        LinearMap.mkContinuous
          { toFun := fun Y => ⟨fun t => A t (Y t), by fun_prop⟩
            map_add' := by intros; ext; simp
            map_smul' := by intros; ext; simp }
          ‖A‖ (fun Y => by
            refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
            exact ((A t).le_opNorm (Y t)).trans
              (mul_le_mul (A.norm_coe_le_norm t) (Y.norm_coe_le_norm t)
                (norm_nonneg _) (norm_nonneg _)))
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
    1 (fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun Y => ?_
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
      exact ((A t).le_opNorm (Y t)).trans
        (mul_le_mul (A.norm_coe_le_norm t) (Y.norm_coe_le_norm t)
          (norm_nonneg _) (norm_nonneg _)))

/-- The Volterra integral operator on continuous paths. -/
def integralOp (A : Paths (F →L[ℝ] F)) : Paths F →L[ℝ] Paths F :=
  primitive.comp (multiply A)

theorem op_smooth : ContDiff ℝ ∞ (integralOp (F := F)) :=
  (contDiff_const (c := primitive (F := F))).clm_comp (multiply (E := F) (F := F)).contDiff

theorem apply_integralOp (A : Paths (F →L[ℝ] F)) (Y : Paths F) (t : unitInterval) :
    integralOp A Y t = ∫ s in (0:ℝ)..t.val, A (clip s) (Y (clip s)) := rfl

theorem iterate_estimate (A : Paths (F →L[ℝ] F)) (Y : Paths F) (n : ℕ)
    (t : unitInterval) :
    ‖(integralOp A ^ n) Y t‖ ≤ ‖A‖ ^ n / n.factorial * ‖Y‖ * t.val ^ n := by
  induction n generalizing t with
  | zero => simpa using Y.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, apply_integralOp]
    let c := ‖A‖ * (‖A‖ ^ n / n.factorial * ‖Y‖)
    have h : Continuous (fun s : ℝ => c * s ^ n) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1
      (Eventually.of_forall fun s hs => ?_) (h.intervalIntegrable _ _)).trans ?_
    · have hst : s ∈ unitInterval := ⟨hs.1.le, hs.2.trans t.2.2⟩
      rw [clip_eq hst]
      exact ((A ⟨s,hst⟩).le_opNorm _).trans <|
        (mul_le_mul (A.norm_coe_le_norm _) (ih ⟨s,hst⟩)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
    · rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
        sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply le_of_eq
      dsimp only [c]
      field_simp
      ring

theorem power_estimate (A : Paths (F →L[ℝ] F)) (n : ℕ) :
    ‖integralOp A ^ n‖ ≤ ‖A‖ ^ n / n.factorial := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y => ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  exact (iterate_estimate A Y n t).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ t.2.1 t.2.2))

variable [CompleteSpace F]

/-- Invertibility for all interval lengths and arbitrary smooth coefficients,
without either smallness or commutation hypotheses. -/
theorem op_unit (A : Paths (F →L[ℝ] F)) : IsUnit (1 - integralOp A) := by
  obtain ⟨n,hn⟩ := ((Real.summable_pow_div_factorial ‖A‖).tendsto_atTop_zero.eventually
    (gt_mem_nhds zero_lt_one)).exists
  have h := isUnit_one_sub_of_norm_lt_one ((power_estimate A n).trans_lt hn)
  rw [← mul_neg_geom_sum] at h
  have hc := Commute.sum_right (Finset.range n) (fun i => integralOp A ^ i)
    (1 - integralOp A) (fun i _ =>
      (Commute.one_left _).sub_left ((Commute.refl _).pow_right i))
  exact (hc.isUnit_mul_iff.mp h).1

def resolvent (A : Paths (F →L[ℝ] F)) : Paths F →L[ℝ] Paths F :=
  Ring.inverse (1 - integralOp A)

theorem resolvent_smooth : ContDiff ℝ ∞ (resolvent (F := F)) := by
  rw [contDiff_iff_contDiffAt]
  intro A
  have h : ContDiffAt ℝ ∞ Ring.inverse (1 - integralOp A) :=
    contDiffAt_ringInverse ℝ (op_unit A).unit
  exact h.comp A (contDiff_const.sub op_smooth).contDiffAt

theorem resolvent_iff (A : Paths (F →L[ℝ] F)) (Y U : Paths F) :
    U = resolvent A Y ↔ U = Y + integralOp A U := by
  rw [← sub_eq_iff_eq_add]
  change U = resolvent A Y ↔ (1 - integralOp A) U = Y
  constructor
  · rintro rfl
    rw [resolvent, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (op_unit A)]
    rfl
  · rintro rfl
    rw [resolvent, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (op_unit A)]
    rfl

end Transport

end

end NullPenrose.Characteristic.Goursat
