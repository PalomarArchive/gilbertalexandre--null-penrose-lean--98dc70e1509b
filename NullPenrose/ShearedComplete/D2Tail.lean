module

public import NullPenrose.ShearedComplete.D2Atlas

/-!
# Decay and uniform estimates for the infinite portion of D2
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace D2


lemma radius_lb (X : D3Ray) {s : ℝ} (hs : 0 ≤ s) : s^2 ≤ X.ρ s := by
  have h := finite_nonincreasing X.finite hs
    (g := fun x => x - X.r x) (f := fun x => 1-X.slope x)
    (continuousOn_id.sub (X.continuousOn_r.mono Icc_subset_Ici_self))
    (fun x hh hn => (hasDerivAt_id' x).sub (X.r_diff hh.1 hn))
    (fun _ hh _ => sub_nonpos.mpr (X.slope_ge hh.1.le))
  have hr : s ≤ X.r s := by linarith [X.r_pos (s := 0) le_rfl]
  rw [← X.r_sq hs]
  gcongr

lemma dot_le (u v : V3) : |u ⬝ᵥ v| ≤ 3*‖u‖*‖v‖ := by
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => ‖u‖*‖v‖) (fun i _ => ?_)).trans ?_
  · rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
      (norm_nonneg _) (norm_nonneg _)
  · simp [mul_assoc]

lemma dot_scaled {A : Endo} {x v : V3} {M D s : ℝ}
    (hM : 0 ≤ M) (hs : 1 ≤ s) (hA : ‖A‖ ≤ M*(s+1))
    (hv : ‖v‖ ≤ D/s) (hx : ‖x‖ ≤ 1) : |A x ⬝ᵥ v| ≤ 6*M*D := by
  have ha : 0 < s := one_pos.trans_le hs
  have hb : ‖A x‖ ≤ M*(2*s) := by
    refine (A.le_opNorm _).trans ?_
    calc
      _ ≤ M*(s+1)*1 := mul_le_mul hA hx (norm_nonneg _) (by positivity)
      _ ≤ M*(2*s) := by rw [mul_one]; gcongr; linarith
  refine (dot_le _ _).trans ?_
  calc
    _ ≤ 3*(M*(2*s))*(D/s) := by gcongr
    _ = _ := by field_simp; ring

namespace Datum

variable (S : Datum)

lemma past : ∀ᶠ s in atTop, ∀ ω, S.T (sky ω) < s := by
  obtain ⟨C,hC⟩ := isCompact_S2.exists_bound_of_continuousOn S.time.continuous.continuousOn
  filter_upwards [eventually_gt_atTop C] with s hs ω
  exact lt_of_le_of_lt ((Real.le_norm_self _).trans (hC _ (nVec_dot_self _ _))) hs


lemma decay (ω : Angle) : Tendsto (S.complete.w ω) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := S.endCondition.torsion
  apply tendsto_pi_nhds.mpr
  intro i
  refine squeeze_zero_norm' (a := fun s => 3*C/s) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [hC,S.past] with s hs ht
  rw [Real.norm_eq_abs,mul_div_assoc]
  change |(S.piece ω s).W (s,sky ω) ⬝ᵥ axes ω i| ≤ _
  rw [S.piece_right (ht ω)]
  exact (dot_bound (unit_basis (axes_frame ω) _)).trans
    (mul_le_mul_of_nonneg_left (hs _ (nVec_dot_self _ _)) (by norm_num))

lemma connection_bound :
    ∃ C : ℝ, ∀ᶠ s in atTop, ∀ ω i, |S.complete.connection ω s i| ≤ C := by
  obtain ⟨M,hM,hm⟩ := S.base.growth S.delay
  obtain ⟨D,hD⟩ := S.endCondition.torsion
  refine ⟨6*M*D,?_⟩
  filter_upwards [S.past,hD,eventually_ge_atTop 1] with s ht hw hs ω i
  have ha : 0 < s := one_pos.trans_le hs
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  change |P ((S.X ω).M s) ((S.piece ω s).v ω s) i| ≤ _
  rw [S.X_M,S.piece_right (ht ω),Piece.v,
    (S.outside.C_rep ω s).P_apply (axes_frame ω),← S.base_eq]
  exact dot_scaled hM hs (hm s ha.le _ hx) (hw _ hx) (unit_basis (axes_frame ω) i)


lemma energy_nonneg (ω : Angle) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ S.complete.price ω s := by
  have hp := (S.X ω).ρ_pos hs
  have he : 0 ≤ S.complete.e (s,sky ω) := (S.active (ω := ω) hs).energy
  rw [Complete.price,sq,show S.complete.X = S.X from rfl]
  positivity

lemma dominated :
    ∃ R : ℝ, 0 < R ∧ (∀ ω, S.T (sky ω) < R) ∧
      ∃ b : ℝ → ℝ, IntegrableOn b (Ioi R) ∧
        ∀ s ∈ Ioi R, ∀ ω, ‖S.complete.price ω s‖ ≤ b s := by
  obtain ⟨C,hC⟩ := S.connection_bound
  obtain ⟨m,hi,hm⟩ := S.endCondition.matter
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (((eventually_gt_atTop (0:ℝ)).and S.past).and (hC.and hm))
  obtain ⟨hr,ht⟩ := (hR R le_rfl).1
  refine ⟨R,hr,ht,fun s => (2*C^2)/s^2 + m s,?_,?_⟩
  · have hv := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hr
    refine Integrable.add (IntegrableOn.congr_fun (hv.const_mul (2*C^2)) ?_ measurableSet_Ioi)
      (hi.mono_set (Ioi_subset_Ioi hr.le))
    intro s hs
    have ha : 0 < s := hr.trans hs
    change 2*C^2 * s^(-(2:ℝ)) = 2*C^2/s^2
    rw [Real.rpow_neg ha.le,div_eq_mul_inv]
    norm_num
  intro s hs ω
  have ha : 0 < s := hr.trans hs
  obtain ⟨⟨_,ht⟩,hb,hm⟩ := hR s (le_of_lt hs)
  rw [Real.norm_eq_abs,abs_of_nonneg (S.energy_nonneg ω ha.le),Complete.price]
  apply add_le_add
  · refine div_le_div₀ (by positivity) ?_ (by positivity)
      (radius_lb (S.X ω) ha.le)
    rw [sq,two_mul]
    exact add_le_add (sq_le_sq.mpr ((hb ω 0).trans (le_abs_self _)))
      (sq_le_sq.mpr ((hb ω 1).trans (le_abs_self _)))
  change (S.X ω).ρ s * (S.piece ω s).e (s,sky ω) ≤ _
  rw [S.X_ρ,S.piece_right (ht ω)]
  exact hm ω

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
