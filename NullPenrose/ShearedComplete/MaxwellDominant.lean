module

public import NullPenrose.ShearedComplete.MaxwellMetricFlux

/-!
# The total dominant energy condition from the residual stress tensor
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



namespace ScreenMetric

open RN.Maxwell
open NullPenrose.ShearedSkyTransport (divZS)
open NullPenrose.SkyTransport (divD)
open RN.Maxwell.Field
open RN
open Observer (n_unit)

variable (S : ScreenMetric) (W : Base → V3) (e p : Base → ℝ)
    (hW : ContDiff ℝ 1 W) (he : Continuous e) (hp : Continuous p)
    (hd : S.Dominant W e) (hp₀ : ∀ x ∈ S2, 0 ≤ p (0,x))
    (D : Maxwell.Field) (ω : RN.Angle) {s : ℝ}

open NullPenrose.ShearedFit.Tilt (gram gram_nonneg gram_sq)
open Maxwell.Gauge

theorem total_dominant {M : M2} {u v k : Plane} {j e p b : ℝ}
    (hd : M.det ≠ 0) (h : P M v = Maxwell.Gauge.J (P M u))
    (hc : condition M u v k j e p b) :
    0 ≤ j ∧ 0 ≤ e ∧ gram M k k ≤ 4*j*e := by
  have hj : 0 ≤ j := (gram_nonneg M u).trans (sub_nonneg.mp hc.1)
  have he : 0 ≤ e :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (sub_nonneg.mp hc.2.1)
  refine ⟨hj,he,?_⟩
  have hh : ∀ t : ℝ, 0 ≤ (j * gram M k k) * (t*t) + (-gram M k k) * t + e := by
    intro t
    have ht := (dec_transport M (matJ u v k p b) k t _ _ hd hc.1 hc.2.1 hc.2.2).1
    rw [← cost_identity M u v k k t j e p b h] at ht
    have ht' := (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (sub_nonneg.mp ht)
    unfold transportCost at ht'
    linarith
  have ha := discrim_le_zero hh
  unfold discrim at ha
  rcases (gram_nonneg M k).eq_or_lt with hz|hp
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_left _ hp
  linarith

lemma metric_quarter_turn (hs : s ∈ Icc 0 (S.T (sky ω))) :
    let M := skyBlock S.Q ω s
    let v := project (axes ω) (D.t (s,sky ω))
    P M (project (axes ω) (S.starTrace D (s,sky ω))) = Maxwell.Gauge.J (P M v) := by
  let M := skyBlock S.Q ω s
  let v := project (axes ω) (D.t (s,sky ω))
  let Y := S.rawJ D.t (s,sky ω)
  let u := project (axes ω) Y
  have hx : project (axes ω) (S.starTrace D (s,sky ω)) = ![-u 1,u 0] := by
    ext i
    fin_cases i
    · exact Horizon.turn_left (axes_frame ω) Y
    · exact Horizon.turn_right (axes_frame ω) Y
  have hu : u = ((1 / M.det) • (adj M * (adj M)ᵀ)) *ᵥ v := by
    unfold u Y
    erw [rawJ,project_smul,adj_project (axes_frame ω),S.rawVolume_eq ω hs,
      ← S.Q_volume ω hs]
    change _ • (adj (skyBlock S.q ω s) *ᵥ _) = _
    rw [← S.Q_metric ω hs,adj_gram,Matrix.smul_mulVec]
  dsimp only
  rw [hx]
  have hd : M.det ≠ 0 := (S.Q_positive ω hs).ne'
  change P M ![-u 1,u 0] = ![-P M v 1,P M v 0]
  rw [hu]
  ext i
  fin_cases i <;> simp only [P,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] <;> simp [adj] <;>
    field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem dominant_of_remaining
    (hm : ∀ w : RN.Angle, ∀ t ∈ Icc 0 (S.T (sky w)), S.remaining W e D w t) :
    S.Dominant W e := by
  intro w t ht
  have h := hm w t ht
  have hf := (S.Q_positive w ht).ne'
  dsimp only [remaining] at h
  rw [← S.Q_metric w ht,Parallel.norm_sq hf,Parallel.norm_sq hf,gram_sq,gram_sq] at h
  dsimp only
  rw [← S.Q_metric w ht,Parallel.norm_sq hf,gram_sq]
  exact total_dominant hf (S.metric_quarter_turn D w ht) h

end ScreenMetric

end

end NullPenrose.ShearedFit
