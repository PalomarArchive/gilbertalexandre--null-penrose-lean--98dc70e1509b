module

public import NullPenrose.Restart.CompanionChart

/-!
# Conformal angular Jacobians and the electric and magnetic pairings
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)

namespace Companion

variable {i j : Bool} {p : Coord} {a b B : Bool → Coord → ℝ}

theorem jac_columns (h : p ∈ Stereo.domain i j) :
    (jacMat (Φ i j) p 2 2)^2 + (jacMat (Φ i j) p 3 2)^2 = factor i j p ∧
    (jacMat (Φ i j) p 2 3)^2 + (jacMat (Φ i j) p 3 3)^2 = factor i j p ∧
    jacMat (Φ i j) p 2 2 * jacMat (Φ i j) p 2 3 +
      jacMat (Φ i j) p 3 2 * jacMat (Φ i j) p 3 3 = 0 := by
  have em (x y : Index) := congrFun (congrFun (LongLeg.metric_pull h 1) x) y
  have h₂ := em 2 2
  have h₃ := em 3 3
  have hm := em 2 3
  simp [Rechart.pull_apply, Fin.sum_univ_four, LongLeg.radial_axes.jac_row,
    LongLeg.radial_axes.flip.jac_row, metricTable] at h₂ h₃ hm
  have hn := pow_ne_zero 2 (scale_pos (Φ i j p 2) (Φ i j p 3)).ne'
  refine ⟨mul_right_cancel₀ hn ?_, mul_right_cancel₀ hn ?_, mul_right_cancel₀ hn ?_⟩
  · rw [factor_mul]; linarith only [h₂]
  · rw [factor_mul]; linarith only [h₃]
  · linarith only [hm]

lemma conformal_rows {x y z w s : ℝ} (hx : x^2 + z^2 = s) (hy : y^2 + w^2 = s)
    (hz : x*y + z*w = 0) :
    x^2 + y^2 = s ∧ z^2 + w^2 = s ∧ x*z + y*w = 0 := by
  have he : (x^2 + y^2 - (z^2 + w^2))^2 + 4 * (x*z + y*w)^2 = 0 := by
    rw [show (x^2 + y^2 - (z^2 + w^2))^2 + 4 * (x*z + y*w)^2 =
      (x^2 + z^2 - (y^2 + w^2))^2 + 4 * (x*y + z*w)^2 by ring, hx, hy, hz]
    ring
  have h₁ : x^2 + y^2 - (z^2 + w^2) = 0 := by nlinarith [sq_nonneg (x*z + y*w)]
  exact ⟨by linarith, by linarith, by nlinarith⟩

theorem jac_rows (h : p ∈ Stereo.domain i j) :
    (jacMat (Φ i j) p 2 2)^2 + (jacMat (Φ i j) p 2 3)^2 = factor i j p ∧
    (jacMat (Φ i j) p 3 2)^2 + (jacMat (Φ i j) p 3 3)^2 = factor i j p ∧
    jacMat (Φ i j) p 2 2 * jacMat (Φ i j) p 3 2 +
      jacMat (Φ i j) p 2 3 * jacMat (Φ i j) p 3 3 = 0 :=
  conformal_rows (jac_columns h).1 (jac_columns h).2.1 (jac_columns h).2.2

theorem determinant_sq (h : p ∈ Stereo.domain i j) :
    determinant i j p ^ 2 = factor i j p ^ 2 := by
  obtain ⟨hx,hy,hz⟩ := jac_columns h
  let J := jacMat (Φ i j) p
  suffices (J 2 2 * J 3 3 - J 2 3 * J 3 2)^2 =
      (J 2 2 ^ 2 + J 3 2 ^ 2) * (J 2 3 ^ 2 + J 3 3 ^ 2) -
        (J 2 2 * J 2 3 + J 3 2 * J 3 3)^2 by
    unfold J at this
    rw [determinant, this, hx, hy, hz]; ring
  ring

lemma determinant_ne (h : p ∈ Stereo.domain i j) : determinant i j p ≠ 0 := by
  intro he
  have hz := determinant_sq h
  rw [he, zero_pow (by decide : 2 ≠ 0)] at hz
  exact (sq_pos_of_pos (factor_pos i j p)).ne hz

theorem Covector.norm_sq (ha : Covector a b) :
    Weight (fun i p => a i p ^ 2 + b i p ^ 2) := by
  intro i j p h
  obtain ⟨hx,hy,hz⟩ := jac_rows h
  dsimp only
  rw [(ha h).1, (ha h).2]
  linear_combination (a j (Φ i j p))^2 * hx + (b j (Φ i j p))^2 * hy +
    2 * a j (Φ i j p) * b j (Φ i j p) * hz

theorem Alternating.sq (hB : Alternating B) (h : p ∈ Stereo.domain i j) :
    B i p ^ 2 = factor i j p ^ 2 * B j (Φ i j p) ^ 2 := by
  rw [hB h, mul_pow, determinant_sq h]

lemma rotate_pair {x y z w s : ℝ} (hx : x^2 + z^2 = s) (hy : y^2 + w^2 = s)
    (hz : x*y + z*w = 0) (m a b : ℝ) :
    ((x*w-y*z)*m) * (y*a+w*b) = s * (x * (m*b) + z * (-(m*a))) ∧
    -(((x*w-y*z)*m) * (x*a+z*b)) = s * (y * (m*b) + w * (-(m*a))) := by
  constructor
  · linear_combination m*(x*b-z*a)*hy + m*(w*a-y*b)*hz
  · linear_combination m*(y*b-w*a)*hx + m*(z*a-x*b)*hz

theorem Alternating.rotate (hB : Alternating B) (ha : Covector a b)
    (h : p ∈ Stereo.domain i j) :
    B i p * b i p = factor i j p * (jacMat (Φ i j) p 2 2 * (B j (Φ i j p) * b j (Φ i j p)) +
      jacMat (Φ i j) p 3 2 * (-(B j (Φ i j p) * a j (Φ i j p)))) ∧
    -(B i p * a i p) = factor i j p * (jacMat (Φ i j) p 2 3 * (B j (Φ i j p) * b j (Φ i j p)) +
      jacMat (Φ i j) p 3 3 * (-(B j (Φ i j p) * a j (Φ i j p)))) := by
  obtain ⟨hx,hy,hz⟩ := jac_columns h
  rw [hB h, (ha h).1, (ha h).2]
  exact rotate_pair hx hy hz _ _ _

end Companion
end NullPenrose.ShearedFit.RN.Pulse.Development
