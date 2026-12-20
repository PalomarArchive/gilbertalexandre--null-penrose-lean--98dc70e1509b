module

public import NullPenrose.Restart.CornerActualLegBlock
public import NullPenrose.Restart.CornerStereoAmbient

/-!
# Positive definiteness of the screen in a Lorentzian null block
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open RadialChart (minkowski)

theorem minkowski_pair (v w : Spacetime) :
    pair minkowski v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := by
  simp [RadialChart.pair,minkowski,mulVec,dotProduct,Fin.sum_univ_four]

theorem spacelike_of_orthogonal {v w : Spacetime} (hv : pair minkowski v v < 0)
    (ho : pair minkowski v w = 0) (hw : w ≠ 0) :
    0 < pair minkowski w w := by
  rw [minkowski_pair] at hv ho ⊢
  by_contra! hs
  have h₀ : w 0 = 0 := by
    by_contra hn
    have h₁ := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn) hv
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (v 0)) hs
    have he := congrArg (fun y => 2 * v 0 * w 0 * y) ho
    linarith only [h₁,h₂,he,sq_nonneg (v 0 * w 1 - w 0 * v 1),
      sq_nonneg (v 0 * w 2 - w 0 * v 2),sq_nonneg (v 0 * w 3 - w 0 * v 3)]
  rw [h₀] at hs
  have h₁ : w 1 = 0 := by nlinarith [sq_nonneg (w 2),sq_nonneg (w 3)]
  have h₂ : w 2 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 3)]
  have h₃ : w 3 = 0 := by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]
  apply hw
  funext i
  fin_cases i <;> assumption

theorem angular_positive_of_lorentzian {G : Mat} (h : NullBlock 1 0 G)
    (hL : Lorentzian G) : Stereo.AngularPositive G := by
  obtain ⟨C,hC,he⟩ := hL
  have hm (v w : Spacetime) :
      pair minkowski (C *ᵥ v) (C *ᵥ w) = pair G v w := by
    rw [← he,RadialChart.pair,RadialChart.pair,← mulVec_mulVec,← mulVec_mulVec,
      dotProduct_mulVec v,vecMul_transpose]
  intro w h₀ h₁ hw
  have ht (v : Spacetime) : pair G (e 0 + e 1) v = -(v 1) + -(v 0) := by
    rw [← generator h,← transverse h]
    exact add_dotProduct _ _ _
  rw [← hm]
  refine spacelike_of_orthogonal (v := C *ᵥ (e 0 + e 1)) ?_ ?_ ?_
  · rw [hm,ht]
    norm_num [e]
  · rw [hm,ht,h₀,h₁]
    ring
  · intro hz
    exact hw (mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det C).mpr
      (isUnit_iff_ne_zero.mpr hC)) (hz.trans (mulVec_zero C).symm))


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph
