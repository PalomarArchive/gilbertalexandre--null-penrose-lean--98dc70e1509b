module

public import NullPenrose.Restart.PulseMetric

/-!
# Lorentzian signature on an open neighborhood of the sheet
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Fit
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


open NullPenrose.ChargedPenrose NullPenrose.ShearedComplete

open scoped ContDiff

namespace Pulse

namespace Development

open RadialChart

open Component Stereo

def Lorentzian (g : Mat) : Prop :=
  ∃ C : Mat, C.det ≠ 0 ∧ Cᵀ * minkowski * C = g

namespace Stereo

/-- Null coframe with a triangular square root for the angular block. -/
def frame (l b c r t v : ℝ) : Mat :=
  !![(1-l)/2,1,-b,-c; -(1+l)/2,1,-b,-c; 0,0,r,t; 0,0,0,v]

theorem frame_det (l b c r t v : ℝ) : (frame l b c r t v).det = r*v := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [Matrix.det_fin_three,frame,Fin.succAbove,Matrix.submatrix_apply]
  ring

theorem frame_pull (l b c r t v : ℝ) :
    (frame l b c r t v)ᵀ * minkowski * frame l b c r t v =
      slots l b c (r^2) (r*t) (t^2+v^2) := by
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_four,transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [frame,minkowski,slots] <;> ring

theorem signature {l b c e f h : ℝ} (he : 0 < e) (hq : 0 < e*h-f^2) :
    Lorentzian (slots l b c e f h) := by
  have hp : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  have hv : 0 < h-(f/Real.sqrt e)^2 := by
    rw [div_pow,Real.sq_sqrt he.le,sub_pos,div_lt_iff₀ he]
    linarith
  refine ⟨frame l b c (Real.sqrt e) (f/Real.sqrt e) (Real.sqrt (h-(f/Real.sqrt e)^2)),?_,?_⟩
  · rw [frame_det]
    exact (mul_pos hp (Real.sqrt_pos.mpr hv)).ne'
  · rw [frame_pull,Real.sq_sqrt he.le,Real.sq_sqrt hv.le,mul_div_cancel₀ _ hp.ne',
      add_sub_cancel]

end Stereo

namespace Fields

variable (F : Fields) (s x d : ℝ)

theorem chart_shape (p : Coord) :
    let M := F.chart x d p
    M = slots (M 0 0) (M 0 2) (M 0 3) (M 2 2) (M 2 3) (M 3 3) := by
  unfold chart components
  dsimp only
  rw [ev_covariant]
  rfl

theorem chart_at :
    F.chart x d (o s) = metricTable 0 (F.area (0,x) s) := by
  rw [F.chart_eq s,(F.accurate s x d).val,F.chart_value]
  rfl

theorem chart_pd :
    pdM (F.chart x d) (o s) = (F.coefficients (0,x) s d).dg := by
  rw [F.chart_eq s,(F.accurate s x d).d,F.chart_first]

theorem signature :
    ∀ᶠ p in 𝓝 (o s), Lorentzian (F.chart x d p) := by
  have hc (i j) := (F.chart_smooth x d i j).continuous
  have he : ∀ᶠ p in 𝓝 (o s), 0 < F.chart x d p 2 2 :=
    (hc 2 2).continuousAt.tendsto.eventually (lt_mem_nhds (by
      change 0 < F.chart x d (o s) 2 2
      rw [F.chart_at]
      exact F.area_pos _ _))
  have hq : ∀ᶠ p in 𝓝 (o s),
      0 < F.chart x d p 2 2 * F.chart x d p 3 3 - F.chart x d p 2 3 ^ 2 :=
    (((hc 2 2).mul (hc 3 3)).sub ((hc 2 3).pow 2)).continuousAt.tendsto.eventually
      (lt_mem_nhds (by
        change 0 < F.chart x d (o s) 2 2 * F.chart x d (o s) 3 3 - F.chart x d (o s) 2 3 ^ 2
        rw [F.chart_at]
        change 0 < F.area (0,x) s * F.area (0,x) s - 0^2
        simpa using mul_pos (F.area_pos (0,x) s) (F.area_pos (0,x) s)))
  filter_upwards [he,hq] with p hp hp'
  rw [F.chart_shape]
  exact Stereo.signature hp hp'

end Fields

end Development

end Pulse

end RN


end

end NullPenrose.ShearedFit
