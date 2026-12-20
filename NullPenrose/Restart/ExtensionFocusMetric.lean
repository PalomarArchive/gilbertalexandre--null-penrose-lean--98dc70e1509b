module

public import NullPenrose.Restart.ExtensionFocusScale

/-!
# Conformal variation of angular entries

The construction is smooth in the ambient coordinates and preserves the
normalization of a null coordinate leg and its affine parameter.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData GaugeData.Leg

namespace ExtensionFocus

set_option maxHeartbeats 500000

variable {u v i j : Index} {G : Mat} {H : Index → Mat}
  {g : Coord → Mat} {p : Coord} {Ω : Set Coord} {f : Coord → ℝ}

def conformal (u v : Index) (g : Coord → Mat) (f : Coord → ℝ) (p : Coord) : Mat :=
  scale u v (Real.exp (2 * f p)) (g p)

abbrev vary := conformal 0 1

lemma eq_of_zero (hz : f p = 0) : conformal u v g f p = g p := by
  ext i j
  simp [conformal,scale,hz]

lemma pdM_fixed (k : Index) (h : ¬(i ∈ screen u v ∧ j ∈ screen u v)) :
    pdM (conformal u v g f) p k i j = pdM g p k i j := by
  simp [pdM,conformal,scale,h]

variable (hg : matrixSmooth g) (hf : ContDiff ℝ ∞ f)
include hg hf

theorem smooth (u v : Index) : matrixSmooth (conformal u v g f) := by
  intro i j
  by_cases h : i ∈ screen u v ∧ j ∈ screen u v
  · simp only [conformal,scale,Matrix.of_apply,ite_eq_left h]
    exact (contDiff_const.mul hf).exp.mul (hg i j)
  simp only [conformal,scale,Matrix.of_apply,ite_eq_right h]
  exact hg i j

theorem pdM_scaled (p : Coord) (k : Index) (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    pdM (conformal u v g f) p k i j =
      Real.exp (2 * f p) * (pdM g p k i j + 2 * pd k f p * g p i j) := by
  have he : Directional p k (fun z => Real.exp (2 * f z))
      (Real.exp (2 * f p) * (2 * pd k f p)) := by
    simpa only [Directional,update_eq_self] using
      ((HasDerivAt.const_mul 2 (pd_spec hf p k)).exp)
  have hd := (he.mul (Directional.of_smooth (hg i j) k)).pd_eq
  simp only [pdM,Matrix.of_apply,conformal,scale_eq _ _ hi hj,hd]
  ring

omit hg hf

theorem frame (B : ExtensionMomentum.Frame g Ω) (hf : ContDiff ℝ ∞ f) :
    ExtensionMomentum.Frame (vary g f) Ω where
  smooth := smooth B.smooth hf 0 1
  symmetric q := scale_symm 0 1 _ (B.symmetric q)
  through := B.through
  axis := B.axis
  block q hq := scale_block (B.block q hq) (Real.exp_ne_zero _)
  affine q hq := (pdM_fixed 0 (by simp [not_v])).trans (B.affine q hq)

theorem Axis.conformal (A : Axis u v g Ω) (hf : ContDiff ℝ ∞ f) :
    Axis u v (conformal u v g f) Ω where
  smooth := ExtensionFocus.smooth A.smooth hf u v
  through := A.through
  jet q hq := {
    toNullBlock := scale_block (A.jet q hq).toNullBlock (Real.exp_ne_zero _)
    symmetric := by
      intro k
      ext i j
      rw [Matrix.transpose_apply]
      by_cases h : i ∈ screen u v ∧ j ∈ screen u v
      · rw [pdM_scaled A.smooth hf _ _ h.2 h.1,pdM_scaled A.smooth hf _ _ h.1 h.2,
          ((A.jet q hq).symmetric k).apply i j,(A.jet q hq).symm.apply i j]
      rw [pdM_fixed _ h,pdM_fixed _ (mt And.symm h),((A.jet q hq).symmetric k).apply i j]
    along_u := fun k hk i => (pdM_fixed k (by simp [not_u])).trans ((A.jet q hq).along_u k hk i)
    along_v := fun k hk i => (pdM_fixed k (by simp [not_v])).trans ((A.jet q hq).along_v k hk i)
  }
  affine q hq := (pdM_fixed u (by simp [not_v])).trans (A.affine q hq)

end ExtensionFocus

end NullPenrose.ShearedFit.RN.Pulse.Development
