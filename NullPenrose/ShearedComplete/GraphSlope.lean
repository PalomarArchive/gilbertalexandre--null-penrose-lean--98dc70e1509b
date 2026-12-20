module

public import NullPenrose.ShearedComplete.PencilExtension

/-!
# The moving graph factor from its radial derivative

The factor multiplying the signed distance to the terminal graph is a
one-dimensional average of a derivative. This gives a regular ambient
representative of the exact difference quotient, including on the graph.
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

section Integral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞}

lemma radial_smooth {f : Base → F} (h : ContDiff ℝ (k+1 : WithTop ℕ∞) f) :
    ContDiff ℝ k (radial f) :=
  (h.fderiv_right le_rfl).clm_apply contDiff_const

lemma segment_smooth {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H → ℝ → F} (hf : ContDiff ℝ k f.uncurry) :
    ContDiff ℝ k (fun x => ∫ t in (0:ℝ)..1, f x t) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact contDiffOn_univ.mp (ContDiffOn.parametric_integral (n := k) (μ := volume)
    (f := f) isOpen_univ isCompact_Icc Ioc_subset_Icc_self hf.contDiffOn
    measure_Ioc_lt_top.ne)

/-- The radial segment at a fixed angle, with t=0 at the graph and t=1 at s. -/
def segment (T : V3 → ℝ) (z : Base) (t : ℝ) : Base :=
  (T z.2 + (z.1 - T z.2) * t,z.2)

lemma smooth_segment {T : V3 → ℝ} (hT : ContDiff ℝ k T) :
    ContDiff ℝ k (segment T).uncurry := by
  have ht : ContDiff ℝ k (fun p : Base × ℝ => T p.1.2) :=
    hT.comp (contDiff_snd.comp contDiff_fst)
  exact (ht.add (((contDiff_fst.comp contDiff_fst).sub ht).mul contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_fst)

def graphSlope (F : Base → Endo) (T : V3 → ℝ) (s : ℝ) (x : V3) : Endo :=
  ∫ t in (0:ℝ)..1, radial F (segment T (s,x) t)

lemma graphSlope_smooth {f : Base → Endo} {T : V3 → ℝ} (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 2 T) : ContDiff ℝ 2 (graphSlope f T).uncurry :=
  segment_smooth (k := 2) (f := fun z t => radial f (segment T z t))
    ((radial_smooth (k := 2) hf).comp (smooth_segment (k := 2) hT))

lemma graphSlope_eq {f : Base → Endo} (hf : ContDiff ℝ 3 f) (T : V3 → ℝ)
    (s : ℝ) (x : V3) : (s - T x) • graphSlope f T s x = f (s,x) - f (T x,x) := by
  have hc : Continuous (segment T (s,x)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
  have hd (t : ℝ) : HasDerivAt (fun v => f (segment T (s,x) v))
      ((s - T x) • radial f (segment T (s,x) t)) t := by
    have h := (((hasDerivAt_id' t).const_mul (s-T x)).const_add (T x))
    have hg : HasDerivAt (fun a => f (a,x)) (radial f (segment T (s,x) t))
        (T x + (s - T x) * t) := radial_deriv (hf.differentiable (by norm_num) _)
    rw [mul_one] at h
    exact hg.scomp t h
  have hi := ((continuous_const (y := s - T x)).smul
    ((radial_smooth (k := 2) hf).continuous.comp hc)).intervalIntegrable (μ := volume) 0 1
  rw [graphSlope, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp [segment]

end Integral


end

end NullPenrose.ShearedFit
