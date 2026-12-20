module

public import NullPenrose.ShearedComplete.MetricMatter

/-!
# A smooth anisotropic screen with strict focusing

In a meridional frame the squared stretches are
16+8d−cos²(θ)d² and 16+8d−d², where d=s−1. The ambient metric is a
polynomial, including where meridional axes are undefined. The terminal
values and affine normalization agree in all directions.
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


namespace AxisSheet

def vertical : Endo := LinearMap.toContinuousLinearMap {
  toFun := fun v => ![0,0,v 2]
  map_add' := fun _ _ => by ext i; fin_cases i <;> simp
  map_smul' := fun _ _ => by ext i; fin_cases i <;> simp
}

lemma vertical_apply (v : V3) : vertical v = ![0,0,v 2] := rfl

def form (a b : ℝ) : Endo :=
  a • ContinuousLinearMap.id ℝ V3 + b • vertical

def diag (a b : ℝ) : M2 := !![a,0;0,b]

def g (k s : ℝ) : ℝ := 16 + 8 * (s-1) - k * (s-1)^2
def v (k s : ℝ) : ℝ := 8 - 2*k*(s-1)
def a (k : ℝ) : ℝ := -2*k

def q (z : Base) : Endo := form (g 1 z.1) ((z.1-1)^2)

lemma q_smooth : ContDiff ℝ 4 q := by
  unfold q form g
  fun_prop

lemma block_form (ω : ℝ × ℝ) (a b : ℝ) :
    block (axes ω) (form a b) = diag (a + b*(sin ω.1)^2) a := by
  rw [form,block_add,block_smul,block_smul,block_identity (axes_frame ω)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,diag,vertical_apply,axes,eθ,eφ,dotProduct,Fin.sum_univ_three,sq]

lemma block_q (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock q ω s = diag (g (cos ω.1 ^ 2) s) (g 1 s) := by
  rw [skyBlock,q,block_form,Real.sin_sq]
  dsimp only [g]
  congr 1
  ring

lemma radial_form {f g : ℝ → ℝ} {s c d : ℝ} (x : V3)
    (hf : HasDerivAt f c s) (hg : HasDerivAt g d s) :
    radial (fun z : Base => form (f z.1) (g z.1)) (s,x) = form c d := by
  have hd := (hf.smul_const (ContinuousLinearMap.id ℝ V3)).add (hg.smul_const vertical)
  have hf' : DifferentiableAt ℝ (fun z : Base => f z.1) (s,x) :=
    hf.differentiableAt.comp (s,x) (f := Prod.fst) differentiableAt_fst
  have hg' : DifferentiableAt ℝ (fun z : Base => g z.1) (s,x) :=
    hg.differentiableAt.comp (s,x) (f := Prod.fst) differentiableAt_fst
  have hm : DifferentiableAt ℝ (fun z : Base => form (f z.1) (g z.1)) (s,x) :=
    (hf'.smul (differentiableAt_const (ContinuousLinearMap.id ℝ V3))).add
      (hg'.smul (differentiableAt_const vertical))
  exact (radial_deriv hm).unique hd

lemma radial_q : radial q = fun z : Base => form (v 1 z.1) (2*(z.1-1)) := by
  funext z
  rcases z with ⟨s,x⟩
  have h := (hasDerivAt_id' s).sub_const 1
  refine radial_form (f := g 1) (g := fun t => (t-1)^2) x ?_ ?_
  · refine ((((h.const_mul 8).const_add 16).sub ((h.pow 2).const_mul 1))).congr_deriv ?_
    unfold v
    ring
  · exact (h.pow 2).congr_deriv (by ring)

lemma second_q : radial (radial q) = fun _ : Base => form (a 1) 2 := by
  rw [radial_q]
  funext z
  rcases z with ⟨s,x⟩
  have h := (hasDerivAt_id' s).sub_const 1
  refine radial_form (f := v 1) (g := fun t => 2*(t-1)) x ?_ ?_
  · exact ((h.const_mul (2*1)).const_sub 8).congr_deriv (by unfold a; ring)
  · exact (h.const_mul 2).congr_deriv (by ring)

lemma block_velocity (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock (radial q) ω s = diag (v (cos ω.1 ^ 2) s) (v 1 s) := by
  rw [skyBlock,radial_q,block_form,Real.sin_sq]
  dsimp only [v]
  congr 1
  ring

lemma block_acceleration (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock (radial (radial q)) ω s = diag (a (cos ω.1 ^ 2)) (a 1) := by
  rw [skyBlock,second_q,block_form,Real.sin_sq]
  dsimp only [a]
  congr 1
  ring


lemma g_pos {k s : ℝ} (hk : k ∈ Icc 0 1) (hs : s ∈ Icc 0 1) : 0 < g k s := by
  have h1 : (s-1)^2 ≤ 1 := by nlinarith [hs.1,hs.2]
  have h2 := (mul_le_mul_of_nonneg_right hk.2 (sq_nonneg (s-1))).trans (by rw [one_mul])
  unfold g
  linarith [hs.1]

lemma v_pos {k s : ℝ} (hk : k ∈ Icc 0 1) (hs : s ∈ Icc 0 1) : 0 < v k s := by
  unfold v
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*k by linarith [hk.1])
    (sub_nonpos.mpr hs.2)]

lemma meridian (ω : ℝ × ℝ) : cos ω.1 ^ 2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,Real.cos_sq_le_one _⟩

lemma azimuth : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩

lemma det_diag (x y : ℝ) : (diag x y).det = x*y := by simp [diag,Matrix.det_fin_two]

lemma trace_diag (x y : ℝ) : Matrix.trace (diag x y) = x+y := by simp [diag,Matrix.trace]


def metric : ScreenMetric where
  T _ := 1
  R _ := 4
  q := q
  time := contDiff_const
  size := contDiff_const
  smooth := q_smooth
  hT _ _ := zero_lt_one
  hR _ _ := by norm_num
  symmetric ω s _ := by
    rw [block_q]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  det_pos ω s hs := by
    rw [block_q,det_diag]
    exact mul_pos (g_pos (meridian ω) hs) (g_pos azimuth hs)
  tr_pos ω s hs := by
    rw [block_q,trace_diag]
    exact add_pos (g_pos (meridian ω) hs) (g_pos azimuth hs)
  graph ω := by
    rw [block_q]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [diag,g]
  normalized ω := by
    rw [block_velocity,trace_diag]
    norm_num [v]

end AxisSheet


end

end NullPenrose.ShearedFit
