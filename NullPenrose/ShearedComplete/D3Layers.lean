module

public import NullPenrose.ShearedComplete.D3Equality
public import NullPenrose.ShearedComplete.D3Residual

/-!
# Smooth complete ends with finitely many moving cuts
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


/-- A finite family of moving graphs. Each correction is switched on below
its graph and joins continuously. No ordering between the graphs is needed.
On one graph, the factorization follows by integrating the derivative of the
difference of the two smooth branches from the seam. -/
structure Layers where
  B : Residual
  n : ℕ
  P : Fin n → Shape

namespace Layers

variable (A : Layers)

def step (P : Shape) (s : ℝ) (x : V3) : Endo :=
  (max 0 (P.T x-s)) • P.D s x

def C (u : V3 → ℝ) (s : ℝ) (x : V3) : Endo :=
  A.B.C u s x + ∑ i, step (A.P i) s x

def col (u : V3 → ℝ) (ω : Angle) (s : ℝ) :=
  L (Momentum.jet (axes ω) (sky ω) (A.C u s))

def RegularAt (x : V3) (s : ℝ) : Prop :=
  ∀ i, s ≠ (A.P i).T x

end Layers

/-- Angular realization of a complete datum. The angular columns at the
cuts themselves are immaterial, provided the momentum flux is matched. -/
structure Layered extends Complete where
  atlas : Layers
  cuts : ∀ ω i, (atlas.P i).T (sky ω) ∈ (X ω).cuts
  realize : ∀ ω s, 0 ≤ s →
    Represents (axes ω) (sky ω) (atlas.C u s (sky ω)) ((X ω).M s)
  jet : ∀ ω s, 0 < s → s ∉ (X ω).cuts → columns ω s = atlas.col u ω s



def D3Smooth.layered (S : D3Smooth) : Layered where
  toComplete := S.toComplete
  atlas := ⟨S.B,0,Fin.elim0⟩
  cuts _ i := Fin.elim0 i
  realize ω s hs := by
    simpa [Layers.C] using S.realize ω s hs
  jet ω s hs _ := by
    have he : (Layers.mk S.B 0 Fin.elim0).C S.u s = S.B.C S.u s := by
      funext x
      simp [Layers.C]
    rw [Layers.col,he,S.jet ω s hs.le]
    rfl

namespace Layers

variable (A : Layers) {u : V3 → ℝ} {s : ℝ} {x : V3}

lemma C_fixed (hu : ContDiff ℝ 2 u) (s : ℝ) :
    Continuous (A.C u s) := by
  refine (A.B.C_fixed hu s).continuous.add (continuous_finsetSum _ ?_)
  intro i _
  exact (continuous_const.max ((A.P i).time.continuous.sub continuous_const)).smul
    ((A.P i).smooth.continuous.comp (continuous_const.prodMk continuous_id))

def branch (u : V3 → ℝ) (x : V3) (s : ℝ) (y : V3) :=
  A.B.C u s y + ∑ i, if s < (A.P i).T x then
    ((A.P i).T y - s) • (A.P i).D s y else 0

lemma smooth_branch (hu : ContDiff ℝ 2 u) (x : V3) (s : ℝ) :
    ContDiff ℝ 2 (A.branch u x s) := by
  refine (A.B.C_fixed hu s).add (ContDiff.sum ?_)
  intro i _
  by_cases ht : s < (A.P i).T x
  · simp only [ht,ite_true]
    exact ((A.P i).time.sub contDiff_const).smul
      ((A.P i).smooth.comp (contDiff_const.prodMk contDiff_id))
  · simp only [ht,ite_false]
    exact contDiff_const


lemma branch_near (h : A.RegularAt x s) :
    A.C u s =ᶠ[𝓝 x] A.branch u x s := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i, step (A.P i) s y = if s < (A.P i).T x then
      ((A.P i).T y - s) • (A.P i).D s y else 0 := by
    rw [eventually_all]
    intro i
    rcases lt_or_gt_of_ne (h i) with hi|hi
    · filter_upwards [(A.P i).time.continuous.continuousAt.eventually (Ioi_mem_nhds hi)]
        with y hy
      rw [step,max_eq_right (sub_nonneg.mpr (le_of_lt hy)),ite_eq_left hi]
    · filter_upwards [(A.P i).time.continuous.continuousAt.eventually (Iio_mem_nhds hi)]
        with y hy
      rw [step,max_eq_left (sub_nonpos.mpr (le_of_lt hy)),ite_eq_right hi.not_gt,zero_smul]
  filter_upwards [he] with y hy
  rw [C,branch]
  simp only [hy]

lemma differentiable (hu : ContDiff ℝ 2 u) (h : A.RegularAt x s) :
    DifferentiableAt ℝ (A.C u s) x :=
  ((A.smooth_branch hu x s).differentiable (by norm_num) x).congr_of_eventuallyEq
    (A.branch_near h)


lemma col_turn (hu : ContDiff ℝ 2 u) (Z : Test uncharged) (ω : Angle)
    (h : A.RegularAt (sky ω) s) :
    L (Momentum.jet (Z.basis ω) (sky ω) (A.C u s)) =
      Turn.vec (Z.angle ω) (A.col u ω s) := by
  have hc : ContDiff ℝ 2 (fun p : Base => A.branch u (sky ω) s p.2) :=
    (A.smooth_branch hu (sky ω) s).comp contDiff_snd
  have hh : ∀ U, Momentum.jet U (sky ω) (A.C u s) =
      Momentum.jet U (sky ω) (A.branch u (sky ω) s) := by
    intro U
    funext i
    simp only [Momentum.jet, (A.branch_near h (u := u)).fderiv_eq]
  rw [col,hh,hh]
  exact Turn.jet_turn (Z.angle ω) (axes_frame ω) hc 0

lemma col_tail (u : V3 → ℝ) (ω : Angle) :
    ∀ᶠ t in atTop, A.col u ω t = A.B.col u ω t := by
  have he : ∀ᶠ t in atTop, ∀ i, (A.P i).T (sky ω) < t :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [he] with t ht
  have hh : A.RegularAt (sky ω) t := fun i => (ht i).ne'
  have hb : A.branch u (sky ω) t = A.B.C u t := by
    funext y
    simp [branch,fun i => (ht i).not_gt]
  have ha := (A.branch_near (u := u) hh).fderiv_eq (𝕜 := ℝ)
  rw [hb] at ha
  rw [col,Residual.col]
  congr 1
  funext i
  simp only [Momentum.jet,ha]

end Layers


namespace Layered

variable (S : Layered)

lemma regularAt (ω : Angle) {s : ℝ} (hn : s ∉ (S.X ω).cuts) :
    S.atlas.RegularAt (sky ω) s := by
  intro i he
  exact hn (he.symm ▸ S.cuts ω i)

lemma initial : Continuous fun ω => (S.X ω).ρ 0 := by
  have hh : (fun ω => (S.X ω).ρ 0) = fun ω =>
      (block (axes ω) (S.atlas.C S.u 0 (sky ω))).det := by
    funext ω
    rw [(S.realize ω 0 le_rfl).matrix,← D3Ray.M_det]
    simp [adj,Matrix.det_fin_two]
    ring
  rw [hh]
  have hc := continuous_eθ
  have hd := continuous_eφ
  have hC : Continuous (fun ω => S.atlas.C S.u 0 (sky ω)) :=
    (S.atlas.C_fixed S.delay 0).comp continuous_nVec
  simp only [Matrix.det_fin_two, block, axes, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact (((hC.clm_apply hc).dotProduct hc).mul ((hC.clm_apply hd).dotProduct hd)).sub
    (((hC.clm_apply hd).dotProduct hc).mul ((hC.clm_apply hc).dotProduct hd))


lemma slow : S.toComplete.Slow := by
  obtain ⟨C,hp,hC⟩ := S.atlas.B.col_bound S.delay
  intro ω i
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (show Tendsto (fun t : ℝ => C/t) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0:ℝ),(S.X ω).past,S.atlas.col_tail S.u ω]
    with t ht hn he
  rw [S.jet ω t ht hn,he,Real.norm_eq_abs,abs_div,abs_of_pos ht]
  exact div_le_div_of_nonneg_right (hC ω t ht.le i) ht.le

end Layered

end RN


end

end NullPenrose.ShearedFit
