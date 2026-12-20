module

public import NullPenrose.ShearedComplete.PhysicalRigidity

/-!
# The local geometry at equality

The column divergence divided by the radius is constant along a radial
generator by the full vector momentum equation. Its trace at the graph
vanishes, so the connection of every level has zero tangential part.
Angular differentiation is local to the part of the sky below the graph.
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

lemma tproj_zero {U : Fin 2 → V3} {x v : V3} (F : Frame (U 0) (U 1) x)
    (h : project U v = 0) : tproj x v = 0 := by
  have he := F.decomp v
  have h0 : v ⬝ᵥ U 0 = 0 := congrFun h 0
  have h1 : v ⬝ᵥ U 1 = 0 := congrFun h 1
  rw [h0,h1,zero_smul,zero_smul,zero_add,zero_add] at he
  exact sub_eq_zero.mpr he

lemma jdiv_zero_cap {T : V3 → ℝ} (ht : Continuous T) {M : Base → V3}
    (hm : ContDiff ℝ 1 M) {s θ φ : ℝ} (hs : s < T (nVec θ φ))
    (hz : ∀ θ φ, s < T (nVec θ φ) → M (s,nVec θ φ) = 0) :
    jdiv M s θ φ = 0 := by
  have hd := divS_cap (contDiff_slice hm s) (contDiff_const (c := (0 : V3))) ht hz hs
  simp only [divS, fderiv_slice (hm.differentiable one_ne_zero _), fderiv_const_apply,
    _root_.zero_apply, zero_dotProduct, add_zero] at hd
  exact hd

lemma rescale_zero {f : ℝ → ℝ} {T a : ℝ} (ha : 0 < a)
    (hc : ContinuousOn f (Icc 0 T)) (ht : f T = 0)
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f ((s+a)⁻¹ * f s) s)
    {s : ℝ} (hs : s ∈ Icc 0 T) : f s = 0 := by
  let g (t : ℝ) := f t / (t+a)
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < t+a := add_pos_of_nonneg_of_pos ht ha
  have hg : ContinuousOn g (Icc s T) :=
    (hc.mono (Icc_subset_Icc_left hs.1)).div (continuous_id.add continuous_const).continuousOn
      (fun t ht => (hp t (hs.1.trans ht.1)).ne')
  have hdg (t : ℝ) (ht : t ∈ Ioo s T) : HasDerivAt g 0 t := by
    have hpos := hp t (hs.1.trans ht.1.le)
    refine ((hd t ⟨hs.1.trans_lt ht.1,ht.2⟩).div ((hasDerivAt_id' t).add_const a)
      hpos.ne').congr_deriv ?_
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hg hdg
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, g, ht, zero_div, zero_sub, eq_neg_iff_add_eq_zero,
    zero_add] at h
  exact (div_eq_zero_iff.mp h).resolve_right (hp s hs.1).ne'

namespace Physical.Radial

open Polar

variable {S : Physical} (h : S.Radial)
include h

lemma metric (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (E (S.X ω) s)ᵀ * E (S.X ω) s = (s + S.aC)^2 • (1 : M2) := by
  rw [h.coframe ω hs]
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [sq]

lemma shape (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    expansion (S.X ω) s = (s + S.aC)⁻¹ • (1 : M2) := by
  have hp := add_pos_of_nonneg_of_pos hs S.aC_pos
  rw [expansion, h.coframe ω hs, h.velocity ω hs, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.det_fin_two, adj] <;> field_simp

lemma theta (ω : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Matrix.trace (expansion (S.X ω) s) = 2 / (s + S.aC) := by
  simp [h.shape ω hs, Matrix.trace]
  ring

lemma connection_tan (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    tproj (nVec ω.1 ω.2) (S.W s (nVec ω.1 ω.2)) = 0 :=
  tproj_zero (axes_frame ω) (h.connection ω s hs)

lemma current_tan (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    tproj (nVec ω.1 ω.2) (S.Jm s (nVec ω.1 ω.2)) = 0 :=
  tproj_zero (axes_frame ω) (h.current ω hs)

lemma terminal_jet (Q : Trial) (ω : ℝ × ℝ) :
    (S.comparison Q).d ω (S.X ω).T = 0 := by
  let G := S.comparison Q
  have hg : G.slopeU ω = 0 := by
    rw [show G.slopeU ω = _ from S.slope_projection Q ω, h.grad_zero]
    simp [Turn.vec,project]
  have hj : jump (G.ray ω) = 0 := h.zero_jump Q ω
  change G.d ω (G.ray ω).X.T = 0
  rw [GraphCoframe.d, ite_eq_left le_rfl]
  funext i
  rw [G.innerJet_T, hj, GraphCoframe.outerJet, hg]
  simp

lemma terminal_columns (ω : ℝ × ℝ) : L (S.d ω (S.X ω).T) = 0 := by
  let Q := S.solution.trial
  apply (Turn.vec_eq_zero (Q.angle ω) _).mp
  rw [← S.inner_columns _ ω le_rfl, h.terminal_jet]
  ext i
  fin_cases i <;> simp [L]

lemma columns_deriv (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (S.X ω).T) (i : Fin 2) :
    HasDerivAt (fun t => L (S.d ω t) i) ((s + S.aC)⁻¹ * L (S.d ω s) i) s := by
  have he (t : ℝ) (ht : t ∈ Ioo 0 (S.X ω).T) :
      P (E (S.X ω) t) (components S.W ω t) = 0 := by
    rw [P_eq, h.connection ω t (Ioo_subset_Icc_self ht), Matrix.mulVec_zero]
  have hv := S.vector_equation ω hs i
  rw [plusForm, he s hs, add_zero, h.current ω (Ioo_subset_Icc_self hs), P_eq,
    Matrix.mulVec_zero, Pi.zero_apply, sub_zero, h.shape ω hs.1.le, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hv
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  rw [derivativeForm, he t ht, sub_zero]

lemma columns_zero (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    L (S.d ω s) = 0 := by
  ext i
  have hc : Continuous (fun t => L (S.d ω t) i) := by
    have hc := (S.columns_C1.continuous.comp
      (continuous_id.prodMk (continuous_const (y := nVec ω.1 ω.2)))).dotProduct
        (continuous_const (y := axes ω i))
    exact hc.congr (fun t => congrFun (S.columns_eq ω t) i)
  exact rescale_zero S.aC_pos hc.continuousOn (congrFun (h.terminal_columns ω) i)
    (fun _ ht => h.columns_deriv ω ht i) hs

lemma relative_zero (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    S.fitted.H (s,nVec ω.1 ω.2) = 0 := by
  have he : project (axes ω) (Screen.columns S.C (s,nVec ω.1 ω.2)) = 0 :=
    (funext fun i => Screen.columns_jet S.C_C2 s (axes_frame ω) i).trans
      (h.columns_zero ω hs)
  change Screen.flux _ _ _ (Screen.columns S.C (s,nVec ω.1 ω.2)) = 0
  rw [Screen.flux, tproj_zero (axes_frame ω) he, map_zero]
  simp [tproj]

lemma torsion_zero (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (S.X ω).T) :
    S.fitted.J S.fitted.torsion (s,nVec ω.1 ω.2) = 0 := by
  change Screen.star _ _ _ (S.W s (nVec ω.1 ω.2)) = 0
  rw [Screen.star, h.connection_tan ω hs]
  have he (M : Endo) : Screen.trans M 0 = 0 := by
    ext i
    simp [Screen.trans]
  simp [Screen.flux,he,tproj]

end Physical.Radial


end

end NullPenrose.ShearedFit
