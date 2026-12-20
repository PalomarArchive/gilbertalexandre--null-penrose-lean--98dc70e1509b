module

public import NullPenrose.ShearedComplete.PolarMatter

/-!
# Parallel coframes on a finite interval

A smooth matrix field in fixed polar axes suffices. The second optical
identity follows by differentiating absence of twist. In particular, the
second derivative has no additional symmetry hypothesis.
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

lemma ofPM_decompose (M : M2) : ofPM (plus M) (minus M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofPM,plus,minus] <;> ring

lemma deriv_pair {f g : ℝ → ℝ} {a b s : ℝ} (hf : HasDerivAt f a s)
    (hg : HasDerivAt g b s) : HasDerivAt (fun t => (⟨f t,g t⟩ : ℂ)) (⟨a,b⟩ : ℂ) s := by
  simp only [Complex.mk_eq_add_mul_I]
  exact hf.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I)

lemma deriv_plus {M : ℝ → M2} {D : M2} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) s) :
    HasDerivAt (fun t => plus (M t)) (plus D) s :=
  deriv_pair (((h 0 0).add (h 1 1)).div_const 2) (((h 1 0).sub (h 0 1)).div_const 2)

lemma deriv_minus {M : ℝ → M2} {D : M2} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => M t i j) (D i j) s) :
    HasDerivAt (fun t => minus (M t)) (minus D) s :=
  deriv_pair (((h 0 0).sub (h 1 1)).div_const 2) (((h 1 0).add (h 0 1)).div_const 2)

lemma cont_plus {M : ℝ → M2} (h : ∀ i j, Continuous fun t => M t i j) :
    Continuous fun t => plus (M t) := by
  simp only [plus, Complex.mk_eq_add_mul_I]
  fun_prop (disch := exact h _ _)

lemma cont_minus {M : ℝ → M2} (h : ∀ i j, Continuous fun t => M t i j) :
    Continuous fun t => minus (M t) := by
  simp only [minus, Complex.mk_eq_add_mul_I]
  fun_prop (disch := exact h _ _)

def pairing (M N : M2) : ℂ :=
  (starRingEnd ℂ) (plus M) * plus N - (starRingEnd ℂ) (minus M) * minus N

lemma pairing_skew (M N : M2) :
    (N * adj M) 1 0 - (N * adj M) 0 1 = 2 * (pairing M N).im := by
  have h := product_twist (plus M) (minus M) (plus N) (minus N)
  rw [ofPM_decompose,ofPM_decompose] at h
  exact h

lemma pairing_trace (M N : M2) :
    (N * adj M) 0 0 + (N * adj M) 1 1 = 2 * (pairing M N).re := by
  have h := product_trace (plus M) (minus M) (plus N) (minus N)
  rw [ofPM_decompose,ofPM_decompose] at h
  exact h

lemma pairing_self (M : M2) : (pairing M M).im = 0 := by simp [pairing,mul_comm]

lemma pairing_symm {M N : M2} (hm : 0 < M.det)
    (hn : (N * inverse M) 1 0 = (N * inverse M) 0 1) : (pairing M N).im = 0 := by
  rw [inverse, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul] at hn
  have he := mul_left_cancel₀ (inv_ne_zero hm.ne') hn
  linarith only [pairing_skew M N,he]

/-- Matter density from the radial Ricci contraction of a parallel coframe. -/
def focusing (M N : M2) : ℝ := -Matrix.trace (N * inverse M) / 2

lemma pairing_focus (M N : M2) (hm : 0 < M.det) :
    (pairing M N).re = -(focusing M N * M.det) := by
  rw [focusing,inverse,Matrix.mul_smul,Matrix.trace,Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_add, pairing_trace]
  field_simp

lemma pairing_deriv {M N : ℝ → M2} {s : ℝ} {D : M2}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (N s i j) s)
    (hN : ∀ i j, HasDerivAt (fun t => N t i j) (D i j) s) :
    HasDerivAt (fun t => pairing (M t) (N t)) (pairing (N s) (N s) + pairing (M s) D) s := by
  have h := (((deriv_plus hM).star.mul (deriv_plus hN)).sub
    ((deriv_minus hM).star.mul (deriv_minus hN)))
  exact h.congr_deriv (by simp only [pairing, Complex.star_def]; ring)

/-- Primitive matrix data on a finite generator. No continuation is supplied. -/
structure Pencil where
  T : ℝ
  R : ℝ
  M : ℝ → M2
  V : ℝ → M2
  A : ℝ → M2
  time : 0 < T
  size : 0 < R
  dM : ∀ s i j, HasDerivAt (fun t => M t i j) (V s i j) s
  dV : ∀ s i j, HasDerivAt (fun t => V t i j) (A s i j) s
  cont : ∀ i j, Continuous fun t => A t i j
  orientation : ∀ s ∈ Icc 0 T, 0 < (M s).det
  gauge : M T = R • (1 : M2)
  norm : Matrix.trace (V T) = 2
  parallel : ∀ s ∈ Ioo 0 T, (V s * inverse (M s)) 1 0 = (V s * inverse (M s)) 0 1
  nonneg : ∀ s ∈ Icc 0 T, 0 ≤ focusing (M s) (A s)

namespace Pencil

variable (X : Pencil)

lemma mc (i j : Fin 2) : Continuous (fun t => X.M t i j) :=
  continuous_iff_continuousAt.mpr fun s => (X.dM s i j).continuousAt

lemma vc (i j : Fin 2) : Continuous (fun t => X.V t i j) :=
  continuous_iff_continuousAt.mpr fun s => (X.dV s i j).continuousAt

lemma focus_cont : ContinuousOn (fun s => focusing (X.M s) (X.A s)) (Icc 0 X.T) := by
  have hd : Continuous (fun s => (X.M s).det) := by
    simp only [Matrix.det_fin_two]
    exact ((X.mc _ _).mul (X.mc _ _)).sub ((X.mc _ _).mul (X.mc _ _))
  have hc := ((cont_plus X.mc).star.mul (cont_plus X.cont)).sub
    ((cont_minus X.mc).star.mul (cont_minus X.cont))
  have hp : Continuous (fun s => (pairing (X.M s) (X.A s)).re) := Complex.continuous_re.comp hc
  refine (hp.neg.continuousOn.div hd.continuousOn
    (fun s hs => (X.orientation s hs).ne')).congr ?_
  intro s hs
  change _ = -(pairing (X.M s) (X.A s)).re / (X.M s).det
  rw [pairing_focus _ _ (X.orientation s hs), neg_neg,
    mul_div_cancel_right₀ _ (X.orientation s hs).ne']

lemma twist {s : ℝ} (hs : s ∈ Icc 0 X.T) : (pairing (X.M s) (X.V s)).im = 0 := by
  have hc := ((cont_plus X.mc).star.mul (cont_plus X.vc)).sub
    ((cont_minus X.mc).star.mul (cont_minus X.vc))
  have hp : Continuous (fun s => (pairing (X.M s) (X.V s)).im) := Complex.continuous_im.comp hc
  exact close_eq X.time hp.continuousOn (continuousOn_const (c := (0:ℝ)))
    (fun t ht => pairing_symm (X.orientation t (Ioo_subset_Icc_self ht)) (X.parallel t ht)) hs

lemma twist_second {s : ℝ} (hs : s ∈ Ioo 0 X.T) : (pairing (X.M s) (X.A s)).im = 0 := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
    (pairing_deriv (X.dM s) (X.dV s))
  have he := hd.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs)
      (fun _ ht => X.twist (Ioo_subset_Icc_self ht))))
  change (pairing (X.V s) (X.V s) + pairing (X.M s) (X.A s)).im = 0 at he
  rwa [Complex.add_im, pairing_self, zero_add] at he

lemma terminal_plus : plus (X.M X.T) = X.R := by
  rw [X.gauge]
  apply Complex.ext <;> simp [plus]

lemma terminal_minus : minus (X.M X.T) = 0 := by
  apply Complex.ext <;> simp [X.gauge,minus]

lemma terminal_slope : plus (X.V X.T) = 1 := by
  have ht := X.twist ⟨X.time.le,le_rfl⟩
  rw [pairing, X.terminal_plus, X.terminal_minus] at ht
  have hr := X.norm
  rw [Matrix.trace,Fin.sum_univ_two] at hr
  simp only [Matrix.diag_apply] at hr
  apply Complex.ext
  · simp [plus,hr]
  · simpa [X.size.ne'] using ht

end Pencil


end

end NullPenrose.ShearedFit
