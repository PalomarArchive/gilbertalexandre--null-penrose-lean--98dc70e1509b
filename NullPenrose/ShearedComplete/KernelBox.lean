module

public import NullPenrose.ShearedComplete.ImpactRegularity

/-!
# Regular angular moments on the subcritical parameter domain

The compact homotopy is constructed on the whole ambient Banach space. For the
additional angular part of a moment we use a radial cutoff which fixes the entire
closed degree domain. Its derivative in directions orthogonal to the impact is just
the cutoff factor, hence angular estimates are unchanged.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional

open NullPenrose.Theorem12Fit (dot_ofLp)

abbrev Arg := V3 × V3

def domain (a : ℝ) : Set Arg := {p | p.2 ⬝ᵥ p.2 < dc a ^ 2}

def parameters : Set (ℝ × Arg) := {q | 0 < q.1 ∧ q.2 ∈ domain q.1}

lemma domain_open (a : ℝ) : IsOpen (domain a) :=
  isOpen_lt (continuous_snd.dotProduct continuous_snd) continuous_const

/-- Bounds needed for either component of the normalized angular correction.
The impact component of the derivative is orthogonal to the impact. -/
structure Kernel (M : ℝ) where
  Q : ℝ → Arg → ℝ
  continuous : ContinuousOn (Function.uncurry Q) parameters
  smooth : ∀ a, 0 < a → ContDiffOn ℝ 2 (Q a) (domain a)
  size : ∀ a, 0 < a → ∀ p ∈ domain a, p.1 ∈ S2 → |Q a p| ≤ M
  angular : ∀ a, 0 < a → ∀ p ∈ domain a, p.1 ∈ S2 → ∀ q : Arg,
    p.2 ⬝ᵥ q.2 = 0 → ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ Real.sqrt (p.2 ⬝ᵥ p.2) →
      |fderiv ℝ (Q a) p q| ≤ M

variable {M : ℝ} (X : FitData)

/-- The smooth cutoff of the impact vector at the current scale. -/
def factor (a y : ℝ) : ℝ :=
  1 - Real.smoothTransition ((y - capLo X a) / (capHi X a - capLo X a))

def damp (a : ℝ) (p : Arg) : Arg := (p.1, factor X a (p.2 ⬝ᵥ p.2) • p.2)

lemma factor_mem (a y : ℝ) : factor X a y ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

lemma factor_smooth (a : ℝ) : ContDiff ℝ 2 (factor X a) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

lemma damp_smooth (a : ℝ) : ContDiff ℝ 2 (damp X a) :=
  contDiff_fst.prodMk (((factor_smooth X a).comp
    ((contDiff_dot_self (k := 2)).comp contDiff_snd)).smul contDiff_snd)

lemma damp_length (a : ℝ) (p : Arg) :
    (damp X a p).2 ⬝ᵥ (damp X a p).2 =
      factor X a (p.2 ⬝ᵥ p.2) ^ 2 * (p.2 ⬝ᵥ p.2) := by
  simp [damp, smul_dotProduct, dotProduct_smul]
  ring

lemma damp_mem {a : ℝ} (ha : 0 < a) (p : Arg) : damp X a p ∈ domain a := by
  have h := factor_mem X a (p.2 ⬝ᵥ p.2)
  obtain ⟨hm, hY, hdc⟩ := cap_params X ha
  change (damp X a p).2 ⬝ᵥ (damp X a p).2 < dc a ^ 2
  rw [damp_length]
  by_cases h' : p.2 ⬝ᵥ p.2 ≤ capHi X a
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (dot_self_nonneg' _) (by
      nlinarith [h.1, h.2])) (lt_of_le_of_lt h' hdc)
  · have hg : 1 ≤ (p.2 ⬝ᵥ p.2 - capLo X a) / (capHi X a - capLo X a) :=
      (one_le_div (sub_pos.mpr hY)).mpr (by linarith)
    rw [factor, Real.smoothTransition.one_of_one_le hg, sub_self, zero_pow two_ne_zero,
      zero_mul]
    linarith

lemma damp_eq {a : ℝ} (ha : 0 < a) {p : Arg} (hp : p.2 ⬝ᵥ p.2 ≤ capLo X a) :
    damp X a p = p := by
  have hg := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
    (sub_nonneg.mpr (cap_params X ha).2.1.le)
  simp [damp, factor, Real.smoothTransition.zero_of_nonpos hg]

lemma clamped_continuous :
    Continuous fun p : ℝ × Arg => (X.aC p.1, damp X (X.aC p.1) p.2) := by
  have ha : Continuous fun p : ℝ × Arg => X.aC p.1 := continuous_fst.max continuous_const
  have hl : Continuous fun p : ℝ × Arg => capLo X (X.aC p.1) :=
    (continuous_const.mul ha).pow 2
  have hh : Continuous fun p : ℝ × Arg => capHi X (X.aC p.1) :=
    (continuous_const.mul ha).pow 2
  have hv := (continuous_snd.comp (continuous_snd : Continuous (@Prod.snd ℝ Arg)))
  have hf := continuous_const (y := (1:ℝ)) |>.sub
    (Real.smoothTransition.continuous.comp (((hv.dotProduct hv).sub hl).div
      (hh.sub hl) fun p => (sub_pos.mpr (cap_params X (X.aC_pos p.1)).2.1).ne'))
  exact ha.prodMk ((continuous_fst.comp continuous_snd).prodMk (hf.smul hv))

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p q : E) :
    HasDerivAt (fun s : ℝ => p + s • q) q 0 :=
  ((hasDerivAt_id (0:ℝ)).smul_const q).const_add p |>.congr_deriv (by simp)

lemma orth_deriv {v w : V3} (ho : v ⬝ᵥ w = 0) :
    HasDerivAt (fun s : ℝ => (v + s • w) ⬝ᵥ (v + s • w)) 0 0 := by
  have h := (((hasDerivAt_pow 2 (0:ℝ)).mul_const (w ⬝ᵥ w)).const_add (v ⬝ᵥ v))
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w v, ho]
  ring

lemma damp_deriv (a : ℝ) {p q : Arg} (ho : p.2 ⬝ᵥ q.2 = 0) :
    HasDerivAt (fun s : ℝ => damp X a (p + s • q))
      (q.1, factor X a (p.2 ⬝ᵥ p.2) • q.2) 0 := by
  have hh := ((factor_smooth X a).differentiable (by norm_num) (p.2 ⬝ᵥ p.2)).hasDerivAt
  have hd := hh.comp_of_eq (0:ℝ) (orth_deriv ho) (by simp)
  refine (line_deriv p.1 q.1).prodMk ((hd.smul (line_deriv p.2 q.2)).congr_deriv ?_)
  simp

namespace Kernel

variable (Q : Kernel M)

/-- A globally continuous extension of the moment. -/
def boxed (a : ℝ) (p : Arg) := Q.Q (X.aC a) (damp X (X.aC a) p)

lemma boxed_continuous : Continuous (Function.uncurry (Q.boxed X)) :=
  Q.continuous.comp_continuous (clamped_continuous X) fun p =>
    ⟨X.aC_pos p.1, damp_mem X (X.aC_pos _) _⟩

lemma boxed_smooth (a : ℝ) : ContDiff ℝ 2 (Q.boxed X a) :=
  (Q.smooth _ (X.aC_pos a)).comp_contDiff (damp_smooth X _) (damp_mem X (X.aC_pos _))

lemma boxed_bound (a : ℝ) (p : Arg) (hp : p.1 ∈ S2) : |Q.boxed X a p| ≤ M :=
  Q.size _ (X.aC_pos a) _ (damp_mem X (X.aC_pos _) _) hp

lemma boxed_eq {a : ℝ} {b : Fld} (hp : (a, b) ∈ closure X.O) (x : Sph) :
    Q.boxed X a (pt x, WithLp.ofLp (b x)) = Q.Q a (pt x, WithLp.ofLp (b x)) := by
  have hs := X.subcrit_of_closure hp x
  have hv : WithLp.ofLp (b x) ⬝ᵥ WithLp.ofLp (b x) ≤ capLo X a := by
    rw [dot_ofLp, capLo]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((b.norm_coe_le_norm x).trans (closure_Ostar_subset hp).2.2) 2
  rw [boxed, (X.clamp_eq hp x).1, damp_eq X hs.ha hv]

lemma boxed_angular (a : ℝ) (p : Arg) (hp : p.1 ∈ S2) (q : Arg)
    (ho : p.2 ⬝ᵥ q.2 = 0) (hq : ‖q.1‖ ≤ 1) (hq' : ‖q.2‖ ≤ Real.sqrt (p.2 ⬝ᵥ p.2)) :
    |fderiv ℝ (Q.boxed X a) p q| ≤ M := by
  let A := X.aC a
  let r := factor X A (p.2 ⬝ᵥ p.2)
  have ha := X.aC_pos a
  have hd := damp_mem X ha p
  have hr : 0 ≤ r := (factor_mem X A _).1
  have hQ := ((Q.smooth _ ha).contDiffAt ((domain_open _).mem_nhds hd)).differentiableAt
    (by norm_num)
  have h1 := hQ.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    (damp_deriv X A ho) (by simp [A])
  have h2 := ((Q.boxed_smooth X a).differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) (line_deriv p q) (by simp)
  rw [h2.unique h1]
  refine Q.angular _ ha _ hd hp (q.1, r • q.2) ?_ hq ?_
  · simp [damp, smul_dotProduct, dotProduct_smul, ho]
  · change ‖r • q.2‖ ≤ _
    rw [damp_length, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr, norm_smul,
      Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hq' hr

end Kernel

end

end NullPenrose.ShearedFit
