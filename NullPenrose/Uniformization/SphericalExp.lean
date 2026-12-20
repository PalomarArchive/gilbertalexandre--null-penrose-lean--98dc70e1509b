module

public import NullPenrose.Potential.NonlinearUniformization

/-!
# The spherical exponential on Banach algebras of fields

The functions `cos √q` and `sinc √q` are smooth in `q` at zero. To work
uniformly in a Banach algebra and across zeros of a tangent field, use
the first row of the time-one flow of `y'' = -q y`. Evaluation commutes
with this flow and its derivative. In particular all partial derivatives in
the pullback formula are genuine, even at zeros forced by topology.
-/

@[expose] public section

namespace NullPenrose.Uniformization.SphericalExp

noncomputable section

open NormedSpace Filter Topology
open NullPenrose.SphereCalculus NullPenrose.Potential

/-- The time-one solution of a linear equation with constant coefficients. -/
theorem exp_apply_of_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (f : ℝ → E)
    (h : ∀ t, HasDerivAt f (B (f t)) t) : exp B (f 0) = f 1 := by
  let g (t : ℝ) := exp ((1 - t) • B) (f t)
  have hd (t : ℝ) : HasDerivAt g 0 t := by
    have hd' := (hasDerivAt_exp_smul_const B (1 - t)).scomp t ((hasDerivAt_id' t).const_sub 1)
    refine (hd'.clm_apply (h t)).congr_deriv ?_
    simp
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 0 1
  simpa [g] using he

/-- Evaluation of an operator exponential through an intertwining map. -/
theorem eval_flow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] E) (B : F →L[ℝ] F) (P : E →L[ℝ] F)
    (h : ∀ x, P (A x) = B (P x)) (x : E) : P (exp A x) = exp B (P x) := by
  let f (t : ℝ) := P (exp (t • A) x)
  have hf (t : ℝ) : HasDerivAt f (B (f t)) t := by
    have hd := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
    refine (P.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    simp [f, h]
  simpa [f] using (exp_apply_of_solution B f hf).symm

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- The first-order system for the oscillator with squared frequency `q`. -/
def osc (q : A) : A × A →L[ℝ] A × A :=
  (ContinuousLinearMap.snd ℝ A A).prod
    ((ContinuousLinearMap.mul ℝ A (-q)).comp (ContinuousLinearMap.fst ℝ A A))

lemma osc_apply (q : A) (x : A × A) : osc q x = (x.2, -q * x.1) := rfl

lemma contDiff_osc {n : WithTop ℕ∞} : ContDiff ℝ n (osc (A := A)) := by
  have h : osc (A := A) = fun q =>
      (ContinuousLinearMap.inl ℝ A A).comp (ContinuousLinearMap.snd ℝ A A) +
      (ContinuousLinearMap.inr ℝ A A).comp
        ((ContinuousLinearMap.mul ℝ A (-q)).comp (ContinuousLinearMap.fst ℝ A A)) := by
    ext q x <;> simp [osc_apply]
  rw [h]
  fun_prop

/-- The cosine and normalized sine, parameterized by squared frequency. -/
def cc (q : A) := (exp (osc q) (1, 0)).1

def ss (q : A) := (exp (osc q) (0, 1)).1

variable [CompleteSpace A]

lemma contDiff_expOp {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {n : WithTop ℕ∞} : ContDiff ℝ n (exp : E → E) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

lemma contDiff_cc {n : WithTop ℕ∞} : ContDiff ℝ n (cc (A := A)) := by
  exact ((contDiff_expOp.comp contDiff_osc).clm_apply contDiff_const).fst

lemma contDiff_ss {n : WithTop ℕ∞} : ContDiff ℝ n (ss (A := A)) := by
  exact ((contDiff_expOp.comp contDiff_osc).clm_apply contDiff_const).fst

@[simp] lemma cc_zero : cc (0 : A) = 1 := by
  have h := exp_apply_of_solution (osc (0 : A)) (fun _ => ((1:A), (0:A)))
    (fun t => by refine (hasDerivAt_const t ((1:A), (0:A))).congr_deriv ?_
                 ext <;> simp [osc_apply])
  exact congrArg Prod.fst h

@[simp] lemma ss_zero : ss (0 : A) = 1 := by
  have h := exp_apply_of_solution (osc (0 : A)) (fun t => (t • (1:A), (1:A)))
    (fun t => by
      simpa [osc_apply] using (((hasDerivAt_id' t).smul_const (1:A)).prodMk
        (hasDerivAt_const t (1:A))))
  simpa [ss] using congrArg Prod.fst h

lemma cc_sq (r : ℝ) : cc (r ^ 2) = Real.cos r := by
  let f (t : ℝ) := (Real.cos (r * t), -r * Real.sin (r * t))
  have hf (t : ℝ) : HasDerivAt f (osc (r ^ 2) (f t)) t := by
    have hd := (hasDerivAt_id' t).const_mul r
    refine (hd.cos.prodMk (hd.sin.const_mul (-r))).congr_deriv ?_
    simp only [f, osc_apply]
    congr 1 <;> ring
  simpa [cc, f] using congrArg Prod.fst (exp_apply_of_solution (osc (r ^ 2)) f hf)

lemma ss_sq (r : ℝ) : ss (r ^ 2) = Real.sinc r := by
  rcases eq_or_ne r 0 with h | h
  · simp [h]
  let f (t : ℝ) := (Real.sin (r * t) / r, Real.cos (r * t))
  have hf (t : ℝ) : HasDerivAt f (osc (r ^ 2) (f t)) t := by
    have hd := (hasDerivAt_id' t).const_mul r
    refine ((hd.sin.div_const r).prodMk hd.cos).congr_deriv ?_
    simp only [f, osc_apply]
    congr 1 <;> field_simp
  simpa [ss, f, Real.sinc_of_ne_zero h] using
    congrArg Prod.fst (exp_apply_of_solution (osc (r ^ 2)) f hf)

variable (P : A →A[ℝ] ℝ)

lemma eval_cc (q : A) : P (cc q) = cc (P q) := by
  have h := eval_flow (osc q) (osc (P q)) (P.toContinuousLinearMap.prodMap P.toContinuousLinearMap)
    (fun x => by simp [osc_apply]) (1, 0)
  simpa [cc] using congrArg Prod.fst h

lemma eval_ss (q : A) : P (ss q) = ss (P q) := by
  have h := eval_flow (osc q) (osc (P q)) (P.toContinuousLinearMap.prodMap P.toContinuousLinearMap)
    (fun x => by simp [osc_apply]) (0, 1)
  simpa [ss] using congrArg Prod.fst h

/-- Three ambient coordinates in the chosen algebra. -/
abbrev Vec (B : Type*) := Fin 3 → B

/-- Pointwise evaluation of an ambient vector. -/
def evalV : Vec A →L[ℝ] V3 :=
  ContinuousLinearMap.piMap (fun _ => P.toContinuousLinearMap)

omit [CompleteSpace A] in
lemma evalV_apply (v : Vec A) (i : Fin 3) : evalV P v i = P (v i) := rfl

omit [CompleteSpace A] in
lemma eval_dot (v w : Vec A) : P (v ⬝ᵥ w) = evalV P v ⬝ᵥ evalV P w := by
  simp [dotProduct, evalV_apply]

/-- The pointwise spherical exponential, in ambient coordinates. -/
def skyExp (p : Vec A × Vec A) : Vec A :=
  cc (p.2 ⬝ᵥ p.2) • p.1 + ss (p.2 ⬝ᵥ p.2) • p.2

@[simp] lemma skyExp_zero (x : Vec A) : skyExp (x, (0 : Vec A)) = x := by
  simp [skyExp]

/-- Smoothness in the Banach norm, with no lower bound on the field length. -/
theorem contDiff_skyExp {n : WithTop ℕ∞} : ContDiff ℝ n (skyExp (A := A)) := by
  have hq : ContDiff ℝ n (fun p : Vec A × Vec A => p.2 ⬝ᵥ p.2) := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  exact ((contDiff_cc.comp hq).smul contDiff_fst).add ((contDiff_ss.comp hq).smul contDiff_snd)

theorem skyExp_real (x v : V3) : skyExp (x, v) = expS x v := by
  dsimp [skyExp, expS]
  rw [← vlen_sq v, cc_sq, ss_sq]

theorem eval_skyExp (x v : Vec A) :
    evalV P (skyExp (x, v)) = skyExp (evalV P x, evalV P v) := by
  ext i
  simp only [skyExp, evalV_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
    eval_cc, eval_ss, eval_dot]

/-- Differentiation in the Banach algebra commutes with evaluation in an
angular chart, for any simultaneous variations of the point and the field. -/
theorem eval_d_skyExp (x v u w : Vec A) :
    evalV P (fderiv ℝ skyExp (x, v) (u, w)) =
      fderiv ℝ skyExp (evalV P x, evalV P v) (evalV P u, evalV P w) := by
  let Q := (evalV P).prodMap (evalV P)
  have hid : evalV P ∘ skyExp = skyExp ∘ Q := funext fun _ => eval_skyExp P _ _
  have h₁ := (evalV P).hasFDerivAt.comp (x, v)
    ((contDiff_skyExp (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  have h₂ := ((contDiff_skyExp (n := 1)).differentiable one_ne_zero
    (Q (x, v))).hasFDerivAt.comp (x, v) Q.hasFDerivAt
  rw [hid] at h₁
  exact DFunLike.congr_fun (h₁.unique h₂) (u, w)

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v

/-- At zero field the differential adds the base point and field variations. -/
theorem d_skyExp_zero (x u w : Vec A) :
    fderiv ℝ skyExp (x, (0 : Vec A)) (u, w) = u + w := by
  have hq : HasDerivAt (fun t : ℝ => (t • w) ⬝ᵥ (t • w)) 0 0 := by
    have hd := ((hasDerivAt_id' (0:ℝ)).pow 2).smul_const (w ⬝ᵥ w)
    simpa [smul_dotProduct, dotProduct_smul, smul_smul, sq] using hd
  have hc := ((contDiff_cc (n := 1)).differentiable one_ne_zero
    ((0:ℝ) • w ⬝ᵥ ((0:ℝ) • w))).hasFDerivAt.comp_hasDerivAt 0 hq
  have hs := ((contDiff_ss (n := 1)).differentiable one_ne_zero
    ((0:ℝ) • w ⬝ᵥ ((0:ℝ) • w))).hasFDerivAt.comp_hasDerivAt 0 hq
  have hu := (line_deriv u).const_add x
  have hw := line_deriv w
  have h : HasDerivAt (fun t : ℝ => skyExp (x + t • u, t • w)) (u + w) 0 := by
    refine ((hc.smul hu).add (hs.smul hw)).congr_deriv ?_
    simp
  have hl := hu.prodMk hw
  have h' := ((contDiff_skyExp (n := 1)).differentiable one_ne_zero
    (x + (0:ℝ) • u, (0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 hl
  simpa using h'.unique h

set_option maxHeartbeats 800000 in
/-- The mixed derivative in the base point and the tangent displacement is
zero at the zero section. -/
theorem d2_skyExp_zero (x u w : Vec A) :
    fderiv ℝ (fderiv ℝ skyExp) (x, (0 : Vec A)) ((0 : Vec A), w) (u, (0 : Vec A)) = 0 := by
  have hsm := (contDiff_skyExp (A := A) (n := 2)).contDiffAt (x := (x, (0 : Vec A)))
  rw [hsm.isSymmSndFDerivAt (by simp) |>.eq]
  have hd := ((contDiff_skyExp (A := A) (n := 2)).fderiv_right
    (m := 1) (by norm_num)).differentiable one_ne_zero
  have hl := ((line_deriv u).const_add x).prodMk (hasDerivAt_const (0:ℝ) (0 : Vec A))
  have h := ((hd (x + (0:ℝ) • u, (0 : Vec A))).hasFDerivAt.comp_hasDerivAt 0 hl).clm_apply
    (hasDerivAt_const (0:ℝ) ((0 : Vec A), w))
  have ht : HasDerivAt (fun t : ℝ =>
      fderiv ℝ skyExp (x + t • u, (0 : Vec A)) ((0 : Vec A), w)) 0 0 := by
    simp_rw [d_skyExp_zero]
    exact hasDerivAt_const _ _
  simpa using h.unique ht

end

end NullPenrose.Uniformization.SphericalExp
