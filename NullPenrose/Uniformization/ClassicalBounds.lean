module

public import NullPenrose.Uniformization.NextScale

/-!
# Component bounds for the classical Hölder norms

The unbundled definition uses the supremum and chord Hölder bounds at
order zero. For each further order one applies the same test to the
function and to the three derivatives of its radial extension. These
tests are equivalent to the Banach norm used in the inverse function
argument, with comparison constants depending only on the order.
-/

@[expose] public section

namespace NullPenrose.Uniformization

noncomputable section

open Filter Topology Set Angular
open NullPenrose.Fit NullPenrose.SphereGreenOperator NullPenrose.Potential.Schauder

/-- A componentwise `C^{k,a}` bound of size `r`. -/
def Classic (a : Exponent) : ℕ → ℝ → (Sph → ℝ) → Prop
  | 0, r, f => (∀ x, ‖f x‖ ≤ r) ∧ HolderPower a f r
  | k+1, r, f => Classic a k r f ∧ ContDiffOn ℝ 1 (extend f) {x | x ≠ 0} ∧
      ∀ i, Classic a k r (partialD f i)

variable {a : Exponent} {k : ℕ} {r : ℝ} {f : Sph → ℝ}

section Model

variable [s : FunctionScale a]

/-- A ball in the given Banach space, viewed as unbundled functions. -/
def InBall (r : ℝ) (f : Sph → ℝ) : Prop :=
  ∃ g : Scalar, (∀ x, g x = f x) ∧ ‖g‖ ≤ r

lemma InBall.regular (h : InBall r f) : Regular f := by
  obtain ⟨g, hg, _⟩ := h
  rw [← funext hg]
  exact g.regular

lemma InBall.norm_le {g : Scalar} (h : InBall r g) : ‖g‖ ≤ r := by
  obtain ⟨v, hv, h⟩ := h
  rwa [← Scalar.ext hv]

lemma InBall.of_norm {g : Scalar} (h : ‖g‖ ≤ r) : InBall r g :=
  ⟨g, fun _ => rfl, h⟩

lemma InBall.raw_iff :
    InBall r f ↔ ∃ g : s.Base, (∀ x, s.embed g x = f x) ∧ ‖g‖ ≤ r := by
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨Scalar.toBase v, ?_, h⟩
    rw [Scalar.embed_base]
    exact hv
  · rintro ⟨v, hv, h⟩
    let g := Scalar.toBase.symm v
    have he : Scalar.toBase g = v := Scalar.toBase.apply_symm_apply _
    refine ⟨g, ?_, ?_⟩
    · rw [← Scalar.embed_base, he]
      exact hv
    · change ‖Scalar.toBase g‖ ≤ _
      rwa [he]

lemma InBall.higher_iff :
    @InBall a (@FunctionScale.next a s) r f ↔
      ∃ g : Higher, (∀ x, g.value x = f x) ∧ ‖g‖ ≤ r :=
  @InBall.raw_iff a r f (@FunctionScale.next a s)

end Model

lemma Classic.of_ball (h : @InBall a (classicalScale a k) r f) : Classic a k r f := by
  induction k generalizing f with
  | zero =>
    rw [classicalScale, @InBall.raw_iff a _ _ (HolderSpace.scale a)] at h
    obtain ⟨v, hv, hh⟩ := h
    change HolderSpace a at v
    change ‖v‖ ≤ r at hh
    change ∀ x, v x = f x at hv
    rw [← funext hv, Classic]
    exact ⟨fun x => (v.norm_value x).trans hh, fun x y =>
      (v.norm_holder x y).trans (mul_le_mul_of_nonneg_right hh (by positivity))⟩
  | succ k ih =>
    let s := classicalScale a k
    rw [classicalScale, InBall.higher_iff] at h
    obtain ⟨v, hv, hh⟩ := h
    rw [← funext hv, Classic]
    exact ⟨ih (InBall.of_norm (v.value_le.trans hh)), v.more.c1,
      fun i => ih (InBall.of_norm ((norm_le_pi_norm v.der i).trans (v.der_le.trans hh)))⟩

lemma Classic.ball (hr : 0 ≤ r) (h : Classic a k r f) :
    @InBall a (classicalScale a k) (2 ^ (k+1) * r) f := by
  induction k generalizing f with
  | zero =>
    rw [Classic] at h
    rw [classicalScale, @InBall.raw_iff a _ _ (HolderSpace.scale a)]
    let v := HolderSpace.ofHolder f ⟨r, hr, h.2⟩
    refine ⟨v, fun _ => rfl, ?_⟩
    change ‖v‖ ≤ _
    rw [HolderSpace.norm_def, zero_add, pow_one, two_mul]
    exact add_le_add ((ContinuousMap.norm_le v.sf hr).mpr h.1) (HolderSpace.semi_le hr h.2)
  | succ k ih =>
    let s := classicalScale a k
    rw [Classic] at h
    rw [classicalScale, InBall.higher_iff]
    have hv := ih h.1
    have hd (i : Fin 3) := ih (h.2.2 i)
    let hF : OneMore f := ⟨hv.regular, h.2.1, fun i => (hd i).regular⟩
    let v := Higher.ofMore f hF
    refine ⟨v, fun _ => rfl, ?_⟩
    have h₁ : ‖v.value‖ ≤ 2 ^ (k+1) * r := InBall.norm_le hv
    have h₂ : ‖v.der‖ ≤ 2 ^ (k+1) * r :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
        InBall.norm_le (g := v.der i) (hd i)
    rw [Higher.norm_def, pow_succ _ (k+1)]
    linarith

lemma Classic.regular (hr : 0 ≤ r) (h : Classic a k r f) :
    @Regular a (classicalScale a k) f :=
  @InBall.regular a _ _ (classicalScale a k) (h.ball hr)

lemma Classic.of_norm {v : @Scalar a (classicalScale a k)} (h : ‖v‖ ≤ r) :
    Classic a k r v := of_ball (@InBall.of_norm a _ (classicalScale a k) v h)

lemma Classic.norm_le {v : @Scalar a (classicalScale a k)} (hr : 0 ≤ r)
    (h : Classic a k r v) : ‖v‖ ≤ 2 ^ (k+1) * r :=
  @InBall.norm_le a _ (classicalScale a k) v (h.ball hr)

/-- The recursive bounds imply the usual ambient differentiability of
the canonical radial extension on punctured space. -/
theorem Classic.contDiff (h : Classic a k r f) :
    ContDiffOn ℝ k (extend f) {x | x ≠ 0} := by
  induction k generalizing f with
  | zero =>
    rw [Classic] at h
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun _ hx => (h.2.continuous.continuousAt.comp (rad_cont hx)).continuousWithinAt
  | succ k ih =>
    rw [Classic] at h
    have hdif (x : Fit.E3) (hx : x ≠ 0) : DifferentiableAt ℝ (extend f) x :=
      (h.2.1.contDiffAt (isOpen_ne_zero.mem_nhds hx)).differentiableAt one_ne_zero
    let D (p : Fit.E3) : Fit.E3 →L[ℝ] ℝ :=
      ∑ i, extend (partialD f i) p • component i
    have hc : ContDiffOn ℝ k D {x | x ≠ 0} :=
      ContDiffOn.sum fun i _ => (ih (h.2.2 i)).smul contDiffOn_const
    have hD (p : Fit.E3) : D p = fderiv ℝ (extend f) (radE p) := by
      ext1 u
      simp [D, extend, partialD]
      exact row_sum _ _
    have hN : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) nrmE {x | x ≠ 0} := by
      intro p hp
      exact (contDiffAt_nrmE (n := (k:ℕ∞) + 1) hp).contDiffWithinAt
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ne_zero]
    refine ⟨fun x hx => (hdif x hx).differentiableWithinAt, fun h0 => absurd h0 (by simp), ?_⟩
    refine (hc.clm_comp (hN.fderiv_of_isOpen isOpen_ne_zero le_rfl)).congr ?_
    intro p hp
    rw [hD]
    exact (derivative_off f hp (hdif _ (sph_ne_zero _))).fderiv

end

end NullPenrose.Uniformization
