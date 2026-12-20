module

public import NullPenrose.Potential.SphereSchauderKernel
public import NullPenrose.Potential.UnconditionalFit

/-!
# The Schauder bootstrap of the sky Green operator: `C^{1,1/2} → C²` and regular fixed points

`SphereSchauderKernel` proves the gains `C⁰ → C^{0,1/2}` (`greenOp_holder`) and
`C^{0,1/2} → C¹` (`contDiffOn_greenE`) of the Green operator `G` of the sky. This module proves
the last gain by the rotation commutator, and bootstraps fixed points of Nemytskii equations.

* **The commutator identity** (`fderiv_greenE_rot`): for an ambient `C¹` source `F` and each of
  the three coordinate rotation groups `e^{tΩ}`, `D(G F)(z)[Ω z] = Ω G F(z) + G(L_Ω F)(z)` with
  `L_Ω F(y) = DF(y)[Ω y]`. It comes from the equivariance `G F(e^{tΩ} z) = e^{tΩ} G(F ∘ e^{tΩ})(z)`
  by differentiating under the weakly singular integral; no second-order singular integral
  appears.
* **The tangential decomposition** (`fderiv_greenE_eq`): the derivative of the degree-zero field
  `x ↦ G f(x/|x|)` is `Σᵢ |x|⁻² ⟨Ωᵢ x, ·⟩ ρᵢ(x/|x|)`, `ρᵢ(z) = D(G f)(z)[Ωᵢ z]`, from
  `Σᵢ (Ωᵢ z)(Ωᵢ z)ᵀ = Id - z zᵀ`.
* **Step 3 of the bootstrap** (`contDiffOn_greenE_two`): if `F` is `C¹` and its rotational
  derivatives `L_Ωᵢ F` are `1/2`-Hölder on the sky, then `x ↦ G F(x/|x|)` is `C²` off the origin:
  `ρᵢ = Ωᵢ G F + G(L_Ωᵢ F)` is `C¹` by Step 2.
* **Step 4: continuous fixed points are `C²`** (`fixedPoint_bootstraps_to_C2`): if
  `b = G(Ψ(·, b))` for a `C²` function `Ψ` of the point and of the field value, with `b` only
  continuous, then `b` is the trace of the ambient `C²` tangent field `greenV s`, which solves
  `div_S = s - ⟨s⟩` and `curl_S = 0` on the whole sky.
* **Theorem 12 and round-generator Penrose** (`regularFixedPoints_of_smoothSources`,
  `thm_fit_schauder`, `round_penrose_schauder`, `round_penrose_schauder_rigidity`): the hypothesis
  `RegularFixedPoints` of `UnconditionalFit` (regularity of the unknown fixed points) is replaced
  by `SmoothSources`: the fixed-point source `2𝒮_1(a, b)(x)` is a `C²` function `Ψ(x, b(x))` of the
  point and of the field value. This is strictly weaker than `RegularSources`
  (`smoothSources_of_regularSources`).

**Remaining hypotheses (honest scope).** `FitApriori` is untouched. `SmoothSources` asks for
`C²` regularity of the composed Nemytskii kernel `(w, v) ↦ (1 + ζ - 𝒯⁺(w, a, |v|))/L(a, |v|)`
and for a `C²` ambient extension of the terminal radius `u`; the kernels `intercept`, `Lker`,
`T0plus` are only known to be continuous, the impact enters through the clamp
`min(|v|, κ max(a, ū/2))`, and `RoundDatum.uA` is only `C¹`.
-/

@[expose] public section

namespace NullPenrose.Potential.Schauder

noncomputable section

open Real MeasureTheory Set Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.SphereGreenOperator

/-! ## 1. The rotations about the `x`-axis and the three coordinate rotation groups -/

/-- Rotation by `α` about the `x`-axis. -/
def rotXf (α : ℝ) (v : V3) : V3 := ![v 0, cos α * v 1 - sin α * v 2, sin α * v 1 + cos α * v 2]

/-- The generator of `rotXf`. -/
def genXf (v : V3) : V3 := ![0, -v 2, v 1]

lemma continuous_rotXf : Continuous fun p : ℝ × V3 => rotXf p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [rotXf] <;> fun_prop

/-- `rotXf α` as a continuous linear map. -/
def rotX (α : ℝ) : V3 →L[ℝ] V3 :=
  mkCLM (rotXf α) (fun v w => by ext i; fin_cases i <;> simp [rotXf] <;> ring)
    (fun c v => by ext i; fin_cases i <;> simp [rotXf] <;> ring)

/-- The generator of `rotX`. -/
def genX : V3 →L[ℝ] V3 :=
  mkCLM genXf (fun v w => by ext i; fin_cases i <;> simp [genXf, add_comm])
    (fun c v => by ext i; fin_cases i <;> simp [genXf])

lemma rotX_apply (α : ℝ) (v : V3) : rotX α v = rotXf α v := rfl
lemma genX_apply (v : V3) : genX v = genXf v := rfl

lemma rotX_hasDerivAt (α : ℝ) (v : V3) :
    HasDerivAt (fun α => rotX α v) (rotX α (genX v)) α := by
  refine hasDerivAt_pi.2 fun i => ?_
  simp only [rotX_apply, genX_apply]
  fin_cases i
  · show HasDerivAt (fun _ => v 0) 0 α
    exact hasDerivAt_const α (v 0)
  · show HasDerivAt (fun α => cos α * v 1 - sin α * v 2) (cos α * -v 2 - sin α * v 1) α
    exact (((hasDerivAt_cos α).mul_const (v 1)).sub
      ((hasDerivAt_sin α).mul_const (v 2))).congr_deriv (by ring)
  · show HasDerivAt (fun α => sin α * v 1 + cos α * v 2) (sin α * -v 2 + cos α * v 1) α
    exact (((hasDerivAt_sin α).mul_const (v 1)).add
      ((hasDerivAt_cos α).mul_const (v 2))).congr_deriv (by ring)

lemma rotX_dot (α : ℝ) (v w : V3) : rotX α v ⬝ᵥ rotX α w = v ⬝ᵥ w := by
  have e1 : rotX α v ⬝ᵥ rotX α w = v 0 * w 0 + (cos α * v 1 - sin α * v 2) *
      (cos α * w 1 - sin α * w 2) + (sin α * v 1 + cos α * v 2) * (sin α * w 1 + cos α * w 2) := by
    rw [dot3]; rfl
  rw [e1, dot3]
  linear_combination (v 1 * w 1 + v 2 * w 2) * sin_sq_add_cos_sq α

lemma genX_skew (v w : V3) : genX v ⬝ᵥ w = -(v ⬝ᵥ genX w) := by
  have e1 : genX v ⬝ᵥ w = 0 * w 0 + -v 2 * w 1 + v 1 * w 2 := by rw [dot3]; rfl
  have e2 : v ⬝ᵥ genX w = v 0 * 0 + v 1 * -w 2 + v 2 * w 1 := by rw [dot3]; rfl
  rw [e1, e2]; ring

lemma rotX_zero (v : V3) : rotX 0 v = v := by
  ext i; fin_cases i <;> simp [rotX_apply, rotXf]

lemma rotX_inv (α : ℝ) (v : V3) : rotX α (rotX (-α) v) = v := by
  ext i; fin_cases i
  · rfl
  · show cos α * (cos (-α) * v 1 - sin (-α) * v 2) -
      sin α * (sin (-α) * v 1 + cos (-α) * v 2) = v 1
    rw [cos_neg, sin_neg]; linear_combination v 1 * sin_sq_add_cos_sq α
  · show sin α * (cos (-α) * v 1 - sin (-α) * v 2) +
      cos α * (sin (-α) * v 1 + cos (-α) * v 2) = v 2
    rw [cos_neg, sin_neg]; linear_combination v 2 * sin_sq_add_cos_sq α

/-- The rotation group about the `x`-axis. -/
def rotXFam : RotFamily where
  R := rotX
  A := genX
  hR := rotX_hasDerivAt
  hcont := continuous_rotXf
  hdot := rotX_dot
  hskew := genX_skew
  hR0 := rotX_zero
  hinv := rotX_inv

/-- The three coordinate rotation groups `e^{tΩᵢ}`, `Ωᵢ v = eᵢ × v`. -/
def rotFam : Fin 3 → RotFamily := ![rotXFam, rotYFam, rotZFam]

/-- The infinitesimal rotation `Ωᵢ` acting on `E3`. -/
def Om (i : Fin 3) : Fit.E3 →L[ℝ] Fit.E3 := liftE (rotFam i).A

lemma ofLp_Om (i : Fin 3) (v : Fit.E3) : WithLp.ofLp (Om i v) = (rotFam i).A (WithLp.ofLp v) :=
  rfl

lemma ofLp_Om0 (v : Fit.E3) :
    WithLp.ofLp (Om 0 v) = ![0, -WithLp.ofLp v 2, WithLp.ofLp v 1] := rfl

lemma ofLp_Om1 (v : Fit.E3) :
    WithLp.ofLp (Om 1 v) = ![WithLp.ofLp v 2, 0, -WithLp.ofLp v 0] := rfl

lemma ofLp_Om2 (v : Fit.E3) :
    WithLp.ofLp (Om 2 v) = ![-WithLp.ofLp v 1, WithLp.ofLp v 0, 0] := rfl

/-- **`Σᵢ ⟨Ωᵢ z, w⟩ Ωᵢ z = |z|² w - ⟨w, z⟩ z`.** -/
theorem sum_inner_Om (z w : Fit.E3) :
    ∑ i, inner ℝ (Om i z) w • Om i z = ‖z‖ ^ 2 • w - inner ℝ w z • z := by
  apply ofLp_inj
  intro k
  have hz : ‖z‖ ^ 2 = WithLp.ofLp z 0 ^ 2 + WithLp.ofLp z 1 ^ 2 + WithLp.ofLp z 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← dotE_eq_inner]; unfold dotE; rw [dot3]; ring
  have hi : ∀ a b : Fit.E3, inner ℝ a b = WithLp.ofLp a 0 * WithLp.ofLp b 0 +
      WithLp.ofLp a 1 * WithLp.ofLp b 1 + WithLp.ofLp a 2 * WithLp.ofLp b 2 := fun a b => by
    rw [← dotE_eq_inner]; unfold dotE; rw [dot3]
  simp only [Fin.sum_univ_three, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hi, hz, ofLp_Om0, ofLp_Om1, ofLp_Om2]
  fin_cases k <;> simp <;> ring

/-! ## 2. Derivatives along the rotation groups -/

lemma hasDerivAt_liftE (Rf : RotFamily) (t : ℝ) (y : Fit.E3) :
    HasDerivAt (fun t => liftE (Rf.R t) y) (liftE (Rf.R t) (liftE Rf.A y)) t :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (Rf.hR t (WithLp.ofLp y))

lemma liftE_R0 (Rf : RotFamily) (v : Fit.E3) : liftE (Rf.R 0) v = v := by
  apply ofLp_inj; intro i; rw [ofLp_liftE, Rf.hR0]

/-- **Product rule for a rotation group acting on a moving vector** (at `t = 0`). -/
theorem hasDerivAt_liftE_apply (Rf : RotFamily) {u : ℝ → Fit.E3} {u' : Fit.E3}
    (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun t => liftE (Rf.R t) (u t)) (u' + liftE Rf.A (u 0)) 0 := by
  set U : ℝ → V3 := fun t => WithLp.ofLp (u t)
  have hU : HasDerivAt U (WithLp.ofLp u') 0 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).hasFDerivAt.comp_hasDerivAt 0 hu
  have e : ∀ t, Rf.R t (U t) = ∑ j : Fin 3, U t j • Rf.R t (Pi.single j 1) := fun t => by
    conv_lhs => rw [show U t = ∑ j : Fin 3, U t j • (Pi.single j 1 : V3) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul]
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin 3)), HasDerivAt
      (fun t => U t j • Rf.R t (Pi.single j 1))
      (U 0 j • Rf.R 0 (Rf.A (Pi.single j 1)) + WithLp.ofLp u' j • Rf.R 0 (Pi.single j 1)) 0 :=
    fun j _ => (hasDerivAt_pi.1 hU j).smul (Rf.hR 0 (Pi.single j 1))
  have hsum := HasDerivAt.fun_sum hj
  have hV : HasDerivAt (fun t => Rf.R t (U t)) (WithLp.ofLp u' + Rf.A (U 0)) 0 := by
    rw [show (fun t => Rf.R t (U t)) = fun t => ∑ j : Fin 3, U t j • Rf.R t (Pi.single j 1)
      from funext e]
    refine hsum.congr_deriv ?_
    simp only [Rf.hR0]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · ext k; simp [Finset.sum_apply, Pi.single_apply]
    · conv_rhs => rw [show U 0 = ∑ j : Fin 3, U 0 j • (Pi.single j 1 : V3) by
        ext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hV

/-- The sky trace of an ambient function on `E3`. -/
def traceE (F : Fit.E3 → ℝ) (hF : Continuous F) : SF := ⟨fun y => F y, hF.comp continuous_subtype_val⟩

lemma traceE_apply (F : Fit.E3 → ℝ) (hF : Continuous F) (y : Sph) : traceE F hF y = F y := rfl

/-- The rotational derivative `L_Ω F(y) = DF(y)[Ω y]` of an ambient `C¹` function, on the sky. -/
def dTrace (Rf : RotFamily) (F : Fit.E3 → ℝ) (hF : ContDiff ℝ 1 F) : SF :=
  ⟨fun y => fderiv ℝ F y (liftE Rf.A y),
    ((hF.continuous_fderiv one_ne_zero).clm_apply (liftE Rf.A).continuous).comp
      continuous_subtype_val⟩

lemma dTrace_apply (Rf : RotFamily) (F : Fit.E3 → ℝ) (hF : ContDiff ℝ 1 F) (y : Sph) :
    dTrace Rf F hF y = fderiv ℝ F y (liftE Rf.A y) := rfl

lemma continuous_liftE_R (Rf : RotFamily) :
    Continuous fun p : ℝ × Fit.E3 => liftE (Rf.R p.1) p.2 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (Rf.hcont.comp (continuous_fst.prodMk
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_snd)))

/-- **Differentiation of the rotated Green integral** `t ↦ ∫ F(e^{tΩ} y) K(z, y)` at `t = 0`. -/
theorem hasDerivAt_rotated_green (Rf : RotFamily) {F : Fit.E3 → ℝ} (hF : ContDiff ℝ 1 F)
    (z : Sph) :
    HasDerivAt (fun t => ∫ y, F (liftE (Rf.R t) y) • gK z y ∂skyMeasure)
      (greenOp (dTrace Rf F hF) z) 0 := by
  have hF' := hF.continuous_fderiv one_ne_zero
  set Φ' : ℝ × Sph → ℝ := fun p =>
    fderiv ℝ F (liftE (Rf.R p.1) p.2) (liftE (Rf.R p.1) (liftE Rf.A p.2))
  have hΦ' : Continuous Φ' := by
    have h1 : Continuous fun p : ℝ × Sph => liftE (Rf.R p.1) (p.2 : Fit.E3) :=
      (continuous_liftE_R Rf).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))
    have h2 : Continuous fun p : ℝ × Sph => liftE (Rf.R p.1) (liftE Rf.A (p.2 : Fit.E3)) :=
      (continuous_liftE_R Rf).comp (continuous_fst.prodMk
        ((liftE Rf.A).continuous.comp (continuous_subtype_val.comp continuous_snd)))
    exact (hF'.comp h1).clm_apply h2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_univ (X := Sph))
    |>.exists_bound_of_continuousOn hΦ'.continuousOn
  have hFc : Continuous fun p : ℝ × Sph => F (liftE (Rf.R p.1) (p.2 : Fit.E3)) :=
    hF.continuous.comp ((continuous_liftE_R Rf).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ (X := Sph)).exists_bound_of_continuousOn
    (hFc.comp (continuous_const.prodMk continuous_id) (f := fun y : Sph => ((0:ℝ), y))).continuousOn
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := skyMeasure) (x₀ := (0:ℝ))
    (s := Ioo (-1) 1) (F := fun t y => F (liftE (Rf.R t) y) • gK z y)
    (F' := fun t y => Φ' (t, y) • gK z y) (bound := fun y => M * ‖gK z y‖)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t => ((hFc.comp (continuous_const.prodMk continuous_id)
      (f := fun y : Sph => (t, y))).aestronglyMeasurable.smul (measurable_gK _).aestronglyMeasurable))
    ((integrable_gK z).bdd_smul M₀
      (hFc.comp (continuous_const.prodMk continuous_id)
        (f := fun y : Sph => ((0:ℝ), y))).aestronglyMeasurable
      (Eventually.of_forall fun y => hM₀ y (mem_univ _)))
    ((hΦ'.comp (continuous_const.prodMk continuous_id)
      (f := fun y : Sph => ((0:ℝ), y))).aestronglyMeasurable.smul
        (measurable_gK _).aestronglyMeasurable)
    (Eventually.of_forall fun y t ht => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM (t, y) ⟨⟨ht.1.le, ht.2.le⟩, mem_univ _⟩)
        (norm_nonneg _))
    ((integrable_gK z).norm.const_mul M)
    (Eventually.of_forall fun y t _ => by
      have hc := ((hF.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_liftE Rf t y)
      exact hc.smul_const (gK z y))
  refine key.2.congr_deriv ?_
  rw [greenOp_apply]
  congr 1; funext y
  simp only [Φ', liftE_R0, dTrace_apply]

/-- **The commutator identity**: `D(G F)(z)[Ω z] = Ω G F(z) + G(L_Ω F)(z)` at every sky point
where `G F(·/|·|)` is differentiable. -/
theorem fderiv_greenE_rot (Rf : RotFamily) {F : Fit.E3 → ℝ} (hF : ContDiff ℝ 1 F) (z : Sph)
    (hd : DifferentiableAt ℝ (greenE (traceE F hF.continuous)) z) :
    fderiv ℝ (greenE (traceE F hF.continuous)) z (liftE Rf.A z) =
      liftE Rf.A (greenOp (traceE F hF.continuous) z) + greenOp (dTrace Rf F hF) z := by
  set f := traceE F hF.continuous
  set Φ : ℝ → Fit.E3 := fun t => ∫ y, F (liftE (Rf.R t) y) • gK z y ∂skyMeasure
  have hΦ0 : Φ 0 = greenOp f z := by
    simp only [Φ, liftE_R0]; rfl
  have h1 : HasDerivAt (fun t => greenE f (liftE (Rf.R t) z))
      (fderiv ℝ (greenE f) z (liftE Rf.A z)) 0 := by
    have hd' : DifferentiableAt ℝ (greenE f) (liftE (Rf.R 0) z) := by rw [liftE_R0]; exact hd
    have := hd'.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_liftE Rf 0 z)
    rw [liftE_R0, liftE_R0] at this
    exact this
  have h2 : HasDerivAt (fun t => liftE (Rf.R t) (Φ t))
      (greenOp (dTrace Rf F hF) z + liftE Rf.A (Φ 0)) 0 :=
    hasDerivAt_liftE_apply Rf (hasDerivAt_rotated_green Rf hF z)
  have e : (fun t => greenE f (liftE (Rf.R t) z)) = fun t => liftE (Rf.R t) (Φ t) := by
    funext t
    set T := SkyRot.ofFam Rf t
    have hT : ((T.map z : Sph) : Fit.E3) = liftE (Rf.R t) z := rfl
    rw [← hT, greenE_sph, greenOp_apply,
      show (∫ y, f y • gK ((T.map z : Sph) : Fit.E3) y ∂skyMeasure) = kerFun gK f (T.map z)
        from rfl, kerFun_map gK_equiv T f z (integrable_gK z)]
    rfl
  rw [e] at h1
  rw [h1.unique h2, hΦ0, add_comm]

/-! ## 3. Lipschitz and Hölder sky maps -/

lemma norm_sub_le_two_sqrt (x y : Sph) :
    ‖(x : Fit.E3) - y‖ ≤ 2 * Real.sqrt ‖(x : Fit.E3) - y‖ := by
  set ρ := ‖(x : Fit.E3) - y‖
  have h2 : ρ ≤ 2 := norm_sub_le_two x y
  have hs := Real.mul_self_sqrt (norm_nonneg ((x : Fit.E3) - y))
  have hs0 := Real.sqrt_nonneg ρ
  have hsl : Real.sqrt ρ ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  calc ρ = Real.sqrt ρ * Real.sqrt ρ := hs.symm
    _ ≤ 2 * Real.sqrt ρ := mul_le_mul_of_nonneg_right hsl hs0

/-- Lipschitz sky maps are `1/2`-Hölder. -/
theorem holderHalf_of_lipschitz {E : Type*} [SeminormedAddCommGroup E] {g : Sph → E} {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ x y : Sph, ‖g x - g y‖ ≤ L * ‖(x : Fit.E3) - y‖) :
    HolderHalf g (2 * L) := fun x y =>
  (h x y).trans <| by
    calc L * ‖(x : Fit.E3) - y‖ ≤ L * (2 * Real.sqrt ‖(x : Fit.E3) - y‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le_two_sqrt x y) hL
      _ = 2 * L * Real.sqrt ‖(x : Fit.E3) - y‖ := by ring

/-- A `C¹` map is Lipschitz on every compact convex set. -/
theorem exists_lipschitz_of_contDiff {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} (hF : ContDiff ℝ 1 F) {K : Set E}
    (hK : IsCompact K) (hKc : Convex ℝ K) :
    ∃ L, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx y hy => ?_⟩
  exact hKc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hF.differentiable one_ne_zero z)
    (fun z hz => (hC z hz).trans (le_max_left _ _)) hy hx

lemma convex_closedBall_one : Convex ℝ (Metric.closedBall (0 : Fit.E3) 1) :=
  convex_closedBall _ _

lemma sph_mem_closedBall (y : Sph) : (y : Fit.E3) ∈ Metric.closedBall (0 : Fit.E3) 1 :=
  mem_closedBall_zero_iff.2 (norm_sph y).le

/-- The sky trace of an ambient `C¹` function is `1/2`-Hölder. -/
theorem exists_holderHalf_traceE {F : Fit.E3 → ℝ} (hF : ContDiff ℝ 1 F) :
    ∃ H, 0 ≤ H ∧ HolderHalf (traceE F hF.continuous) H := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_of_contDiff hF (isCompact_closedBall 0 1)
    convex_closedBall_one
  exact ⟨2 * L, by positivity, holderHalf_of_lipschitz hL fun x y =>
    hLip _ (sph_mem_closedBall x) _ (sph_mem_closedBall y)⟩

lemma HolderHalf.add {E : Type*} [SeminormedAddCommGroup E] {g h : Sph → E} {H₁ H₂ : ℝ}
    (hg : HolderHalf g H₁) (hh : HolderHalf h H₂) : HolderHalf (fun y => g y + h y) (H₁ + H₂) :=
  fun x y => by
    calc ‖g x + h x - (g y + h y)‖ = ‖(g x - g y) + (h x - h y)‖ := by congr 1; abel
      _ ≤ ‖g x - g y‖ + ‖h x - h y‖ := norm_add_le _ _
      _ ≤ H₁ * Real.sqrt ‖(x : Fit.E3) - y‖ + H₂ * Real.sqrt ‖(x : Fit.E3) - y‖ :=
          add_le_add (hg x y) (hh x y)
      _ = (H₁ + H₂) * Real.sqrt ‖(x : Fit.E3) - y‖ := by ring

lemma HolderHalf.clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Sph → E} {H : ℝ} (hg : HolderHalf g H)
    (L : E →L[ℝ] G) : HolderHalf (fun y => L (g y)) (‖L‖ * H) := fun x y => by
  rw [← map_sub, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hg x y) (norm_nonneg _))

/-- Bilinear evaluation of bounded Hölder maps is Hölder. -/
lemma HolderHalf.apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Sph → E →L[ℝ] G} {v : Sph → E}
    {HA Hv MA Mv : ℝ} (hA : HolderHalf A HA) (hv : HolderHalf v Hv) (hMA : ∀ y, ‖A y‖ ≤ MA)
    (hMv : ∀ y, ‖v y‖ ≤ Mv) (hHA : 0 ≤ HA) (hMA0 : 0 ≤ MA) :
    HolderHalf (fun y => A y (v y)) (HA * Mv + MA * Hv) := fun x y => by
  have e : A x (v x) - A y (v y) = (A x - A y) (v x) + A y (v x - v y) := by
    rw [sub_apply, map_sub]; abel
  rw [e]
  set r := Real.sqrt ‖(x : Fit.E3) - y‖
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  calc ‖(A x - A y) (v x) + A y (v x - v y)‖ ≤ ‖(A x - A y) (v x)‖ + ‖A y (v x - v y)‖ :=
        norm_add_le _ _
    _ ≤ ‖A x - A y‖ * ‖v x‖ + ‖A y‖ * ‖v x - v y‖ :=
        add_le_add ((A x - A y).le_opNorm _) ((A y).le_opNorm _)
    _ ≤ (HA * r) * Mv + MA * (Hv * r) := by
        gcongr
        · exact hA x y
        · exact hMv x
        · exact hMA y
        · exact hv x y
    _ = (HA * Mv + MA * Hv) * r := by ring

/-! ## 4. The tangential decomposition of the derivative -/

lemma greenE_smul (f : SF) {c : ℝ} (hc : 0 < c) (x : Fit.E3) : greenE f (c • x) = greenE f x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    unfold greenE
    congr 1
    rw [radE_eq hx, radE_eq hcx]
    apply Subtype.ext
    show nrmE (c • x) = nrmE x
    unfold nrmE
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1
    field_simp

lemma norm_radE {x : Fit.E3} (hx : x ≠ 0) : (radE x : Fit.E3) = ‖x‖⁻¹ • x := radE_coe hx

/-- **The derivative of the degree-zero Green field**:
`D(G f(·/|·|))(x) = Σᵢ |x|⁻² ⟨Ωᵢ x, ·⟩ ρᵢ(x/|x|)`, `ρᵢ(z) = D(G f)(z)[Ωᵢ z]`. -/
theorem fderiv_greenE_eq {f : SF} {x : Fit.E3} (hx : x ≠ 0)
    (hd : DifferentiableAt ℝ (greenE f) (radE x)) :
    fderiv ℝ (greenE f) x = ∑ i, ((‖x‖ ^ 2)⁻¹ • innerSL ℝ (Om i x)).smulRight
      (fderiv ℝ (greenE f) (radE x) (Om i (radE x))) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set c := ‖x‖⁻¹ with hc_def
  have hc : 0 < c := inv_pos.2 hn
  set z : Fit.E3 := (radE x : Fit.E3) with hz_def
  have hz : z = c • x := norm_radE hx
  set D := fderiv ℝ (greenE f) z
  -- (a) scaling
  have ha : HasFDerivAt (greenE f) (c • D) x := by
    set S := c • ContinuousLinearMap.id ℝ Fit.E3
    have hd2 : DifferentiableAt ℝ (greenE f) (S x) := by
      show DifferentiableAt ℝ (greenE f) (c • x); rw [← hz]; exact hd
    have hcomp := hd2.hasFDerivAt.comp x S.hasFDerivAt
    have e : (greenE f ∘ ⇑S) = greenE f := funext fun y => greenE_smul f hc y
    have e2 : S x = z := by rw [hz]; rfl
    have e3 : D.comp S = c • D := ContinuousLinearMap.ext fun w => by simp [S]
    rw [e, e2] at hcomp
    rw [← e3]
    exact hcomp
  -- (b) the radial derivative vanishes
  have hb : D z = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => greenE f ((1 + t) • z)) (D z) 0 := by
      have hl : HasDerivAt (fun t : ℝ => (1 + t) • z) z 0 := by
        have := ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const z
        simpa using this
      have hd' : DifferentiableAt ℝ (greenE f) ((1 + (0:ℝ)) • z) := by
        rw [add_zero, one_smul]; exact hd
      have := hd'.hasFDerivAt.comp_hasDerivAt 0 hl
      rw [add_zero, one_smul] at this
      exact this
    have h2 : HasDerivAt (fun t : ℝ => greenE f ((1 + t) • z)) 0 0 := by
      refine (hasDerivAt_const (0:ℝ) (greenE f z)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
      exact greenE_smul f (by simp only [mem_Ioi] at ht; linarith) z
    exact h1.unique h2
  -- (c) the tangential decomposition
  have hzn : ‖z‖ = 1 := norm_sph _
  rw [ha.fderiv]
  ext1 w
  have hdec := sum_inner_Om z w
  rw [hzn, one_pow, one_smul] at hdec
  have hDw : D w = ∑ i, inner ℝ (Om i z) w • D (Om i z) := by
    have := congrArg D hdec
    rw [map_sub, map_smul, hb, smul_zero, sub_zero, map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [hDw, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, hz, map_smul, inner_smul_left]
  simp only [RCLike.conj_to_real, smul_eq_mul]
  congr 1
  rw [hc_def]; ring

/-! ## 5. Step 3: `C^{1,1/2} → C²` -/

/-- **Step 3 of the Schauder bootstrap**: if `F` is `C¹` and its three rotational derivatives
`L_Ωᵢ F` are `1/2`-Hölder on the sky, the degree-zero Green field `x ↦ G F(x/|x|)` is `C²` off
the origin. -/
theorem contDiffOn_greenE_two {F : Fit.E3 → ℝ} (hF : ContDiff ℝ 1 F) {H : Fin 3 → ℝ}
    (hg : ∀ i, HolderHalf (dTrace (rotFam i) F hF) (H i)) (hH0 : ∀ i, 0 ≤ H i) :
    ContDiffOn ℝ 2 (greenE (traceE F hF.continuous)) {x | x ≠ 0} := by
  set f := traceE F hF.continuous
  obtain ⟨Hf, hHf0, hHf⟩ := exists_holderHalf_traceE hF
  have hC1 : ContDiffOn ℝ 1 (greenE f) {x | x ≠ 0} := contDiffOn_greenE hHf hHf0
  have hdiff : ∀ x : Fit.E3, x ≠ 0 → DifferentiableAt ℝ (greenE f) x := fun x hx =>
    (hC1.contDiffAt (isOpen_ne_zero.mem_nhds hx)).differentiableAt one_ne_zero
  set ρ : Fin 3 → Fit.E3 → Fit.E3 := fun i x =>
    Om i (greenE f x) + greenE (dTrace (rotFam i) F hF) x
  have hρ : ∀ i, ContDiffOn ℝ 1 (ρ i) {x | x ≠ 0} := fun i =>
    ((Om i).contDiff.comp_contDiffOn hC1).add (contDiffOn_greenE (hg i) (hH0 i))
  have hρeq : ∀ i, ∀ x : Fit.E3, x ≠ 0 →
      fderiv ℝ (greenE f) (radE x) (Om i (radE x)) = ρ i x := fun i x hx => by
    exact fderiv_greenE_rot (rotFam i) hF (radE x) (hdiff _ (sph_ne_zero _))
  set Dform : Fit.E3 → Fit.E3 →L[ℝ] Fit.E3 := fun x =>
    ∑ i, ((‖x‖ ^ 2)⁻¹ • innerSL ℝ (Om i x)).smulRight (ρ i x)
  have hfd : ∀ x ∈ {x : Fit.E3 | x ≠ 0}, fderiv ℝ (greenE f) x = Dform x := fun x hx => by
    rw [fderiv_greenE_eq hx (hdiff _ (sph_ne_zero _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hρeq i x hx]
  have hD : ContDiffOn ℝ 1 Dform {x | x ≠ 0} := by
    refine ContDiffOn.sum fun i _ => ?_
    have hinv : ContDiffOn ℝ 1 (fun x : Fit.E3 => (‖x‖ ^ 2)⁻¹) {x | x ≠ 0} :=
      (contDiff_norm_sq ℝ).contDiffOn.inv fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
    have hin : ContDiff ℝ 1 fun x : Fit.E3 => innerSL ℝ (Om i x) :=
      ((innerSL ℝ).comp (Om i)).contDiff
    exact (hinv.smul hin.contDiffOn).smulRight (hρ i)
  have h := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := greenE f) (n := 1)
    isOpen_ne_zero
  rw [one_add_one_eq_two] at h
  refine h.2 ⟨fun x hx => (hdiff x hx).differentiableWithinAt, fun h1 => absurd h1 (by simp),
    hD.congr hfd⟩

/-! ## 6. Hölder maps on the sky -/

/-- `g` is `1/2`-Hölder on the sky with some nonnegative constant. -/
def IsHolder {E : Type*} [SeminormedAddCommGroup E] (g : Sph → E) : Prop :=
  ∃ H, 0 ≤ H ∧ HolderHalf g H

section IsHolderLemmas

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
lemma HolderHalf.continuous {g : Sph → E} {H : ℝ} (hg : HolderHalf g H) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y : Sph => ‖(y : Fit.E3) - x‖) (𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (continuous_subtype_val.tendsto x)
  have h2 : Tendsto (fun y : Sph => H * Real.sqrt ‖(y : Fit.E3) - x‖) (𝓝 x) (𝓝 0) := by
    have h3 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul H
    rw [Real.sqrt_zero, mul_zero] at h3
    exact h3
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => hg y x) h2

omit [NormedSpace ℝ E] in
lemma IsHolder.continuous {g : Sph → E} (hg : IsHolder g) : Continuous g :=
  hg.choose_spec.2.continuous

omit [NormedSpace ℝ E] in
lemma IsHolder.bounded {g : Sph → E} (hg : IsHolder g) : ∃ M, 0 ≤ M ∧ ∀ y, ‖g y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := Sph)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun y => (hM y (mem_univ y)).trans (le_max_left _ _)⟩

omit [NormedSpace ℝ E] in
lemma IsHolder.add {g h : Sph → E} (hg : IsHolder g) (hh : IsHolder h) :
    IsHolder fun y => g y + h y := by
  obtain ⟨H₁, h₁, hg⟩ := hg
  obtain ⟨H₂, h₂, hh⟩ := hh
  exact ⟨H₁ + H₂, add_nonneg h₁ h₂, hg.add hh⟩

lemma IsHolder.clm {g : Sph → E} (hg : IsHolder g) (L : E →L[ℝ] G) :
    IsHolder fun y => L (g y) := by
  obtain ⟨H, hH, hg⟩ := hg
  exact ⟨‖L‖ * H, mul_nonneg (norm_nonneg _) hH, hg.clm L⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
lemma IsHolder.prodMk {g : Sph → E} {h : Sph → G} (hg : IsHolder g) (hh : IsHolder h) :
    IsHolder fun y => (g y, h y) := by
  obtain ⟨H₁, h₁, hg⟩ := hg
  obtain ⟨H₂, h₂, hh⟩ := hh
  refine ⟨H₁ + H₂, add_nonneg h₁ h₂, fun x y => ?_⟩
  have hr := Real.sqrt_nonneg ‖(x : Fit.E3) - y‖
  rw [Prod.mk_sub_mk, norm_prod_le_iff]
  exact ⟨(hg x y).trans (by nlinarith), (hh x y).trans (by nlinarith)⟩

lemma IsHolder.apply {A : Sph → E →L[ℝ] G} {v : Sph → E} (hA : IsHolder A) (hv : IsHolder v) :
    IsHolder fun y => A y (v y) := by
  obtain ⟨MA, hMA0, hMA⟩ := hA.bounded
  obtain ⟨Mv, hMv0, hMv⟩ := hv.bounded
  obtain ⟨HA, hHA, hA⟩ := hA
  obtain ⟨Hv, hHv, hv⟩ := hv
  exact ⟨HA * Mv + MA * Hv, add_nonneg (mul_nonneg hHA hMv0) (mul_nonneg hMA0 hHv),
    hA.apply hv hMA hMv hHA hMA0⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
lemma IsHolder.comp_lipschitzOn {g : Sph → E} (hg : IsHolder g) {φ : E → G} {S : Set E} {L : ℝ}
    (hL : 0 ≤ L) (hgS : ∀ y, g y ∈ S) (hφ : ∀ a ∈ S, ∀ b ∈ S, ‖φ a - φ b‖ ≤ L * ‖a - b‖) :
    IsHolder fun y => φ (g y) := by
  obtain ⟨H, hH, hg⟩ := hg
  refine ⟨L * H, mul_nonneg hL hH, fun x y => (hφ _ (hgS x) _ (hgS y)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg x y) hL

/-- A `C¹` map of a Hölder map with values in a compact convex set is Hölder. -/
lemma IsHolder.comp_contDiff {g : Sph → E} (hg : IsHolder g) {φ : E → G} (hφ : ContDiff ℝ 1 φ)
    {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (hgK : ∀ y, g y ∈ K) :
    IsHolder fun y => φ (g y) := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_of_contDiff hφ hK hKc
  exact hg.comp_lipschitzOn hL hgK hLip

end IsHolderLemmas

lemma isHolder_coe : IsHolder fun y : Sph => (y : Fit.E3) :=
  ⟨2 * 1, by norm_num, holderHalf_of_lipschitz zero_le_one fun x y => by rw [one_mul]⟩

lemma isHolder_greenOp (f : SF) : IsHolder (greenOp f) :=
  ⟨14 * ‖f‖, by positivity, greenOp_holderHalf f⟩

/-! ## 7. Named steps of the bootstrap -/

/-- **Step 1 (`C⁰ → C^{0,1/2}`)**: `‖G f(x) - G f(x')‖ ≤ 14 ‖f‖ |x - x'|^{1/2}`. -/
theorem greenOp_holder_half_of_continuous (f : SF) : HolderHalf (greenOp f) (14 * ‖f‖) :=
  greenOp_holderHalf f

/-- **Step 2 (`C^{0,1/2} → C¹`)**: for a `1/2`-Hölder source, the degree-zero extension
`x ↦ G f(x/|x|)` is `C¹` off the origin. -/
theorem greenOp_C1_of_holder {f : SF} {H : ℝ} (hH : HolderHalf f H) (hH0 : 0 ≤ H) :
    ContDiffOn ℝ 1 (greenE f) {x | x ≠ 0} :=
  contDiffOn_greenE hH hH0

/-- **Step 2' (`C¹` sources give `C^{1,1/2}` fields)**: for the trace of an ambient `C¹` function
the degree-zero extension is `C¹` off the origin and its three rotational derivatives
`z ↦ D(G f)(z)[Ωᵢ z] = Ωᵢ G f(z) + G(L_Ωᵢ F)(z)` are `1/2`-Hölder on the sky. -/
theorem greenOp_C1_holder_of_C1 {F : Fit.E3 → ℝ} (hF : ContDiff ℝ 1 F) :
    ContDiffOn ℝ 1 (greenE (traceE F hF.continuous)) {x | x ≠ 0} ∧
      ∀ i, IsHolder fun z : Sph => fderiv ℝ (greenE (traceE F hF.continuous)) z (Om i z) := by
  obtain ⟨Hf, hHf0, hHf⟩ := exists_holderHalf_traceE hF
  have hC1 := contDiffOn_greenE hHf hHf0
  refine ⟨hC1, fun i => ?_⟩
  have e : (fun z : Sph => fderiv ℝ (greenE (traceE F hF.continuous)) z (Om i z)) =
      fun z => Om i (greenOp (traceE F hF.continuous) z) +
        greenOp (dTrace (rotFam i) F hF) z := funext fun z =>
    fderiv_greenE_rot (rotFam i) hF z
      ((hC1.contDiffAt (isOpen_ne_zero.mem_nhds (sph_ne_zero z))).differentiableAt one_ne_zero)
  rw [e]
  exact ((isHolder_greenOp _).clm (Om i)).add (isHolder_greenOp _)

/-- **Step 3 (`C^{1,1/2} → C²`)**: see `contDiffOn_greenE_two`. -/
theorem greenOp_C2_of_C1_holder {F : Fit.E3 → ℝ} (hF : ContDiff ℝ 1 F) {H : Fin 3 → ℝ}
    (hg : ∀ i, HolderHalf (dTrace (rotFam i) F hF) (H i)) (hH0 : ∀ i, 0 ≤ H i) :
    ContDiffOn ℝ 2 (greenE (traceE F hF.continuous)) {x | x ≠ 0} :=
  contDiffOn_greenE_two hF hg hH0

/-! ## 8. Step 4: the fixed-point bootstrap -/

lemma contDiff_of_contDiffOn_ne {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞} {g : E → G}
    (hg : ContDiffOn ℝ n g {x | x ≠ 0}) (h0 : ∀ᶠ y in 𝓝 (0 : E), g y = 0) : ContDiff ℝ n g := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    exact (contDiffAt_const (c := (0 : G))).congr_of_eventuallyEq h0
  · exact hg.contDiffAt ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hx)

/-- The cut-off profile on `E3`: `0` for `|x| ≤ 1/2`, `1` for `|x|² ≥ 1/2`. -/
def chiE (x : Fit.E3) : ℝ := Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)

lemma contDiff_chiE {k : ℕ∞} : ContDiff ℝ k chiE :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

lemma chiE_eventually_zero : ∀ᶠ x in 𝓝 (0 : Fit.E3), chiE x = 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : Fit.E3) (by norm_num : (0:ℝ) < 1 / 2)] with x hx
  rw [mem_ball_zero_iff] at hx
  refine Real.smoothTransition.zero_of_nonpos ?_
  nlinarith [norm_nonneg x]

lemma chiE_eventually_one (y : Sph) : ∀ᶠ x in 𝓝 (y : Fit.E3), chiE x = 1 := by
  have h : (3 / 4 : ℝ) < ‖(y : Fit.E3)‖ := by rw [norm_sph]; norm_num
  filter_upwards [(continuous_norm.tendsto _).eventually (lt_mem_nhds h)] with x hx
  refine Real.smoothTransition.one_of_one_le ?_
  nlinarith

lemma chiE_sph (y : Sph) : chiE y = 1 := (chiE_eventually_one y).self_of_nhds

/-- The cut-off ambient extension `v ↦ χ(|v|²) G f(v/|v|)` in `V3` coordinates. -/
def greenV (f : SF) (v : V3) : V3 := cutoff v • WithLp.ofLp (greenE f (WithLp.toLp 2 v))

lemma greenV_pt (f : SF) (y : Sph) : greenV f (pt y) = WithLp.ofLp (greenOp f y) := by
  unfold greenV
  rw [cutoff_of_unit (ofLp_dot_self y), one_smul]
  congr 1
  exact greenE_sph f y

lemma greenV_trace (f : SF) (y : Sph) : WithLp.toLp 2 (greenV f (pt y)) = greenOp f y := by
  rw [greenV_pt]

lemma greenV_tangent (f : SF) (x : V3) (hx : x ⬝ᵥ x = 1) : greenV f x ⬝ᵥ x = 0 := by
  set y : Sph := ⟨WithLp.toLp 2 x, mem_sphere_zero_iff_norm.2 (norm_toLp_eq_one hx)⟩
  have hy : pt y = x := rfl
  rw [← hy, greenV_pt]
  exact greenOp_tangent f y

lemma contDiff_greenV {f : SF} (h : ContDiffOn ℝ 2 (greenE f) {x | x ≠ 0}) :
    ContDiff ℝ 2 (greenV f) := by
  refine contDiff_of_contDiffOn_ne ?_ ?_
  · have hm : MapsTo (WithLp.toLp 2 : V3 → Fit.E3) {v | v ≠ 0} {x | x ≠ 0} := fun v hv h0 =>
      hv (by simpa using h0)
    exact (contDiff_cutoff (k := 2)).contDiffOn.smul
      (PiLp.contDiff_ofLp.comp_contDiffOn (h.comp PiLp.contDiff_toLp.contDiffOn hm))
  · have h : (0 : V3) ⬝ᵥ 0 < 1 / 4 := by simp
    filter_upwards [(contDiff_dot_self (k := 0)).continuous.continuousAt.eventually_lt
      continuousAt_const h] with v hv
    rw [greenV, cutoff, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

/-- **Step 4 of the Schauder bootstrap: continuous fixed points are `C²`.** Let `Ψ : ℝ³ × ℝ³ → ℝ`
be `C²` and let the continuous tangent field `b` solve the fixed-point equation `b = G s` for the
Nemytskii source `s(x) = Ψ(x, b(x))`. Then `x ↦ G s(x/|x|)` is `C²` off the origin, and `b` is the
trace of the ambient `C²` tangent field `greenV s`, which solves `div_S = s - ⟨s⟩` and
`curl_S = 0` at every point of the sky.

The chain is `C⁰ → C^{0,1/2}` (Step 1, for `b` and then for `s`), `C^{0,1/2} → C¹` (Step 2),
`C¹ → C^{1,1/2}` (the commutator identity `D(G s)[Ωz] = Ω G s + G(L_Ω F)` with Step 1, for the
ambient `C¹` source `F = χ Ψ(·, G s(·/|·|))`, whose rotational derivatives
`L_Ω F = DΨ(x, b)[Ωx, Ωb + G(L_Ω F)]` are then Hölder), and `C^{1,1/2} → C²` (Step 3). -/
theorem fixedPoint_bootstraps_to_C2 {Ψ : Fit.E3 × Fit.E3 → ℝ} (hΨ : ContDiff ℝ 2 Ψ) {s : SF}
    {b : Fld} (hs : ∀ y : Sph, s y = Ψ ((y : Fit.E3), b y)) (hb : b = greenOp s) :
    ContDiffOn ℝ 2 (greenE s) {x | x ≠ 0} ∧ ContDiff ℝ 2 (greenV s) ∧
      (∀ x : V3, x ⬝ᵥ x = 1 → greenV s x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, WithLp.toLp 2 (greenV s (pt x)) = b x) ∧
      (∀ θ φ : ℝ, divS (greenV s) θ φ = s (skyPt (θ, φ)) - avg s) ∧
      ∀ θ φ : ℝ, curlS (greenV s) θ φ = 0 := by
  -- Step 1: the fixed point and the source are Hölder.
  have hbH : IsHolder b := by rw [hb]; exact isHolder_greenOp s
  set K : Set (Fit.E3 × Fit.E3) := Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 ‖b‖
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKc : Convex ℝ K := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hgK : ∀ y : Sph, ((y : Fit.E3), b y) ∈ K := fun y =>
    ⟨sph_mem_closedBall y, mem_closedBall_zero_iff.2 (b.norm_coe_le_norm y)⟩
  have hgH : IsHolder fun y : Sph => ((y : Fit.E3), b y) := isHolder_coe.prodMk hbH
  have hsH : IsHolder s := by
    have h := hgH.comp_contDiff (hΨ.of_le (by norm_num)) hK hKc hgK
    have e : (⇑s) = fun y : Sph => Ψ ((y : Fit.E3), b y) := funext hs
    rw [e]
    exact h
  -- Step 2: the Green field is `C¹` off the origin.
  obtain ⟨Hs, hHs0, hHs⟩ := hsH
  have hC1 : ContDiffOn ℝ 1 (greenE s) {x | x ≠ 0} := contDiffOn_greenE hHs hHs0
  have hd : ∀ x : Fit.E3, x ≠ 0 → DifferentiableAt ℝ (greenE s) x := fun x hx =>
    (hC1.contDiffAt (isOpen_ne_zero.mem_nhds hx)).differentiableAt one_ne_zero
  -- The ambient `C¹` source.
  set F : Fit.E3 → ℝ := fun x => chiE x * Ψ (x, greenE s x) with hF_def
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_of_contDiffOn_ne ?_ ?_
    · exact (contDiff_chiE (k := 1)).contDiffOn.mul
        ((hΨ.of_le (by norm_num)).comp_contDiffOn (contDiffOn_id.prodMk hC1))
    · filter_upwards [chiE_eventually_zero] with x hx
      simp only [F, hx, zero_mul]
  have htrace : traceE F hF.continuous = s := ContinuousMap.ext fun y => by
    rw [traceE_apply]
    simp only [F]
    rw [chiE_sph y, one_mul, greenE_sph, ← hb, hs]
  -- The rotational derivatives of the source are Hölder.
  have hrot : ∀ i, IsHolder (dTrace (rotFam i) F hF) := fun i => by
    have hA : IsHolder fun y : Sph => fderiv ℝ Ψ ((y : Fit.E3), b y) :=
      hgH.comp_contDiff (hΨ.fderiv_right (m := 1) (by norm_num)) hK hKc hgK
    have hv : IsHolder fun y : Sph =>
        (Om i y, Om i (b y) + greenOp (dTrace (rotFam i) F hF) y) :=
      (isHolder_coe.clm (Om i)).prodMk ((hbH.clm (Om i)).add (isHolder_greenOp _))
    have e : ⇑(dTrace (rotFam i) F hF) = fun y : Sph => fderiv ℝ Ψ ((y : Fit.E3), b y)
        (Om i y, Om i (b y) + greenOp (dTrace (rotFam i) F hF) y) := by
      funext y
      rw [dTrace_apply]
      have hdB : DifferentiableAt ℝ (greenE s) y := hd _ (sph_ne_zero y)
      have hloc : F =ᶠ[𝓝 (y : Fit.E3)] fun x => Ψ (x, greenE s x) := by
        filter_upwards [chiE_eventually_one y] with x hx
        simp only [F, hx, one_mul]
      have hP : HasFDerivAt (fun x => Ψ (x, greenE s x))
          ((fderiv ℝ Ψ ((y : Fit.E3), greenE s y)).comp
            ((ContinuousLinearMap.id ℝ Fit.E3).prod (fderiv ℝ (greenE s) y))) (y : Fit.E3) :=
        ((hΨ.differentiable (by norm_num)) ((y : Fit.E3), greenE s y)).hasFDerivAt.comp
          (y : Fit.E3) ((hasFDerivAt_id _).prodMk hdB.hasFDerivAt)
      have hr := fderiv_greenE_rot (rotFam i) hF y (by rw [htrace]; exact hdB)
      rw [htrace] at hr
      rw [hloc.fderiv_eq, hP.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, hr, greenE_sph, ← hb]
      rfl
    rw [e]
    exact hA.apply hv
  choose H hH0 hHH using hrot
  -- Step 3: `C^{1,1/2} → C²`.
  have hC2 : ContDiffOn ℝ 2 (greenE s) {x | x ≠ 0} := by
    have h := contDiffOn_greenE_two hF hHH hH0
    rwa [htrace] at h
  -- The ambient field and its equations.
  have hB := contDiff_greenV hC2
  have hB1 : ContDiff ℝ 1 (greenV s) := hB.of_le (by norm_num)
  have htr : ∀ x : Sph, WithLp.toLp 2 (greenV s (pt x)) = greenOp s x := greenV_trace s
  refine ⟨hC2, hB, greenV_tangent s, fun x => by rw [htr, hb], fun θ φ => ?_, fun θ φ => ?_⟩
  · exact divS_eq_of_trace_greenOp hB1 (greenV_tangent s) htr θ φ
  · exact curlS_eq_of_trace_greenOp hB1 (greenV_tangent s) htr θ φ

/-! ## 9. Theorem 12 and round-generator Penrose from `C²` Nemytskii sources -/

section Fit

open NullPenrose.Theorem12Fit

/-- **`C²` Nemytskii sources at the fixed points of `𝓕_1`**: at every fixed point `(a, b) ∈ 𝒪_*`
the source is `2𝒮_1(a, b)(x) = Ψ(x, b(x))` for some `C²` function `Ψ` of the point and of the
**value** of the field. Nothing is assumed about the regularity of `b` itself, which is only
continuous; the bootstrap `fixedPoint_bootstraps_to_C2` supplies it. -/
def SmoothSources (X : FitData) : Prop :=
  ∀ a : ℝ, ∀ b : Fld, (a, b) ∈ X.O → X.Hom greenOp 1 (a, b) = (a, b) →
    ∃ Ψ : Fit.E3 × Fit.E3 → ℝ, ContDiff ℝ 2 Ψ ∧
      ∀ x : Sph, 2 * X.Sc (1, a, b) x = Ψ ((x : Fit.E3), b x)

/-- `SmoothSources` is weaker than `RegularSources` (take `Ψ` independent of the field value). -/
theorem smoothSources_of_regularSources {X : FitData} (h : RegularSources X) :
    SmoothSources X := fun a b hp hfix => by
  obtain ⟨F, hF, hS⟩ := h a b hp hfix
  exact ⟨fun q => F (WithLp.ofLp q.1), hF.comp (PiLp.contDiff_ofLp.comp contDiff_fst),
    fun x => hS x⟩

/-- **The Schauder bootstrap discharges `RegularFixedPoints`** from `C²` Nemytskii sources. -/
theorem regularFixedPoints_of_smoothSources {X : FitData} (h : SmoothSources X) :
    RegularFixedPoints X := fun a b hp hfix => by
  obtain ⟨Ψ, hΨ, hS⟩ := h a b hp hfix
  have hb := fixedPoint_eq_greenOp X hfix
  obtain ⟨-, hB, htan, htr, -⟩ := fixedPoint_bootstraps_to_C2 hΨ
    (s := (2 : ℝ) • X.Sc (1, a, b)) (fun y => by rw [ContinuousMap.smul_apply, smul_eq_mul, hS])
    hb
  exact ⟨greenV _, hB, htan, htr⟩

/-- `EllipticRegularity` for the concrete Green operator from `C²` Nemytskii sources. -/
theorem ellipticRegularity_greenOp_of_smoothSources {X : FitData} (h : SmoothSources X) :
    EllipticRegularity X greenOp :=
  ellipticRegularity_greenOp_of_regular (regularFixedPoints_of_smoothSources h)

/-- **Theorem 12 (`thm:fit`), solved form, with the Schauder bootstrap**: under the a priori
bounds and `C²` Nemytskii sources, `𝓕_1` has a fixed point `(a, b) ∈ 𝒪_*` whose field is the trace
of an ambient `C²` tangent field `B` with `div_S B = 2𝒮_1` and `curl_S B = 0`. -/
theorem thm_fit_schauder (X : FitData) (P : FitApriori X greenOp) (h : SmoothSources X) :
    ∃ a : ℝ, ∃ b : Fld, ∃ B : V3 → V3, (a, b) ∈ X.O ∧ X.Hom greenOp 1 (a, b) = (a, b) ∧
      ContDiff ℝ 2 B ∧ (∀ x : V3, x ⬝ᵥ x = 1 → B x ⬝ᵥ x = 0) ∧
      (∀ x : Sph, WithLp.toLp 2 (B (pt x)) = b x) ∧
      (∀ θ φ : ℝ, divS B θ φ = 2 * X.Sc (1, a, b) (skyPt (θ, φ))) ∧
      ∀ θ φ : ℝ, curlS B θ φ = 0 :=
  thm_fit_greenOp_solved X P (regularFixedPoints_of_smoothSources h)

/-- **`2𝓔_* ≥ a∘` for round-generator data with the Schauder bootstrap.** -/
theorem round_penrose_schauder (Dt : RoundDatum) (P : FitApriori Dt.toFitData greenOp)
    (h : SmoothSources Dt.toFitData) : Dt.aCirc ≤ Dt.flatE2 :=
  round_penrose_greenOp Dt P (regularFixedPoints_of_smoothSources h)

/-- **Schwarzschild rigidity of the equality case**, with the Schauder bootstrap. -/
theorem round_penrose_schauder_rigidity (Dt : RoundDatum) (P : FitApriori Dt.toFitData greenOp)
    (h : SmoothSources Dt.toFitData) (heq : Dt.flatE2 = Dt.aCirc) :
    (∀ ω : ℝ × ℝ, Dt.uA (nVec ω.1 ω.2) = Dt.aCirc) ∧ (∀ ω ∈ skyDomain, Dt.p0 ω = 0) ∧
      ∀ ω ∈ skyDomain, Dt.Cv ω = 0 :=
  round_penrose_greenOp_rigidity Dt P (regularFixedPoints_of_smoothSources h) heq

end Fit

end

end NullPenrose.Potential.Schauder
