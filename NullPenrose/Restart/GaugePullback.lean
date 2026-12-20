module

public import NullPenrose.Restart.CoordinateBianchi

/-!
# Coordinate changes for the characteristic gauges

The coordinate pullback calculation is shared with the companion Stationary
Ends development. This portion only uses the second Bianchi library's metric
calculus. The Jacobian is written with the target index first.
-/

@[expose] public section

namespace NullPenrose.Curvature

open Finset Filter Topology Matrix

section PullbackCalculus

variable {n : ℕ}

/-- The Jacobian matrix `J i a = ∂ₐ Φⁱ` of a map `Φ : ℝⁿ → ℝⁿ`. -/
noncomputable def jacMat (Φ : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i a => pd a (fun z => Φ z i) y

theorem jacMat_apply_eq {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ y) (i a : Fin n) :
    jacMat Φ y i a = fderiv ℝ Φ y (Pi.single a 1) i := by
  have h : HasFDerivAt (fun z => Φ z i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (fderiv ℝ Φ y)) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp y
      hΦ.hasFDerivAt
  simp only [jacMat, Matrix.of_apply]
  rw [pd_of_hasFDerivAt h]
  rfl

theorem fderiv_single_eq_sum {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ y) (b : Fin n) :
    fderiv ℝ Φ y (Pi.single b 1) = ∑ m, jacMat Φ y m b • (Pi.single m 1 : Fin n → ℝ) := by
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [jacMat_apply_eq hΦ]

/-- **The chain rule in coordinates**: `∂_b (f ∘ Φ) = Σₘ (∂_b Φᵐ) (∂ₘ f) ∘ Φ`. -/
theorem pd_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (Φ y)) (hΦ : DifferentiableAt ℝ Φ y) (b : Fin n) :
    pd b (fun z => f (Φ z)) y = ∑ m, jacMat Φ y m b • pd m f (Φ y) := by
  rw [pd, fderiv_fun_comp y hf hΦ, ContinuousLinearMap.comp_apply, fderiv_single_eq_sum hΦ,
    map_sum]
  simp only [map_smul, pd]

theorem differentiableAt_comp_entry {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y)) (hΦ : DifferentiableAt ℝ Φ y)
    (a b : Fin n) : DifferentiableAt ℝ (fun z => g (Φ z) a b) y :=
  (hg a b).comp y hΦ

/-- The derivative of a matrix field composed with `Φ`: `∂_l (g ∘ Φ) = Σₘ Jᵐ_l (∂ₘ g) ∘ Φ`. -/
theorem dMat_comp {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y)) (hΦ : DifferentiableAt ℝ Φ y)
    (l : Fin n) : dMat (fun z => g (Φ z)) l y = ∑ m, jacMat Φ y m l • dMat g m (Φ y) := by
  ext a b
  simp only [dMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact pd_comp (f := fun z => g z a b) (hg a b) hΦ l

theorem differentiableAt_mul_entry {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hA : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x)
    (hB : ∀ p q, DifferentiableAt ℝ (fun y => B y p q) x) (p q : Fin n) :
    DifferentiableAt ℝ (fun y => (A y * B y) p q) x := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hA p k).fun_mul (hB k q)

/-- **The product rule for matrix fields**: `∂ₐ (A B) = (∂ₐ A) B + A ∂ₐ B`. -/
theorem dMat_mul {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x)
    (hB : ∀ p q, DifferentiableAt ℝ (fun y => B y p q) x) (a : Fin n) :
    dMat (fun y => A y * B y) a x = dMat A a x * B x + A x * dMat B a x := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [pd_sum _ (fun k _ => (hA p k).fun_mul (hB k q))]
  simp only [pd_mul (hA _ _) (hB _ _), Finset.sum_add_distrib]

theorem dMat_add {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hA : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x)
    (hB : ∀ p q, DifferentiableAt ℝ (fun y => B y p q) x) (a : Fin n) :
    dMat (fun y => A y + B y) a x = dMat A a x + dMat B a x := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.add_apply]
  exact pd_add (hA p q) (hB p q) a

theorem dMat_transpose (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : Fin n) :
    dMat (fun y => (A y)ᵀ) a x = (dMat A a x)ᵀ := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.transpose_apply]

theorem dMat_congr {A B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : A =ᶠ[𝓝 x] B) (a : Fin n) : dMat A a x = dMat B a x := by
  ext p q
  simp only [dMat, Matrix.of_apply]
  exact pd_congr (h.mono fun y hy => by rw [hy]) a

theorem dMat_eventually_const {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} (h : A =ᶠ[𝓝 x] fun _ => C) (a : Fin n) : dMat A a x = 0 := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.zero_apply]
  exact pd_eventually_const (h.mono fun y hy => by rw [hy]) a

/-- The second derivatives of `Φ`: `hessMat Φ b y p c = ∂_b ∂_c Φᵖ = ∂_b J p c`. -/
noncomputable def hessMat (Φ : (Fin n → ℝ) → Fin n → ℝ) (b : Fin n) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  dMat (jacMat Φ) b y

theorem contDiffAt_jacMat {m k : WithTop ℕ∞} {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hΦ : ContDiffAt ℝ k Φ y) (hmk : m + 1 ≤ k) (i a : Fin n) :
    ContDiffAt ℝ m (fun z => jacMat Φ z i a) y :=
  contDiffAt_pd (contDiffAt_pi.1 hΦ i) hmk a

theorem hessMat_symm {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ} (hΦ : ContDiffAt ℝ 2 Φ y)
    (b p c : Fin n) : hessMat Φ b y p c = hessMat Φ c y p b := by
  simp only [hessMat, dMat, jacMat, Matrix.of_apply]
  exact pd_comm (contDiffAt_pi.1 hΦ p) b c

/-! #### Point algebra of the Christoffel transformation law -/

/-- The derivative `∂_l (Jᵀ G J)_{pq}` of a pulled-back metric in point form, with `T l = ∂_l J`
and `dG m = (∂ₘ g) ∘ Φ`. -/
noncomputable def pullDAt (J G : Matrix (Fin n) (Fin n) ℝ) (T dG : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (l p q : Fin n) : ℝ :=
  ∑ i, ∑ j, (T l i p * G i j * J j q + J i p * G i j * T l j q) +
    ∑ i, ∑ m, ∑ j, J i p * J m l * dG m i j * J j q

/-- `Σᵢ Σₘ Σⱼ f = Σₘ Σⱼ Σᵢ f`. -/
theorem sum3_rotate' {β : Type*} [AddCommMonoid β] (f : Fin n → Fin n → Fin n → β) :
    ∑ i, ∑ m, ∑ j, f i m j = ∑ m, ∑ j, ∑ i, f i m j := by
  calc ∑ i, ∑ m, ∑ j, f i m j = ∑ m, ∑ i, ∑ j, f i m j := Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ i, f i m j := Finset.sum_congr rfl fun m _ => Finset.sum_comm

/-- The combination `∂_b g'_{lc} + ∂_c g'_{lb} - ∂_l g'_{bc}` of a pulled-back metric is
`2 Jⁱ_l G_{ip} (Γᵖₘⱼ Jᵐ_b Jʲ_c + ∂_b ∂_c Φᵖ)`. -/
theorem pullDAt_comb {J G H : Matrix (Fin n) (Fin n) ℝ} {T dG : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (hH : Hᵀ = H) (hHG : H * G = 1) (hT : ∀ b p c, T b p c = T c p b)
    (l b c : Fin n) :
    pullDAt J G T dG b l c + pullDAt J G T dG c l b - pullDAt J G T dG l b c =
      2 * ∑ i, J i l * ∑ p, G i p *
        (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) := by
  have hGs : ∀ i j, G i j = G j i := symm_apply_of_transpose hG
  -- the second-derivative part
  have hT1 : ∑ i, ∑ j, T b i l * G i j * J j c = ∑ i, ∑ j, T l i b * G i j * J j c :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hT b i l]
  have hT2 : ∑ i, ∑ j, T c i l * G i j * J j b = ∑ i, ∑ j, J i b * G i j * T l j c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [hT c i l, hGs i j]; ring
  have hT3 : ∑ i, ∑ j, J i l * G i j * T c j b = ∑ i, ∑ j, J i l * G i j * T b j c :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hT c j b]
  -- the first-derivative part, reindexed to `Σᵢ Σₘ Σⱼ Jⁱ_l Jᵐ_b Jʲ_c (·)`
  have hD2 : ∑ i, ∑ m, ∑ j, J i l * J m c * dG m i j * J j b =
      ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * dG j i m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  have hD3 : ∑ i, ∑ m, ∑ j, J i b * J m l * dG m i j * J j c =
      ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * dG i m j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hlow : ∀ i m j, ∑ p, G i p * chrAt H dG p m j =
      (1 / 2) * (dG m i j + dG j i m - dG i m j) := fun i m j => by
    rw [← chrAt_lower hH hHG m j i]
    exact Finset.sum_congr rfl fun p _ => by rw [hGs i p]; ring
  have hR : 2 * ∑ i, J i l * ∑ p, G i p *
      (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) =
      ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * (dG m i j + dG j i m - dG i m j) +
        2 * ∑ i, ∑ j, J i l * G i j * T b j c := by
    have e : ∀ i, J i l * ∑ p, G i p * (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) =
        (1 / 2) * ∑ m, ∑ j, J i l * J m b * J j c * (dG m i j + dG j i m - dG i m j) +
          ∑ j, J i l * G i j * T b j c := fun i => by
      have e1 : ∑ p, G i p * (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) =
          ∑ m, ∑ j, J m b * J j c * ∑ p, G i p * chrAt H dG p m j + ∑ p, G i p * T b p c := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [sum3_rotate']
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun p _ => by ring
      rw [e1]
      simp only [hlow, Finset.mul_sum, mul_add]
      congr 1
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hR]
  simp only [pullDAt, Finset.sum_add_distrib]
  rw [hT1, hT2, hT3, hD2, hD3]
  have hsplit : ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * (dG m i j + dG j i m - dG i m j) =
      ∑ i, ∑ m, ∑ j, J i l * J m b * dG m i j * J j c +
        ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * dG j i m -
        ∑ i, ∑ m, ∑ j, J i l * J m b * J j c * dG i m j := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have e2 : 2 * ∑ i, ∑ j, J i l * G i j * T b j c =
      ∑ i, ∑ j, J i l * G i j * T b j c + ∑ i, ∑ j, J i l * G i j * T b j c := by ring
  rw [e2]
  ring

/-- **The Christoffel transformation law, point form**: for `H' D = ` the inverse and derivative of
a pulled-back metric, `Γ'ᵏ_bc = Kᵏₚ (Γᵖₘⱼ Jᵐ_b Jʲ_c + Tₚ_bc)` with `K = H' Jᵀ G`. -/
theorem chrAt_pull {J G H H' : Matrix (Fin n) (Fin n) ℝ} {T dG : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (hH : Hᵀ = H) (hHG : H * G = 1) (hT : ∀ b p c, T b p c = T c p b)
    (k b c : Fin n) :
    chrAt H' (fun l => Matrix.of fun p q => pullDAt J G T dG l p q) k b c =
      ∑ p, (H' * Jᵀ * G) k p * (∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c) := by
  set W : Fin n → ℝ := fun p => ∑ m, ∑ j, chrAt H dG p m j * J m b * J j c + T b p c with hW
  have hcomb := pullDAt_comb (J := J) (dG := dG) hG hH hHG hT
  show (1 / 2) * ∑ l, H' k l * (pullDAt J G T dG b l c + pullDAt J G T dG c l b -
    pullDAt J G T dG l b c) = ∑ p, (H' * Jᵀ * G) k p * W p
  have e1 : ∀ l, (1 / 2) * (H' k l * (pullDAt J G T dG b l c + pullDAt J G T dG c l b -
      pullDAt J G T dG l b c)) = ∑ i, ∑ p, H' k l * J i l * G i p * W p := fun l => by
    rw [hcomb l b c]
    calc (1 / 2) * (H' k l * (2 * ∑ i, J i l * ∑ p, G i p * W p)) =
        H' k l * ∑ i, J i l * ∑ p, G i p * W p := by ring
      _ = ∑ i, ∑ p, H' k l * J i l * G i p * W p := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ => e1 l, sum3_rotate]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

theorem dMat_smul {f : (Fin n → ℝ) → ℝ} {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hA : ∀ p q, DifferentiableAt ℝ (fun y => A y p q) x) (a : Fin n) :
    dMat (fun y => f y • A y) a x = pd a f x • A x + f x • dMat A a x := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact pd_mul hf (hA p q) a

theorem dMat_sum {ι : Type*} (s : Finset ι) {A : ι → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hA : ∀ i ∈ s, ∀ p q, DifferentiableAt ℝ (fun y => A i y p q) x) (a : Fin n) :
    dMat (fun y => ∑ i ∈ s, A i y) a x = ∑ i ∈ s, dMat (A i) a x := by
  ext p q
  simp only [dMat, Matrix.of_apply, Matrix.sum_apply]
  exact pd_sum s (fun i hi => hA i hi p q) a

/-! #### The pullback metric and the Christoffel transformation law -/

/-- The pullback metric `Φ^* g = Jᵀ g(Φ) J`. -/
noncomputable def pullMetric (Φ : (Fin n → ℝ) → Fin n → ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
  fun y => (jacMat Φ y)ᵀ * g (Φ y) * jacMat Φ y

/-- The transfer matrix `K = g'⁻¹ Jᵀ g(Φ)`; it is `J⁻¹` when `g'⁻¹` inverts the pullback. -/
noncomputable def pullK (Φ : (Fin n → ℝ) → Fin n → ℝ)
    (g gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  gi' y * (jacMat Φ y)ᵀ * g (Φ y)

theorem dMat_pullMetric {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y)) (hΦ : ContDiffAt ℝ 2 Φ y)
    (l : Fin n) :
    dMat (pullMetric Φ g) l y = Matrix.of fun p q => pullDAt (jacMat Φ y) (g (Φ y))
      (fun b => hessMat Φ b y) (fun m => dMat g m (Φ y)) l p q := by
  have hΦd : DifferentiableAt ℝ Φ y := hΦ.differentiableAt (by norm_num)
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hJt : ∀ p q, DifferentiableAt ℝ (fun z => (jacMat Φ z)ᵀ p q) y := fun p q => hJ q p
  have hgΦ := differentiableAt_comp_entry hg hΦd
  have h1 : ∀ p q, DifferentiableAt ℝ (fun z => ((jacMat Φ z)ᵀ * g (Φ z)) p q) y :=
    differentiableAt_mul_entry hJt hgΦ
  rw [show pullMetric Φ g = fun z => (jacMat Φ z)ᵀ * g (Φ z) * jacMat Φ z from rfl,
    dMat_mul h1 hJ, dMat_mul hJt hgΦ, dMat_transpose, dMat_comp hg hΦd]
  ext p q
  simp only [pullDAt, hessMat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have e1 : ∑ j, ∑ i, dMat (jacMat Φ) l y i p * g (Φ y) i j * jacMat Φ y j q =
      ∑ i, ∑ j, dMat (jacMat Φ) l y i p * g (Φ y) i j * jacMat Φ y j q := Finset.sum_comm
  have e2 : ∑ m, ∑ j, ∑ i, jacMat Φ y i p * (jacMat Φ y m l * dMat g m (Φ y) i j) *
      jacMat Φ y j q = ∑ i, ∑ m, ∑ j, jacMat Φ y i p * jacMat Φ y m l * dMat g m (Φ y) i j *
      jacMat Φ y j q := by
    rw [← sum3_rotate']
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have e3 : ∑ j, ∑ i, jacMat Φ y i p * g (Φ y) i j * dMat (jacMat Φ) l y j q =
      ∑ i, ∑ j, jacMat Φ y i p * g (Φ y) i j * dMat (jacMat Φ) l y j q := Finset.sum_comm
  rw [e1, e2, e3]
  ring

/-- **The Christoffel transformation law**: `Γ(Φ^* g)ᵏ_bc = Kᵏₚ (Γᵖₘⱼ(Φ) Jᵐ_b Jʲ_c + ∂_b∂_cΦᵖ)`
with `K = g'⁻¹ Jᵀ g(Φ)`, for any field `g'⁻¹` (the inverse of the pullback in applications). -/
theorem christoffel_pull {g gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ} (hgN : MetricNear g gi (Φ y))
    (hΦ : ContDiffAt ℝ 2 Φ y) (k b c : Fin n) :
    christoffel (pullMetric Φ g) gi' k b c y =
      ∑ p, pullK Φ g gi' y k p * (∑ m, ∑ j, christoffel g gi p m j (Φ y) * jacMat Φ y m b *
        jacMat Φ y j c + hessMat Φ b y p c) := by
  rw [christoffel, show (fun l => dMat (pullMetric Φ g) l y) = fun l => Matrix.of fun p q =>
    pullDAt (jacMat Φ y) (g (Φ y)) (fun b => hessMat Φ b y) (fun m => dMat g m (Φ y)) l p q
    from funext fun l => dMat_pullMetric hgN.diff hΦ l]
  exact chrAt_pull hgN.symm_at hgN.inv_symm hgN.inv_mul (hessMat_symm hΦ) k b c

/-- The pulled-back connection part `Â_c = Σᵢ Jⁱ_c Aᵢ(Φ)`. -/
noncomputable def pullConnHat (Φ : (Fin n → ℝ) → Fin n → ℝ)
    (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (c : Fin n) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, jacMat Φ y i c • connMat (chrArr g gi (Φ y)) i

/-- **The Christoffel law as a gauge transformation**: `A'_c = K Â_c J + K ∂_c J`. -/
theorem connMat_pull {g gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ} (hgN : MetricNear g gi (Φ y))
    (hΦ : ContDiffAt ℝ 2 Φ y) (c : Fin n) :
    connMat (chrArr (pullMetric Φ g) gi' y) c =
      pullK Φ g gi' y * pullConnHat Φ g gi c y * jacMat Φ y + pullK Φ g gi' y * hessMat Φ c y := by
  ext a b
  have hR : (pullK Φ g gi' y * pullConnHat Φ g gi c y * jacMat Φ y +
      pullK Φ g gi' y * hessMat Φ c y) a b =
      ∑ m, ∑ j, ∑ p, pullK Φ g gi' y a p * christoffel g gi p m j (Φ y) * jacMat Φ y m c *
        jacMat Φ y j b + ∑ p, pullK Φ g gi' y a p * hessMat Φ c y p b := by
    simp only [Matrix.add_apply, Matrix.mul_apply, pullConnHat, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, connMat, chrArr, Matrix.of_apply, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => by ring
  rw [hR]
  show christoffel (pullMetric Φ g) gi' a c b y = _
  rw [christoffel_pull hgN hΦ a c b]
  have e : ∀ p, pullK Φ g gi' y a p * (∑ m, ∑ j, christoffel g gi p m j (Φ y) * jacMat Φ y m c *
      jacMat Φ y j b + hessMat Φ c y p b) = ∑ m, ∑ j, pullK Φ g gi' y a p *
      christoffel g gi p m j (Φ y) * jacMat Φ y m c * jacMat Φ y j b +
      pullK Φ g gi' y a p * hessMat Φ c y p b := fun p => by
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun p _ => e p, Finset.sum_add_distrib, sum3_rotate']

end PullbackCalculus

/-! ### Covariance of the curvature -/

section CurvatureCovariance

variable {n : ℕ}

/-- **Gauge covariance of the curvature, point form**: for `J K = 1`, the connection
`A'_c = K Âc J + K Tc` with derivative `∂ₐ A'_c = (∂ₐK) Âc J + K (∂ₐÂc) J + K Âc Tₐ + (∂ₐK) Tc +
K ∂ₐTc`, `∂ₐ K = -K Tₐ K`, has curvature `K (∂ₐÂc - ∂cÂₐ + [Âₐ, Âc]) J`. -/
theorem gauge_curv_point {K J : Matrix (Fin n) (Fin n) ℝ} (hJK : J * K = 1)
    (Ah T : Fin n → Matrix (Fin n) (Fin n) ℝ) (dAh dT : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hdT : ∀ a c, dT a c = dT c a) (a c : Fin n) :
    ((-(K * T a * K)) * Ah c * J + K * dAh a c * J + K * Ah c * T a + (-(K * T a * K)) * T c +
        K * dT a c) -
      ((-(K * T c * K)) * Ah a * J + K * dAh c a * J + K * Ah a * T c + (-(K * T c * K)) * T a +
        K * dT c a) +
      (K * Ah a * J + K * T a) * (K * Ah c * J + K * T c) -
      (K * Ah c * J + K * T c) * (K * Ah a * J + K * T a) =
    K * (dAh a c - dAh c a + Ah a * Ah c - Ah c * Ah a) * J := by
  have e1 : (K * Ah a * J + K * T a) * (K * Ah c * J + K * T c) =
      K * Ah a * (J * K) * Ah c * J + K * Ah a * (J * K) * T c + K * T a * K * Ah c * J +
        K * T a * K * T c := by noncomm_ring
  have e2 : (K * Ah c * J + K * T c) * (K * Ah a * J + K * T a) =
      K * Ah c * (J * K) * Ah a * J + K * Ah c * (J * K) * T a + K * T c * K * Ah a * J +
        K * T c * K * T a := by noncomm_ring
  rw [e1, e2, hJK, hdT c a]
  noncomm_ring

/-- **The pulled-back connection curvature**: for `Âc = Σᵢ Jⁱ_c Aᵢ` and
`∂ₐÂc = Σᵢ (∂ₐJⁱ_c) Aᵢ + Σᵢ Jⁱ_c Σₘ Jᵐₐ ∂ₘAᵢ` with `∂ₐJⁱ_c = ∂cJⁱₐ`,
`∂ₐÂc - ∂cÂₐ + [Âₐ, Âc] = Σₘ Σᵢ Jᵐₐ Jⁱ_c Fₘᵢ`. -/
theorem pullHat_curv {J : Matrix (Fin n) (Fin n) ℝ} (A hJ : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (dA : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ a i c, hJ a i c = hJ c i a)
    (a c : Fin n) :
    (∑ i, hJ a i c • A i + ∑ i, J i c • ∑ m, J m a • dA m i) -
      (∑ i, hJ c i a • A i + ∑ i, J i a • ∑ m, J m c • dA m i) +
      (∑ i, J i a • A i) * (∑ i, J i c • A i) - (∑ i, J i c • A i) * (∑ i, J i a • A i) =
    ∑ m, ∑ i, (J m a * J i c) • (dA m i - dA i m + A m * A i - A i * A m) := by
  have h1 : ∑ i, hJ a i c • A i = ∑ i, hJ c i a • A i :=
    Finset.sum_congr rfl fun i _ => by rw [hsym a i c]
  have h2 : ∑ i, J i c • ∑ m, J m a • dA m i = ∑ m, ∑ i, (J m a * J i c) • dA m i := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have h3 : ∑ i, J i a • ∑ m, J m c • dA m i = ∑ m, ∑ i, (J m a * J i c) • dA i m := by
    simp only [Finset.smul_sum, smul_smul]
  have h4 : (∑ i, J i a • A i) * (∑ i, J i c • A i) =
      ∑ m, ∑ i, (J m a * J i c) • (A m * A i) := by
    rw [Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have h5 : (∑ i, J i c • A i) * (∑ i, J i a • A i) =
      ∑ m, ∑ i, (J m a * J i c) • (A i * A m) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm (J i c)]
  rw [h1, h2, h3, h4, h5]
  simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

variable {g gi gi' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Φ : (Fin n → ℝ) → Fin n → ℝ}
  {y : Fin n → ℝ}

theorem differentiableAt_pullK (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y))
    (hΦ : ContDiffAt ℝ 2 Φ y) (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (p q : Fin n) : DifferentiableAt ℝ (fun z => pullK Φ g gi' z p q) y := by
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  exact differentiableAt_mul_entry (differentiableAt_mul_entry hgi' fun p q => hJ q p)
    (differentiableAt_comp_entry hg (hΦ.differentiableAt (by norm_num))) p q

/-- `K J = 1` near `y` when `g'⁻¹` inverts the pullback near `y`. -/
theorem pullK_mul_jacMat_eventually (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) :
    ∀ᶠ z in 𝓝 y, pullK Φ g gi' z * jacMat Φ z = 1 :=
  hinv.mono fun z hz => by
    have e : pullK Φ g gi' z * jacMat Φ z = gi' z * pullMetric Φ g z := by
      simp only [pullK, pullMetric, Matrix.mul_assoc]
    rw [e, hz]

/-- **The derivative of the inverse Jacobian** `∂ₐ K = -K (∂ₐ J) K`. -/
theorem dMat_pullK (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Φ y))
    (hΦ : ContDiffAt ℝ 2 Φ y) (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) (a : Fin n) :
    dMat (pullK Φ g gi') a y = -(pullK Φ g gi' y * hessMat Φ a y * pullK Φ g gi' y) := by
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hKJ := pullK_mul_jacMat_eventually hinv
  have h0 := dMat_eventually_const hKJ a
  rw [dMat_mul (differentiableAt_pullK hg hΦ hgi') hJ] at h0
  have hJK : jacMat Φ y * pullK Φ g gi' y = 1 := mul_eq_one_comm.mp hKJ.self_of_nhds
  have hd : dMat (pullK Φ g gi') a y * jacMat Φ y = -(pullK Φ g gi' y * hessMat Φ a y) :=
    eq_neg_of_add_eq_zero_left h0
  calc dMat (pullK Φ g gi') a y = dMat (pullK Φ g gi') a y * (jacMat Φ y * pullK Φ g gi' y) := by
        rw [hJK, Matrix.mul_one]
    _ = -(pullK Φ g gi' y * hessMat Φ a y * pullK Φ g gi' y) := by
        rw [← Matrix.mul_assoc, hd, Matrix.neg_mul]

theorem dconnMat_eq_dMat (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (a c : Fin n) :
    dconnMat (dchrArr g gi x) a c = dMat (fun z => connMat (chrArr g gi z) c) a x := by
  ext k l; rfl

/-- **The chain rule for the pulled-back connection**:
`∂ₐ Âc = Σᵢ (∂ₐ∂cΦⁱ) Aᵢ(Φ) + Σᵢ Jⁱ_c Σₘ Jᵐₐ (∂ₘAᵢ)(Φ)`. -/
theorem dMat_pullConnHat (h : MetricC3 g gi (Φ y)) (hΦ : ContDiffAt ℝ 2 Φ y) (a c : Fin n) :
    dMat (pullConnHat Φ g gi c) a y =
      ∑ i, hessMat Φ a y i c • connMat (chrArr g gi (Φ y)) i +
        ∑ i, jacMat Φ y i c • ∑ m, jacMat Φ y m a • dconnMat (dchrArr g gi (Φ y)) m i := by
  have hΦd : DifferentiableAt ℝ Φ y := hΦ.differentiableAt (by norm_num)
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hA : ∀ i, ∀ k l, DifferentiableAt ℝ (fun z => connMat (chrArr g gi z) i k l) (Φ y) :=
    fun i k l => h.diff_christoffel k i l
  have hAΦ : ∀ i, ∀ k l, DifferentiableAt ℝ (fun z => connMat (chrArr g gi (Φ z)) i k l) y :=
    fun i => differentiableAt_comp_entry (hA i) hΦd
  rw [show pullConnHat Φ g gi c = fun z => ∑ i, jacMat Φ z i c • connMat (chrArr g gi (Φ z)) i
    from rfl, dMat_sum _ (fun i _ p q => by
      simp only [Matrix.smul_apply, smul_eq_mul]; exact (hJ i c).fun_mul (hAΦ i p q))]
  simp only [dMat_smul (hJ _ c) (hAΦ _), Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dMat_comp (hA i) hΦd]
  rfl

theorem MetricC3.eventually_comp (h : MetricC3 g gi (Φ y)) (hΦ : ContinuousAt Φ y) :
    ∀ᶠ z in 𝓝 y, MetricC3 g gi (Φ z) :=
  hΦ.eventually h.eventually

/-- **The derivative of the pulled-back connection** at `y`, from the gauge form near `y`. -/
theorem dconnMat_pull (h : MetricC3 g gi (Φ y)) (hΦ : ContDiffAt ℝ 3 Φ y)
    (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) (a c : Fin n) :
    dconnMat (dchrArr (pullMetric Φ g) gi' y) a c =
      (-(pullK Φ g gi' y * hessMat Φ a y * pullK Φ g gi' y)) * pullConnHat Φ g gi c y *
          jacMat Φ y +
        pullK Φ g gi' y * dMat (pullConnHat Φ g gi c) a y * jacMat Φ y +
        pullK Φ g gi' y * pullConnHat Φ g gi c y * hessMat Φ a y +
        (-(pullK Φ g gi' y * hessMat Φ a y * pullK Φ g gi' y)) * hessMat Φ c y +
        pullK Φ g gi' y * dMat (hessMat Φ c) a y := by
  have hΦ2 : ContDiffAt ℝ 2 Φ y := hΦ.of_le (by norm_num)
  have hΦd : DifferentiableAt ℝ Φ y := hΦ.differentiableAt (by norm_num)
  have hN := h.metricNear
  have hJ : ∀ p q, DifferentiableAt ℝ (fun z => jacMat Φ z p q) y := fun p q =>
    (contDiffAt_jacMat (m := 1) hΦ (by norm_num) p q).differentiableAt (by norm_num)
  have hH : ∀ p q, DifferentiableAt ℝ (fun z => hessMat Φ c z p q) y := fun p q =>
    (contDiffAt_pd (contDiffAt_jacMat (m := 2) hΦ (by norm_num) p q) (m := 1) (by norm_num)
      c).differentiableAt (by norm_num)
  have hK := differentiableAt_pullK hN.diff hΦ2 hgi'
  have hA : ∀ i, ∀ k l, DifferentiableAt ℝ (fun z => connMat (chrArr g gi z) i k l) (Φ y) :=
    fun i k l => h.diff_christoffel k i l
  have hAh : ∀ p q, DifferentiableAt ℝ (fun z => pullConnHat Φ g gi c z p q) y := fun p q => by
    simp only [pullConnHat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact DifferentiableAt.fun_sum fun i _ =>
      (hJ i c).fun_mul (differentiableAt_comp_entry (hA i) hΦd p q)
  have hev : (fun z => connMat (chrArr (pullMetric Φ g) gi' z) c) =ᶠ[𝓝 y]
      fun z => pullK Φ g gi' z * pullConnHat Φ g gi c z * jacMat Φ z +
        pullK Φ g gi' z * hessMat Φ c z := by
    filter_upwards [h.eventually_comp hΦd.continuousAt, hΦ.eventually (by simp)] with z hz hz'
    exact connMat_pull hz.metricNear (hz'.of_le (by norm_num)) c
  rw [dconnMat_eq_dMat, dMat_congr hev a,
    dMat_add (differentiableAt_mul_entry (differentiableAt_mul_entry hK hAh) hJ)
      (differentiableAt_mul_entry hK hH),
    dMat_mul (differentiableAt_mul_entry hK hAh) hJ, dMat_mul hK hAh, dMat_mul hK hH,
    dMat_pullK hN.diff hΦ2 hgi' hinv a]
  simp only [Matrix.add_mul, hessMat]
  abel

/-- `∂ₐ ∂c J` is symmetric in `a, c` for a `C³` map. -/
theorem dMat_hessMat_symm (hΦ : ContDiffAt ℝ 3 Φ y) (a c : Fin n) :
    dMat (hessMat Φ c) a y = dMat (hessMat Φ a) c y := by
  ext p q
  simp only [dMat, hessMat, Matrix.of_apply]
  exact pd_comm (contDiffAt_jacMat (m := 2) hΦ (by norm_num) p q) a c

/-- **The curvature transformation law**: `F(Φ^* g)ₐc = K (Σₘ Σᵢ Jᵐₐ Jⁱ_c Fₘᵢ(Φ)) J`. -/
theorem curvMat_pull (h : MetricC3 g gi (Φ y)) (hΦ : ContDiffAt ℝ 3 Φ y)
    (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) (a c : Fin n) :
    curvMat (chrArr (pullMetric Φ g) gi' y) (dchrArr (pullMetric Φ g) gi' y) a c =
      pullK Φ g gi' y * (∑ m, ∑ i, (jacMat Φ y m a * jacMat Φ y i c) •
        curvMat (chrArr g gi (Φ y)) (dchrArr g gi (Φ y)) m i) * jacMat Φ y := by
  have hΦ2 : ContDiffAt ℝ 2 Φ y := hΦ.of_le (by norm_num)
  have hN := h.metricNear
  have hJK : jacMat Φ y * pullK Φ g gi' y = 1 :=
    mul_eq_one_comm.mp (pullK_mul_jacMat_eventually hinv).self_of_nhds
  have hcurv := gauge_curv_point hJK (fun c => pullConnHat Φ g gi c y) (fun c => hessMat Φ c y)
    (fun a c => dMat (pullConnHat Φ g gi c) a y) (fun a c => dMat (hessMat Φ c) a y)
    (fun a c => dMat_hessMat_symm hΦ a c) a c
  rw [curvMat, dconnMat_pull h hΦ hgi' hinv a c, dconnMat_pull h hΦ hgi' hinv c a,
    connMat_pull hN hΦ2 a, connMat_pull hN hΦ2 c, hcurv, dMat_pullConnHat h hΦ2 a c,
    dMat_pullConnHat h hΦ2 c a]
  congr 2
  simp only [pullConnHat]
  rw [pullHat_curv (J := jacMat Φ y) (fun i => connMat (chrArr g gi (Φ y)) i)
    (fun b => hessMat Φ b y) (fun m i => dconnMat (dchrArr g gi (Φ y)) m i)
    (fun a i c => hessMat_symm hΦ2 a i c) a c]
  rfl

/-- **Diffeomorphism covariance of the Ricci tensor**: for a `C³` metric `g` with `C³` inverse near
`Φ(y)`, a `C³` map `Φ` and any differentiable field `g'⁻¹` inverting `Φ^* g = Jᵀ g(Φ) J` near `y`,
`Ric(Φ^* g)_{bd}(y) = Σₗ Σⱼ Jˡ_b Jʲ_d Ric(g)_{lj}(Φ(y))`. -/
theorem ricci_pull (h : MetricC3 g gi (Φ y)) (hΦ : ContDiffAt ℝ 3 Φ y)
    (hgi' : ∀ p q, DifferentiableAt ℝ (fun z => gi' z p q) y)
    (hinv : ∀ᶠ z in 𝓝 y, gi' z * pullMetric Φ g z = 1) (b d : Fin n) :
    ricci (pullMetric Φ g) gi' b d y =
      ∑ l, ∑ j, jacMat Φ y l b * jacMat Φ y j d * ricci g gi l j (Φ y) := by
  have hJK : jacMat Φ y * pullK Φ g gi' y = 1 :=
    mul_eq_one_comm.mp (pullK_mul_jacMat_eventually hinv).self_of_nhds
  have hδ : ∀ m p, ∑ k, jacMat Φ y m k * pullK Φ g gi' y k p = if m = p then 1 else 0 :=
    fun m p => by rw [← Matrix.mul_apply, hJK, Matrix.one_apply]
  have hcol : ∀ (Y : Fin n → Matrix (Fin n) (Fin n) ℝ) (q : Fin n),
      ∑ k, (pullK Φ g gi' y * ∑ m, jacMat Φ y m k • Y m) k q = ∑ m, Y m m q := fun Y q => by
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ k, ∑ p, pullK Φ g gi' y k p * ∑ m, jacMat Φ y m k * Y m p q =
        ∑ k, ∑ p, ∑ m, pullK Φ g gi' y k p * (jacMat Φ y m k * Y m p q) := by
          simp only [Finset.mul_sum]
      _ = ∑ m, ∑ k, ∑ p, pullK Φ g gi' y k p * (jacMat Φ y m k * Y m p q) := sum3_rotate _
      _ = ∑ m, ∑ p, (∑ k, jacMat Φ y m k * pullK Φ g gi' y k p) * Y m p q := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ m, Y m m q := by
          simp only [hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true]
  have hX : ∀ k, ∑ m, ∑ i, (jacMat Φ y m k * jacMat Φ y i d) •
      curvMat (chrArr g gi (Φ y)) (dchrArr g gi (Φ y)) m i =
      ∑ m, jacMat Φ y m k • ∑ i, jacMat Φ y i d •
        curvMat (chrArr g gi (Φ y)) (dchrArr g gi (Φ y)) m i := fun k => by
    simp only [Finset.smul_sum, smul_smul]
  rw [ricci_eq_ricAt, ricAt]
  simp only [riemAt_eq_curvMat]
  rw [Finset.sum_congr rfl fun k _ => by rw [curvMat_pull h hΦ hgi' hinv k d, hX k,
    Matrix.mul_apply], Finset.sum_comm]
  simp only [← Finset.sum_mul, hcol]
  simp only [ricci_eq_ricAt, ricAt, riemAt_eq_curvMat, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

end CurvatureCovariance

end NullPenrose.Curvature
