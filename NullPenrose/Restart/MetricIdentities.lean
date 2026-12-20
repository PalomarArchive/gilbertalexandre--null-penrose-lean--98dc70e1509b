module

public import Mathlib

/-!
# Differential identities for a nondegenerate coordinate metric

The point algebra and partial derivative lemmas are shared with the coordinate
proof of the Bianchi identities in the companion Stationary Ends library.
Only the metric part is used here. No sign condition enters these identities.
-/

@[expose] public section
set_option autoImplicit false
namespace NullPenrose.Curvature

open Finset Filter Topology Matrix

section Derivatives

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The coordinate derivative `∂ᵢ f (x) = Df(x) eᵢ` on `ℝⁿ`. -/
noncomputable def pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin n)
    (f : (Fin n → ℝ) → V) (x : Fin n → ℝ) : V :=
  fderiv ℝ f x (Pi.single i 1)

theorem hasFDerivAt_pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i : Fin n) :
    HasFDerivAt (pd i f) ((fderiv ℝ (fderiv ℝ f) x).flip (Pi.single i 1)) x := by
  have h := hf.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i (1 : ℝ)) x)
  refine h.congr_fderiv ?_
  ext v
  simp

theorem pd_pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (Fin n → ℝ) → V}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (k i : Fin n) :
    pd k (pd i f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single i 1) := by
  rw [pd, (hasFDerivAt_pd hf i).fderiv]
  rfl

theorem differentiableAt_fderiv_of_contDiffAt {Y : (Fin n → ℝ) → W} {x : Fin n → ℝ}
    (hY : ContDiffAt ℝ 2 Y x) : DifferentiableAt ℝ (fderiv ℝ Y) x :=
  (hY.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

end Derivatives

/-! ### Point algebra of the Levi-Civita connection -/

section PointAlgebra

variable {n : ℕ}

/-- Christoffel symbols `Γᵏᵢⱼ = ½ Σₗ hᵏˡ (∂ᵢ g_{lj} + ∂ⱼ g_{li} - ∂ₗ g_{ij})` of the point data
`h = g⁻¹`, `dg i = ∂ᵢ g`. -/
noncomputable def chrAt (h : Matrix (Fin n) (Fin n) ℝ) (dg : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, h k l * (dg i l j + dg j l i - dg l i j)

theorem symm_apply_of_transpose {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (a b : Fin n) :
    M a b = M b a := by
  have := congrFun (congrFun hM b) a
  simpa using this

theorem chrAt_symm {h : Matrix (Fin n) (Fin n) ℝ} {dg : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hdg : ∀ i, (dg i)ᵀ = dg i) (k i j : Fin n) : chrAt h dg k i j = chrAt h dg k j i := by
  unfold chrAt
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [symm_apply_of_transpose (hdg l) i j]
  ring

/-- Contraction with the inverse: `Σₖ (Σₗ hₖₗ cₗ) gₖⱼ = cⱼ` for symmetric `h` with `h g = 1`. -/
theorem sum_inv_contract {g h : Matrix (Fin n) (Fin n) ℝ} (hh : hᵀ = h) (hhg : h * g = 1)
    (c : Fin n → ℝ) (j : Fin n) : ∑ k, (∑ l, h k l * c l) * g k j = c j := by
  calc ∑ k, (∑ l, h k l * c l) * g k j = ∑ l, c l * ∑ k, h l k * g k j := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [symm_apply_of_transpose hh k l]
        ring
    _ = c j := by
        simp only [← Matrix.mul_apply, hhg, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Lowering the upper index: `Σₖ Γᵏᵢⱼ gₖₘ = ½ (∂ᵢ g_{mj} + ∂ⱼ g_{mi} - ∂ₘ g_{ij})`. -/
theorem chrAt_lower {g h : Matrix (Fin n) (Fin n) ℝ} {dg : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hh : hᵀ = h) (hhg : h * g = 1) (i j m : Fin n) :
    ∑ k, chrAt h dg k i j * g k m = (1 / 2) * (dg i m j + dg j m i - dg m i j) := by
  simp only [chrAt, mul_assoc, ← Finset.mul_sum]
  rw [sum_inv_contract hh hhg (fun l => dg i l j + dg j l i - dg l i j) m]

/-- **Metric compatibility** `Dᵢ g = 0`:
`Σₖ Γᵏᵢₘ g_{kj} + Σₖ Γᵏᵢⱼ g_{mk} = ∂ᵢ g_{mj}`. -/
theorem chrAt_metric_compat {g h : Matrix (Fin n) (Fin n) ℝ}
    {dg : Fin n → Matrix (Fin n) (Fin n) ℝ} (hg : gᵀ = g) (hh : hᵀ = h) (hhg : h * g = 1)
    (hdg : ∀ i, (dg i)ᵀ = dg i) (i m j : Fin n) :
    ∑ k, chrAt h dg k i m * g k j + ∑ k, chrAt h dg k i j * g m k = dg i m j := by
  have e : ∑ k, chrAt h dg k i j * g m k = ∑ k, chrAt h dg k i j * g k m :=
    Finset.sum_congr rfl fun k _ => by rw [symm_apply_of_transpose hg m k]
  rw [e, chrAt_lower hh hhg, chrAt_lower hh hhg, symm_apply_of_transpose (hdg i) j m,
    symm_apply_of_transpose (hdg m) j i, symm_apply_of_transpose (hdg j) i m]
  ring

/-- `Σₐ Σ_b A_{ab} T_{ab} = tr (A Tᵀ)`. -/
theorem sum_sum_mul_eq_trace (A T : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, A a b * T a b = (A * Tᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- **Compatibility of the inverse metric** `Dⱼ g⁻¹ = 0`, contracted with a symmetric tensor:
`Σ (h ∂ⱼg h)_{ab} T_{ab} = 2 Σ h_{ab} Γᵏ_{bj} T_{ak}`. Since `∂ⱼ h = -h ∂ⱼg h`, this is
`∂ⱼ(h^{ab}) T_{ab} = -h^{ab} (Γᵏⱼₐ T_{kb} + Γᵏⱼ_b T_{ak})`. -/
theorem chrAt_inv_compat {h : Matrix (Fin n) (Fin n) ℝ} {dg : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hh : hᵀ = h) {T : Matrix (Fin n) (Fin n) ℝ} (hT : Tᵀ = T) (j : Fin n) :
    ∑ a, ∑ b, (h * dg j * h) a b * T a b =
      2 * ∑ a, ∑ b, h a b * ∑ k, chrAt h dg k b j * T a k := by
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun l b => dg b l j with hP
  set C : Matrix (Fin n) (Fin n) ℝ := P + dg j - Pᵀ with hC
  set M : Matrix (Fin n) (Fin n) ℝ := h * T * h with hM
  have hMt : Mᵀ = M := by
    rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, hh, hT, Matrix.mul_assoc]
  have hG : ∀ k b, chrAt h dg k b j = (1 / 2) * (h * C) k b := fun k b => by
    simp only [chrAt, Matrix.mul_apply, hC, hP, Matrix.add_apply, Matrix.sub_apply,
      Matrix.transpose_apply, Matrix.of_apply]
  have hR : ∑ a, ∑ b, h a b * ∑ k, chrAt h dg k b j * T a k =
      (1 / 2) * (T * (h * C * h)).trace := by
    generalize hHC : h * C = HC at hG ⊢
    have e1 : ∀ a b, h a b * ∑ k, chrAt h dg k b j * T a k =
        (1 / 2) * ∑ k, h a b * HC k b * T a k := fun a b => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hG]
      ring
    simp only [e1, ← Finset.mul_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
    rw [symm_apply_of_transpose hh a b]
    ring
  have hL : ∑ a, ∑ b, (h * dg j * h) a b * T a b = (dg j * M).trace := by
    rw [sum_sum_mul_eq_trace, hT, hM, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact Matrix.trace_mul_comm _ _
  have hcyc : (T * (h * C * h)).trace = (M * C).trace := by
    rw [hM, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have hPt : (M * Pᵀ).trace = (M * P).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hMt,
      Matrix.trace_mul_comm]
  rw [hL, hR, hcyc, hC, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, hPt,
    Matrix.trace_mul_comm M (dg j)]
  ring

end PointAlgebra

section PdCalculus

variable {n : ℕ}

theorem pd_of_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {f' : (Fin n → ℝ) →L[ℝ] V} {x : Fin n → ℝ} (hf : HasFDerivAt f f' x)
    (i : Fin n) : pd i f x = f' (Pi.single i 1) := by
  rw [pd, hf.fderiv]

theorem pd_mul {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  rw [pd_of_hasFDerivAt (hf.hasFDerivAt.fun_mul hg.hasFDerivAt), pd, pd]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin n) :
    pd i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd i (f k) x := by
  rw [pd_of_hasFDerivAt (HasFDerivAt.fun_sum fun k hk => (hf k hk).hasFDerivAt)]
  simp only [FunLike.coe_sum, Finset.sum_apply, pd]

theorem pd_sub {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  rw [pd_of_hasFDerivAt (hf.hasFDerivAt.fun_sub hg.hasFDerivAt), pd, pd]
  rfl

theorem pd_eventually_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : (Fin n → ℝ) → V} {x : Fin n → ℝ} {c : V} (hf : f =ᶠ[𝓝 x] fun _ => c) (i : Fin n) :
    pd i f x = 0 := by
  rw [pd, hf.fderiv_eq, fderiv_const_apply, _root_.zero_apply]

theorem pd_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : (Fin n → ℝ) → V} {x : Fin n → ℝ} (hfg : f =ᶠ[𝓝 x] g) (i : Fin n) :
    pd i f x = pd i g x := by
  rw [pd, pd, hfg.fderiv_eq]

/-- The coordinate derivative `∂ᵢ γ(x)` of a matrix field, entrywise. -/
noncomputable def dMat (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => pd i (fun y => γ y a b) x

/-- The coordinate Christoffel symbols `Γᵏᵢⱼ(x)` of a metric field `γ` with inverse field `γi`. -/
noncomputable def christoffel (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k i j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  chrAt (γi x) (fun l => dMat γ l x) k i j

/-- The covariant divergence `(div_γ S)ⱼ = γ^{im} (∂ᵢ S_{mj} - Γᵏᵢₘ S_{kj} - Γᵏᵢⱼ S_{mk})`. -/
noncomputable def covDiv (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (S : Fin n → Fin n → (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ m, γi x i m * (pd i (S m j) x - ∑ k, christoffel γ γi k i m x * S k j x -
    ∑ k, christoffel γ γi k i j x * S m k x)

/-- A `C¹` Riemannian metric field near `x` with a differentiable inverse field. -/
structure MetricNear (γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop where
  diff : ∀ a b, DifferentiableAt ℝ (fun y => γ y a b) x
  diffInv : ∀ a b, DifferentiableAt ℝ (fun y => γi y a b) x
  inv : ∀ᶠ y in 𝓝 x, γ y * γi y = 1
  symm : ∀ᶠ y in 𝓝 x, (γ y)ᵀ = γ y

namespace MetricNear

variable {γ γi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

theorem symm_at (hγ : MetricNear γ γi x) : (γ x)ᵀ = γ x := hγ.symm.self_of_nhds

theorem inv_mul (hγ : MetricNear γ γi x) : γi x * γ x = 1 :=
  mul_eq_one_comm.mp hγ.inv.self_of_nhds

theorem inv_symm (hγ : MetricNear γ γi x) : (γi x)ᵀ = γi x := by
  have h1 : (γi x)ᵀ * γ x = 1 := by
    have := congrArg Matrix.transpose hγ.inv.self_of_nhds
    rwa [Matrix.transpose_mul, hγ.symm_at, Matrix.transpose_one] at this
  calc (γi x)ᵀ = (γi x)ᵀ * (γ x * γi x) := by rw [hγ.inv.self_of_nhds, Matrix.mul_one]
    _ = γi x := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem dMat_symm (hγ : MetricNear γ γi x) (i : Fin n) : (dMat γ i x)ᵀ = dMat γ i x := by
  ext a b
  simp only [Matrix.transpose_apply, dMat, Matrix.of_apply]
  exact pd_congr (hγ.symm.mono fun y hy => (symm_apply_of_transpose hy a b).symm) i

/-- **The derivative of the inverse metric** `∂ᵢ γ⁻¹ = -γ⁻¹ ∂ᵢγ γ⁻¹`. -/
theorem dMat_inv (hγ : MetricNear γ γi x) (i : Fin n) :
    dMat γi i x = -(γi x * dMat γ i x * γi x) := by
  have hprod : dMat γ i x * γi x + γ x * dMat γi i x = 0 := by
    ext a b
    have hev : (fun y => ∑ k, γ y a k * γi y k b) =ᶠ[𝓝 x] fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) a b :=
      hγ.inv.mono fun y hy => by
        have := congrFun (congrFun hy a) b
        simpa [Matrix.mul_apply] using this
    have h0 := pd_eventually_const hev i
    rw [pd_sum (f := fun k y => γ y a k * γi y k b) _
      (fun k _ => (hγ.diff a k).fun_mul (hγ.diffInv k b))] at h0
    simp only [pd_mul (hγ.diff _ _) (hγ.diffInv _ _)] at h0
    simp only [Matrix.add_apply, Matrix.mul_apply, dMat, Matrix.of_apply, Matrix.zero_apply,
      ← Finset.sum_add_distrib]
    exact h0
  have h := congrArg (γi x * ·) hprod
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, hγ.inv_mul, Matrix.one_mul] at h
  exact eq_neg_of_add_eq_zero_right h

end MetricNear

/-- The coordinate Riemann tensor `Rᵏₗᵢⱼ = ∂ᵢ Γᵏⱼₗ - ∂ⱼ Γᵏᵢₗ + Γᵏᵢₘ Γᵐⱼₗ - Γᵏⱼₘ Γᵐᵢₗ`, so that
`R(∂ᵢ, ∂ⱼ) ∂ₗ = Rᵏₗᵢⱼ ∂ₖ` for `R(X, Y) = [D_X, D_Y] - D_{[X,Y]}`. -/
noncomputable def riemann (g gi : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (k l i j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  pd i (christoffel g gi k j l) x - pd j (christoffel g gi k i l) x +
    ∑ m, christoffel g gi k i m x * christoffel g gi m j l x -
    ∑ m, christoffel g gi k j m x * christoffel g gi m i l x

theorem pd_const_mul {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (c : ℝ)
    (i : Fin n) : pd i (fun y => c * f y) x = c * pd i f x := by
  rw [pd_mul (differentiableAt_const c) hf,
    pd_eventually_const (Filter.Eventually.of_forall fun _ => rfl)]
  ring

end PdCalculus

end NullPenrose.Curvature
