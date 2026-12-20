module

public import NullPenrose.Uniformization.GeometricPullback

/-!
# An inverse kernel for the conformal Killing operator on the round sphere

For a symmetric trace-free tangent tensor `T(y)`, viewed as an ambient
endomorphism, put `a = 1 / (1 - x·y)`. The vector kernel at `x` is
`a ((1+x·y) T(y)x - (x·T(y)x)(x+y))`. This is a conformal Killing field
on the punctured sphere. Its pole contributes the full trace-free tensor
after integration with normalized area.

The subtraction in `regular` is the one in the absolutely convergent
derivative formula for the scalar Green operator. On orthogonal tangent
arguments it contributes exactly twice the original tensor, pointwise
in the integration variable. No principal values occur.
-/

@[expose] public section

namespace NullPenrose.Uniformization.CK

noncomputable section

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator

abbrev End3 := V3 →L[ℝ] V3

/-- A trace-free symmetric endomorphism of the tangent plane, extended
by zero on the normal. -/
structure TF (x : V3) (T : End3) : Prop where
  normal : T x = 0
  symm : ∀ p q, T p ⬝ᵥ q = T q ⬝ᵥ p
  trace : ∀ p q, Frame p q x → T p ⬝ᵥ p + T q ⬝ᵥ q = 0

variable {x y u v : V3} {T S : End3}

lemma frame_at (hx : x ⬝ᵥ x = 1) : ∃ e f, Frame e f x := by
  obtain ⟨θ, φ, rfl⟩ := exists_nVec_eq hx
  exact ⟨_, _, frameS θ φ⟩

lemma TF.tangent (h : TF x T) (p : V3) : T p ⬝ᵥ x = 0 := by
  rw [h.symm, h.normal, zero_dotProduct]

lemma TF.components (h : TF x T) {e f : V3} (F : Frame e f x) (p q : V3) :
    T p ⬝ᵥ q =
      (T e ⬝ᵥ e) * ((p ⬝ᵥ e) * (q ⬝ᵥ e) - (p ⬝ᵥ f) * (q ⬝ᵥ f)) +
      (T e ⬝ᵥ f) * ((p ⬝ᵥ e) * (q ⬝ᵥ f) + (p ⬝ᵥ f) * (q ⬝ᵥ e)) := by
  have ht : T f ⬝ᵥ f = -(T e ⬝ᵥ e) := by linarith [h.trace e f F]
  conv_lhs => rw [F.decomp p, F.decomp q]
  simp only [map_add, map_smul, h.normal, add_dotProduct, dotProduct_add, zero_dotProduct,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, h.tangent, ht, h.symm f e]
  ring

/-- The two-dimensional trace-free identity in a moving tangent plane. -/
theorem TF.polarize (hx : x ⬝ᵥ x = 1) (h : TF x T) (z u v : V3) :
    (z ⬝ᵥ z - (z ⬝ᵥ x) ^ 2) * (T u ⬝ᵥ v) =
      (z ⬝ᵥ u - (z ⬝ᵥ x) * (u ⬝ᵥ x)) * (T z ⬝ᵥ v) +
      (z ⬝ᵥ v - (z ⬝ᵥ x) * (v ⬝ᵥ x)) * (T z ⬝ᵥ u) -
      (T z ⬝ᵥ z) * (u ⬝ᵥ v - (u ⬝ᵥ x) * (v ⬝ᵥ x)) := by
  obtain ⟨e, f, F⟩ := frame_at hx
  rw [F.dot_eq z z, F.dot_eq z u, F.dot_eq z v, F.dot_eq u v, h.components F u v,
    h.components F z v, h.components F z u, h.components F z z]
  ring

/-- The numerator of the parallel-transport factor. -/
def transport (x y w : V3) := (1 + x ⬝ᵥ y) • w - (x ⬝ᵥ w) • (x + y)

/-- Variation of the first argument, holding the vector fixed. -/
def dTransport (x y w u : V3) :=
  (u ⬝ᵥ y) • w - (u ⬝ᵥ w) • (x + y) - (x ⬝ᵥ w) • u

lemma transport_tangent (hx : x ⬝ᵥ x = 1) (y w : V3) : transport x y w ⬝ᵥ x = 0 := by
  simp only [transport, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, hx,
    dotProduct_comm w x, dotProduct_comm y x]
  ring

lemma transport_self (hx : x ⬝ᵥ x = 1) (h : TF x T) (w : V3) :
    transport x x (T w) = (2:ℝ) • T w := by
  rw [transport, hx, dotProduct_comm x, h.tangent, zero_smul, sub_zero, one_add_one_eq_two]

/-- Classical derivative off the diagonal, applied to a tangent vector.
The scalar Green kernel enters as `k`, its derivative as `dk`. -/
def classical (x y : V3) (S : End3) (u k dk : V3) :=
  dTransport x y (S (x + k)) u + transport x y (S (u + dk))

/-- Integrable derivative after subtraction at the pole. -/
def regular (x y : V3) (T S : End3) (u k dk : V3) :=
  classical x y S u k dk - transport x x (T dk)

lemma classical_dot (h : TF y S) (hv : x ⬝ᵥ v = 0) (huv : u ⬝ᵥ v = 0)
    {a : ℝ} {k dk : V3} (hk : x + k = a • (x - y))
    (hd : u + dk = a • u + (a ^ 2 * (u ⬝ᵥ y)) • (x - y)) :
    classical x y S u k dk ⬝ᵥ v =
      a * ((u ⬝ᵥ y) * (S x ⬝ᵥ v) - 2 * (S x ⬝ᵥ u) * (v ⬝ᵥ y) +
        (1 + x ⬝ᵥ y) * (S u ⬝ᵥ v)) +
      a ^ 2 * (u ⬝ᵥ y) * ((1 + x ⬝ᵥ y) * (S x ⬝ᵥ v) - (S x ⬝ᵥ x) * (v ⬝ᵥ y)) := by
  rw [classical, hk, hd]
  simp only [transport, dTransport, map_add, map_sub, map_smul, h.normal, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, zero_dotProduct, dotProduct_zero, hv, huv, dotProduct_comm y v,
    dotProduct_comm u (S x), dotProduct_comm x (S x), dotProduct_comm x (S u), h.symm u x]
  ring

/-- Away from the pole the kernel is conformal Killing. -/
theorem classical_cross (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (h : TF y S)
    (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0) (huv : u ⬝ᵥ v = 0)
    {a : ℝ} (ha : a * (1 - x ⬝ᵥ y) = 1)
    {k du dv : V3} (hk : x + k = a • (x - y))
    (hdu : u + du = a • u + (a ^ 2 * (u ⬝ᵥ y)) • (x - y))
    (hdv : v + dv = a • v + (a ^ 2 * (v ⬝ᵥ y)) • (x - y)) :
    classical x y S u k du ⬝ᵥ v + classical x y S v k dv ⬝ᵥ u = 0 := by
  have hp := h.polarize hy x u v
  rw [hx, hu, hv, huv] at hp
  rw [classical_dot h hv huv hk hdu,
    classical_dot h hu (by rw [dotProduct_comm, huv]) hk hdv, h.symm v u]
  linear_combination 2 * a ^ 2 * hp +
    (a * ((u ⬝ᵥ y) * (S x ⬝ᵥ v) + (v ⬝ᵥ y) * (S x ⬝ᵥ u) -
      2 * (1 + x ⬝ᵥ y) * (S u ⬝ᵥ v))) * ha

lemma residual_dot (h : TF x T) {a : ℝ} {du : V3} (v : V3)
    (hd : u + du = a • u + (a ^ 2 * (u ⬝ᵥ y)) • (x - y)) :
    T du ⬝ᵥ v = (a - 1) * (T u ⬝ᵥ v) - a ^ 2 * (u ⬝ᵥ y) * (T y ⬝ᵥ v) := by
  have he := congrArg (fun w => T w ⬝ᵥ v) hd
  simp only [map_add, map_sub, map_smul, h.normal, add_dotProduct, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, zero_dotProduct] at he
  linarith

theorem residual_cross (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (h : TF x T)
    (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0) (huv : u ⬝ᵥ v = 0)
    {a : ℝ} (ha : a * (1 - x ⬝ᵥ y) = 1) {du dv : V3}
    (hdu : u + du = a • u + (a ^ 2 * (u ⬝ᵥ y)) • (x - y))
    (hdv : v + dv = a • v + (a ^ 2 * (v ⬝ᵥ y)) • (x - y)) :
    T du ⬝ᵥ v + T dv ⬝ᵥ u = -(T u ⬝ᵥ v) := by
  have hp := h.polarize hx y u v
  rw [hy, dotProduct_comm y x, dotProduct_comm u x, dotProduct_comm v x,
    dotProduct_comm y u, dotProduct_comm y v, hu, hv, huv] at hp
  rw [residual_dot h v hdu, residual_dot h u hdv, h.symm v u]
  linear_combination a ^ 2 * hp + (1 - a * (1 + x ⬝ᵥ y)) * (T u ⬝ᵥ v) * ha

/-- The cancellation leaves exactly twice the datum in every off-diagonal
component, including for non-unit orthogonal tangent vectors. -/
theorem regular_cross (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (ht : TF x T) (hs : TF y S)
    (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0) (huv : u ⬝ᵥ v = 0)
    {a : ℝ} (ha : a * (1 - x ⬝ᵥ y) = 1)
    {k du dv : V3} (hk : x + k = a • (x - y))
    (hdu : u + du = a • u + (a ^ 2 * (u ⬝ᵥ y)) • (x - y))
    (hdv : v + dv = a • v + (a ^ 2 * (v ⬝ᵥ y)) • (x - y)) :
    regular x y T S u k du ⬝ᵥ v + regular x y T S v k dv ⬝ᵥ u = 2 * (T u ⬝ᵥ v) := by
  simp only [regular, transport_self hx ht, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  linear_combination classical_cross hx hy hs hu hv huv ha hk hdu hdv -
    2 * residual_cross hx hy ht hu hv huv ha hdu hdv

/-- In two dimensions the off-diagonal test in all frames determines the
entire trace-free part. -/
theorem offdiag_to_conformal {D : End3} {e f : V3} (F : Frame e f x)
    (ho : ∀ p q, x ⬝ᵥ p = 0 → x ⬝ᵥ q = 0 → p ⬝ᵥ q = 0 → D p ⬝ᵥ q + D q ⬝ᵥ p = 0)
    (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0) :
    D u ⬝ᵥ v + D v ⬝ᵥ u = (D e ⬝ᵥ e + D f ⬝ᵥ f) * (u ⬝ᵥ v) := by
  have he : x ⬝ᵥ e = 0 := by rw [dotProduct_comm, F.hux]
  have hf : x ⬝ᵥ f = 0 := by rw [dotProduct_comm, F.hvx]
  have heq : D e ⬝ᵥ f = -(D f ⬝ᵥ e) := by linarith [ho e f he hf F.huv]
  have hdiag : D e ⬝ᵥ e = D f ⬝ᵥ f := by
    have h := ho (e + f) (e - f) (by rw [dotProduct_add, he, hf, add_zero])
      (by rw [dotProduct_sub, he, hf, sub_zero])
      (by rw [add_dotProduct, dotProduct_sub, dotProduct_sub, F.hu, F.hv, F.huv,
          dotProduct_comm f e, F.huv]; ring)
    simp only [map_add, map_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub] at h
    linarith
  have hux : u ⬝ᵥ x = 0 := by rw [dotProduct_comm, hu]
  have hvx : v ⬝ᵥ x = 0 := by rw [dotProduct_comm, hv]
  conv_lhs => rw [F.decomp u, F.decomp v]
  rw [F.dot_eq u v]
  simp only [hux, hvx, zero_smul, add_zero, map_add, map_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, heq, hdiag]
  ring

open NullPenrose.Potential

/-- The angular trace is taken from the actual derivative. -/
theorem offdiag_to_confKilling {Y : V3 → V3} (hx : x ⬝ᵥ x = 1) (ht : TF x T)
    (ho : ∀ p q, x ⬝ᵥ p = 0 → x ⬝ᵥ q = 0 → p ⬝ᵥ q = 0 →
      fderiv ℝ Y x p ⬝ᵥ q + fderiv ℝ Y x q ⬝ᵥ p = 2 * (T p ⬝ᵥ q))
    (hu : x ⬝ᵥ u = 0) (hv : x ⬝ᵥ v = 0) :
    confKilling Y x u v = 2 * (T u ⬝ᵥ v) := by
  obtain ⟨e, f, F⟩ := frame_at hx
  let D := fderiv ℝ Y x - T
  have hD : ∀ p q, x ⬝ᵥ p = 0 → x ⬝ᵥ q = 0 → p ⬝ᵥ q = 0 →
      D p ⬝ᵥ q + D q ⬝ᵥ p = 0 := by
    intro p q hp hq hpq
    simp only [D, sub_apply, sub_dotProduct, ht.symm q p]
    linarith [ho p q hp hq hpq]
  have h := offdiag_to_conformal F hD hu hv
  simp only [D, sub_apply, sub_dotProduct, ht.symm v u] at h
  rw [confKilling, deform, F.divA_eq, dotProduct_comm u (fderiv ℝ Y x v)]
  linear_combination h - (u ⬝ᵥ v) * ht.trace e f F

end

end NullPenrose.Uniformization.CK
