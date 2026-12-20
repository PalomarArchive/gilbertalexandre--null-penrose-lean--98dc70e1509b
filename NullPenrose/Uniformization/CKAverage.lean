module

public import NullPenrose.Uniformization.ClassicalBounds
public import NullPenrose.Uniformization.CKKernel

/-!
# Realizing the conformal Killing kernel by scalar Green potentials

We keep both the value and the derivative of each potential as integrals
over the same normalized sky. In particular, the derivative integrands
include the subtraction at the singular point. The estimates also give
Hölder regularity of the ambient derivatives restricted to the sky.
-/

@[expose] public section

namespace NullPenrose.Uniformization.CK

noncomputable section

variable {α : Exponent} [S : FunctionScale α]

open MeasureTheory Filter Topology Function
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Potential.Schauder

/-- Coordinates in the Hilbert norm used by the Green operator. -/
def lift : V3 →L[ℝ] Fit.E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap

@[simp] lemma lift_pt (x : Sph) : lift (pt x) = (x : Fit.E3) := rfl
@[simp] lemma ofLpL_lift (u : V3) : ofLpL (lift u) = u := rfl

/-- Coordinate projection on the ambient space. -/
def coord (i : Fin 3) : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj i

lemma coord_apply (i : Fin 3) (x : V3) : coord i x = x i := rfl

lemma holder_const (c : ℝ) : Regular (fun _ : Sph => c) := Regular.const c

lemma holder_pt (L : V3 →L[ℝ] ℝ) : Regular (fun x => L (pt x)) :=
  Regular.coord (L.comp ofLpL)
lemma holder_coord (i : Fin 3) : Regular (fun x => pt x i) := holder_pt (coord i)

lemma holder_mul {f g : Sph → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x * g x) := hf.mul hg

lemma holder_sub {f g : Sph → ℝ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x - g x) := hf.sub hg

lemma holder_sum (f : Fin 3 → Sph → ℝ) (hf : ∀ i, Regular (f i)) :
    Regular (fun x => ∑ i, f i x) := Regular.sum f hf

/-- An integrable function having the specified normalized average. -/
structure Avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Sph → E) (a : E) : Prop where
  int : Integrable f skyMeasure
  eq : ∫ y, f y ∂skyMeasure = a

namespace Avg

section Linear

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : Sph → E} {a b : E}

lemma of_int (h : Integrable f skyMeasure) : Avg f (∫ y, f y ∂skyMeasure) := ⟨h, rfl⟩

lemma add (hf : Avg f a) (hg : Avg g b) : Avg (fun y => f y + g y) (a + b) :=
  ⟨hf.int.add hg.int, by rw [integral_add hf.int hg.int, hf.eq, hg.eq]⟩

lemma sub (hf : Avg f a) (hg : Avg g b) : Avg (fun y => f y - g y) (a - b) :=
  ⟨hf.int.sub hg.int, by rw [integral_sub hf.int hg.int, hf.eq, hg.eq]⟩

lemma clm [CompleteSpace E] [CompleteSpace G] (hf : Avg f a) (L : E →L[ℝ] G) :
    Avg (fun y => L (f y)) (L a) :=
  ⟨L.integrable_comp hf.int, by rw [L.integral_comp_comm hf.int, hf.eq]⟩

lemma congr (hf : Avg f a) (he : ∀ y, f y = g y) (hab : a = b) : Avg g b := by
  rwa [← funext he, ← hab]

end Linear

variable {f g : Sph → ℝ} {a b : ℝ}

lemma mul (hf : Avg f a) (c : ℝ) : Avg (fun y => f y * c) (a * c) :=
  ⟨hf.int.mul_const _, by rw [integral_mul_const, hf.eq]⟩

lemma left_mul (hf : Avg f a) (c : ℝ) : Avg (fun y => c * f y) (c * a) :=
  ⟨hf.int.const_mul _, by rw [integral_const_mul, hf.eq]⟩

lemma sum {f : Fin 3 → Sph → ℝ} {a : Fin 3 → ℝ} (hf : ∀ i, Avg (f i) (a i)) :
    Avg (fun y => ∑ i, f i y) (∑ i, a i) := by
  simp only [Fin.sum_univ_three]
  exact ((hf 0).add (hf 1)).add (hf 2)

lemma eq_const (hf : Avg f a) (c : ℝ) (he : ∀ᵐ y ∂skyMeasure, f y = c) : a = c := by
  rw [← hf.eq, integral_congr_ae he, integral_const]
  simp

end Avg

/-- Ambient form of the Green vector and the derivative kernel. -/
def k (x y : Sph) := ofLpL (gK x y)

def dk (x y : Sph) (u : V3) := ofLpL (DK x y (lift u))

lemma fderiv_nrmE_lift {x : Sph} {u : V3} (hu : pt x ⬝ᵥ u = 0) :
    fderiv ℝ nrmE x (lift u) = lift u := by
  rw [fderiv_nrmE_sph, sub_apply, ContinuousLinearMap.id_apply, rk1_apply, ← dotE_eq_inner]
  change lift u - (pt x ⬝ᵥ u) • (x : Fit.E3) = _
  rw [hu, zero_smul, sub_zero]

/-- Scalar potentials and both their integrands. -/
structure Represents (F : V3 → ℝ) (A : Sph → Sph → ℝ)
    (D : Sph → V3 → Sph → ℝ) : Prop where
  c1 : ∀ x, ContDiffAt ℝ 1 F (pt x)
  val : Regular (fun x => F (pt x))
  der : ∀ u, Regular (fun x => fderiv ℝ F (pt x) u)
  avg : ∀ x, Avg (A x) (F (pt x))
  davg : ∀ x u, pt x ⬝ᵥ u = 0 → Avg (D x u) (fderiv ℝ F (pt x) u)

namespace Represents

variable {F G : V3 → ℝ} {A B : Sph → Sph → ℝ} {D L : Sph → V3 → Sph → ℝ}

lemma add (h : Represents F A D) (g : Represents G B L) :
    Represents (fun p => F p + G p) (fun x y => A x y + B x y)
      (fun x u y => D x u y + L x u y) := by
  have hd (x : Sph) (u : V3) : fderiv ℝ (fun p => F p + G p) (pt x) u =
      fderiv ℝ F (pt x) u + fderiv ℝ G (pt x) u := by
    rw [fderiv_fun_add ((h.c1 x).differentiableAt one_ne_zero)
      ((g.c1 x).differentiableAt one_ne_zero)]
    rfl
  refine ⟨fun x => (h.c1 x).add (g.c1 x), h.val.add g.val, fun u => ?_,
    fun x => (h.avg x).add (g.avg x), fun x u hu => ?_⟩
  · simp_rw [hd]
    exact (h.der u).add (g.der u)
  · rw [hd]
    exact (h.davg x u hu).add (g.davg x u hu)

lemma sub (h : Represents F A D) (g : Represents G B L) :
    Represents (fun p => F p - G p) (fun x y => A x y - B x y)
      (fun x u y => D x u y - L x u y) := by
  have hd (x : Sph) (u : V3) : fderiv ℝ (fun p => F p - G p) (pt x) u =
      fderiv ℝ F (pt x) u - fderiv ℝ G (pt x) u := by
    rw [fderiv_fun_sub ((h.c1 x).differentiableAt one_ne_zero)
      ((g.c1 x).differentiableAt one_ne_zero)]
    rfl
  refine ⟨fun x => (h.c1 x).sub (g.c1 x), holder_sub h.val g.val, fun u => ?_,
    fun x => (h.avg x).sub (g.avg x), fun x u hu => ?_⟩
  · simp_rw [hd]
    exact holder_sub (h.der u) (g.der u)
  · rw [hd]
    exact (h.davg x u hu).sub (g.davg x u hu)

lemma mul_coord (h : Represents F A D) (i : Fin 3) :
    Represents (fun p => p i * F p) (fun x y => pt x i * A x y)
      (fun x u y => u i * A x y + pt x i * D x u y) := by
  have hd (x : Sph) (u : V3) : fderiv ℝ (fun p => p i * F p) (pt x) u =
      u i * F (pt x) + pt x i * fderiv ℝ F (pt x) u := by
    have hd := (coord i).hasFDerivAt.mul ((h.c1 x).differentiableAt one_ne_zero).hasFDerivAt
    change fderiv ℝ ((coord i : V3 → ℝ) * F) (pt x) u = _
    rw [hd.fderiv]
    simp [coord_apply]
    ring
  refine ⟨fun x => (coord i).contDiff.contDiffAt.mul (h.c1 x), holder_mul (holder_coord i) h.val,
    fun u => ?_, fun x => (h.avg x).left_mul _, fun x u hu => ?_⟩
  · simp_rw [hd]
    exact (holder_mul (holder_const _) h.val).add (holder_mul (holder_coord i) (h.der u))
  · rw [hd]
    exact ((h.avg x).left_mul _).add ((h.davg x u hu).left_mul _)

lemma sum {F : Fin 3 → V3 → ℝ} {A : Fin 3 → Sph → Sph → ℝ}
    {D : Fin 3 → Sph → V3 → Sph → ℝ} (h : ∀ i, Represents (F i) (A i) (D i)) :
    Represents (fun p => ∑ i, F i p) (fun x y => ∑ i, A i x y)
      (fun x u y => ∑ i, D i x u y) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

lemma congr (h : Represents F A D) (ha : ∀ x y, A x y = B x y)
    (hd : ∀ x u y, D x u y = L x u y) : Represents F B L := by
  rwa [← funext (fun x => funext (ha x)), ← funext (fun x => funext (fun u => funext (hd x u)))]

end Represents

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
/-- Convolution against one component of the Green vector. -/
theorem represents_green {f : SF} (hf : Regular f) (i : Fin 3) :
    ∃ F, Represents F (fun x y => f y * k x y i)
      (fun x u y => (f y - f x) * dk x y u i) := by
  obtain ⟨H, hH, h⟩ := hf.power
  let L := (coord i).comp ofLpL
  let F := L ∘ greenE f ∘ lift
  have hc (x : Sph) : ContDiffAt ℝ 1 (greenE f) (lift (pt x)) := by
    rw [lift_pt]
    exact (Power.smooth (f := f) h hH).contDiffAt (isOpen_ne_zero.mem_nhds (sph_ne_zero x))
  have hd (x : Sph) (u : V3) : fderiv ℝ F (pt x) u = L (greenE' f x (lift u)) := by
    have h₁ : HasFDerivAt (greenE f) (greenE' f x) (lift (pt x)) :=
      (Power.derivative (f := f) h hH).1 _ (sph_ne_zero x)
    have h₂ := L.hasFDerivAt.comp (pt x) (h₁.comp (pt x) lift.hasFDerivAt)
    rw [show F = L ∘ greenE f ∘ lift from rfl, h₂.fderiv]
    rfl
  have hv (x : Sph) : F (pt x) = L (greenOp f x) := by
    simp only [F, comp_apply, lift_pt, greenE_sph]
  refine ⟨F, fun x => L.contDiff.contDiffAt.comp _ ((hc x).comp _ lift.contDiff.contDiffAt),
    ?_, fun u => ?_, fun x => ?_, fun x u hu => ?_⟩
  · simp_rw [hv]
    exact hf.value L
  · simp_rw [hd]
    have hd' (x : Sph) := ((Power.derivative (f := f) h hH).1 _ (sph_ne_zero x)).fderiv
    simp_rw [← hd']
    exact hf.derivative L (lift u)
  · rw [hv, greenOp_apply]
    refine ((Avg.of_int (integrable_smul_kernel f (integrable_gK x))).clm L).congr ?_ rfl
    intro y
    rw [map_smul]
    rfl
  · rw [hd, greenE', radE_sph]
    change Avg _ (L (Lg f x (fderiv ℝ nrmE x (lift u))))
    rw [fderiv_nrmE_lift hu]
    let A : (Fit.E3 →L[ℝ] Fit.E3) →L[ℝ] Fit.E3 := ContinuousLinearMap.apply ℝ _ (lift u)
    refine (((Avg.of_int (Power.int_center (f := f) h hH x)).clm A).clm L).congr ?_ rfl
    intro y
    rw [map_smul, map_smul]
    rfl

theorem represents_coord {f : Sph → ℝ} (hf : Regular f) (i : Fin 3) :
    ∃ F, Represents F (fun x y => f y * (pt x + k x y) i)
      (fun x u y => f y * u i + (f y - f x) * dk x y u i) := by
  obtain ⟨G, hG⟩ := represents_green (f := ⟨f, hf.continuous⟩) hf i
  let a := ∫ y, f y ∂skyMeasure
  have hF : Represents (fun _ => a) (fun _ => f) (fun _ _ _ => 0) := by
    refine ⟨fun _ => contDiffAt_const, holder_const a, fun _ => by simp only [fderiv_fun_const]; exact holder_const _,
      fun _ => Avg.of_int (integrable_of_cont hf.continuous), fun _ _ _ => ?_⟩
    simp only [fderiv_fun_const]
    exact ⟨integrable_const _, integral_zero _ _⟩
  refine ⟨_, ((hF.mul_coord i).add hG).congr ?_ ?_⟩
  · intro x y
    simp only [ContinuousMap.coe_mk, Pi.add_apply]
    ring
  · intro x u y
    simp only [ContinuousMap.coe_mk]
    ring

/-- The standard ambient basis. -/
def basis (i : Fin 3) : V3 := Pi.single i 1

lemma basis_decomp (v : V3) : ∑ i, v i • basis i = v := by
  ext j
  simp [basis, Finset.sum_apply, Pi.single_apply]

lemma component_sum (D : End3) (v : V3) (i : Fin 3) :
    ∑ j, D (basis j) i * v j = D v i := by
  conv_rhs => rw [← basis_decomp v]
  simp [map_sum, Finset.sum_apply, mul_comm]

/-- A Hölder tensor with ambient components. -/
def IsTensor (T : Sph → End3) := ∀ i j, Regular (fun y => T y (basis j) i)

variable {T : Sph → End3}

def moment (T : Sph → End3) (i : Fin 3) (y : Sph) := pt y i • T y

lemma IsTensor.moment (hT : IsTensor T) (i : Fin 3) : IsTensor (moment T i) :=
  fun j l => holder_mul (holder_coord i) (hT j l)

def W (T : Sph → End3) (x y : Sph) := T y (pt x + k x y)

def dW (T : Sph → End3) (x : Sph) (u : V3) (y : Sph) :=
  T y u + T y (dk x y u) - T x (dk x y u)

/-- Simultaneous convolution of every row of the tensor by the Green
vector, with the ambient linear term required by the numerator. -/
theorem realizes_W (hT : IsTensor T) :
    ∃ F : V3 → V3, ∀ i : Fin 3, Represents (fun p => F p i)
      (fun x y => W T x y i) (fun x u y => dW T x u y i) := by
  choose F hF using fun i j => represents_coord (hT i j) j
  refine ⟨fun p i => ∑ j, F i j p, fun i => ?_⟩
  refine (Represents.sum (hF i)).congr ?_ ?_
  · intro x y
    exact component_sum (T y) _ i
  · intro x u y
    simp only [sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, component_sum,
      dW, Pi.add_apply, Pi.sub_apply]
    ring

lemma W_moment (i : Fin 3) (x y : Sph) :
    W (moment T i) x y = pt y i • W T x y := rfl

lemma dW_moment (i : Fin 3) (x : Sph) (u : V3) (y : Sph) :
    dW (moment T i) x u y =
      pt y i • T y (u + dk x y u) - pt x i • T x (dk x y u) := by
  simp [dW, moment, smul_add]

set_option maxHeartbeats 1000000 in
/-- Realization of the full kernel and the integrable derivative by
linear combinations of scalar Green potentials. -/
theorem realizes_transport (hT : IsTensor T) :
    ∃ Y : V3 → V3, ∀ i : Fin 3, Represents (fun p => Y p i)
      (fun x y => transport (pt x) (pt y) (W T x y) i)
      (fun x u y => regular (pt x) (pt y) (T x) (T y) u (k x y) (dk x y u) i) := by
  obtain ⟨F, hF⟩ := realizes_W hT
  choose M hM using fun j => realizes_W (hT.moment j)
  let Y (p : V3) (i : Fin 3) := F p i + (∑ j, p j * M j p i) -
    p i * (∑ j, p j * F p j) - ∑ j, p j * M i p j
  refine ⟨Y, fun i => ?_⟩
  have h₁ := Represents.sum (fun j => (hM j i).mul_coord j)
  have h₂ := (Represents.sum (fun j => (hF j).mul_coord j)).mul_coord i
  have h₃ := Represents.sum (fun j => (hM i j).mul_coord j)
  refine ((((hF i).add h₁).sub h₂).sub h₃).congr ?_ ?_
  · intro x y
    simp only [W_moment, transport, dot3, Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  · intro x u y
    simp only [W_moment, dW_moment]
    simp only [W, dW, regular, classical, dTransport, transport, dot3,
      Fin.sum_univ_three, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, map_add]
    ring

end

end NullPenrose.Uniformization.CK
