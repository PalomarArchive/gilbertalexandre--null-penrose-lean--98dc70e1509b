module

public import NullPenrose.Uniformization.SobolevMatchedRegularity

/-!
# Differentiation on a generator sphere

We use projected Euclidean coordinate directions and evaluate
derivatives of radial extensions. The second derivatives acquire
the bracket of the projected directions. These formulas apply to
ordinary scalar or vector fields on the sphere itself.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


namespace AngularFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

def Smooth (n : WithTop ℕ∞) (f : Sph → E) : Prop :=
  ∀ x : Sph, ContDiffAt ℝ n (f ∘ pole) (pt x)

def D (i : Idx) (f : Sph → E) (x : Sph) : E :=
  fderiv ℝ (f ∘ pole) (pt x) (basis i)

variable {n m : WithTop ℕ∞} {f g : Sph → E} {a b : Sph → ℝ}

lemma radial_smooth_at (x : Sph) : ContDiffAt ℝ ∞ CK.radial (pt x) := by
  have hx := shell_ne (shell_pt x)
  exact ((ofLpL.contDiff.contDiffAt.comp _ ((contDiffAt_nrmE (n := ⊤) hx).comp _
    lift.contDiff.contDiffAt)).congr_of_eventuallyEq (radial_near hx))

lemma Smooth.lower (h : Smooth n f) (hm : m ≤ n) : Smooth m f := fun x => (h x).of_le hm

lemma Smooth.first (h : Smooth 2 f) : Smooth 1 f := h.lower (by norm_num)

lemma Smooth.differentiable (h : Smooth 1 f) (x : Sph) :
    DifferentiableAt ℝ (f ∘ pole) (pt x) := (h x).differentiableAt one_ne_zero

lemma Smooth.const (c : E) : Smooth n (fun _ => c) := fun _ => contDiffAt_const

lemma Smooth.add (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun x => f x + g x) := fun x => (hf x).add (hg x)

lemma Smooth.sub (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun x => f x - g x) := fun x => (hf x).sub (hg x)

lemma Smooth.smul (ha : Smooth n a) (hf : Smooth n f) :
    Smooth n (fun x => a x • f x) := fun x => (ha x).smul (hf x)

lemma Smooth.mul (ha : Smooth n a) (hb : Smooth n b) :
    Smooth n (fun x => a x * b x) := fun x => (ha x).mul (hb x)

lemma Smooth.sum {u : Idx → Sph → E} (h : ∀ i, Smooth n (u i)) :
    Smooth n (fun x => ∑ i, u i x) := fun x => ContDiffAt.sum (fun i _ => h i x)

lemma Smooth.comp {F : E → K} (hh : ContDiff ℝ n F) (hf : Smooth n f) :
    Smooth n (fun x => F (f x)) := fun x => hh.contDiffAt.comp _ (hf x)

lemma smooth_pt (n : ℕ∞) : Smooth n pt :=
  fun x => (radial_smooth_at x).of_le (by simp)

lemma smooth_coord (i : Idx) (n : ℕ∞) : Smooth n (fun x => pt x i) :=
  (smooth_pt n).comp (coord i).contDiff

lemma Smooth.derivative (hf : Smooth (n+1) f) (i : Idx) (hn : n ≤ ∞) :
    Smooth n (D i f) := by
  intro x
  have hr : ContDiffAt ℝ n CK.radial (pt x) := (radial_smooth_at x).of_le hn
  have hd : ContDiffAt ℝ n (fderiv ℝ (f ∘ pole)) (CK.radial (pt x)) := by
    rw [radial_pt]
    exact (hf x).fderiv_right le_rfl
  exact (hd.comp _ hr).clm_apply contDiffAt_const

lemma Smooth.derivative_one (hf : Smooth 2 f) (i : Idx) : Smooth 1 (D i f) :=
  Smooth.derivative (hf.lower (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)) i (by simp)

lemma D_const (i : Idx) (x : Sph) (c : E) : D i (fun _ => c) x = 0 := by
  change fderiv ℝ (fun _ => c) (pt x) _ = _
  simp

lemma D_pt (i : Idx) (x : Sph) : D i pt x = project (pt x) (basis i) := by
  change fderiv ℝ CK.radial (pt x) (basis i) = _
  rw [fderiv_radial_pt]

lemma D_coord (i j : Idx) (x : Sph) :
    D i (fun y => pt y j) x = sphere i j (pt x) := by
  change fderiv ℝ (fun v => CK.radial v j) (pt x) (basis i) = _
  rw [coord_der ((radial_smooth_at x).differentiableAt (by simp)),fderiv_radial_pt,
    project_apply, Sobolev.ContinuousGradient.coordinate_dot]
  simp [basis,sphere,Pi.single_apply,eq_comm]

lemma D_add (i : Idx) (x : Sph) (hf : Smooth 1 f) (hg : Smooth 1 g) :
    D i (fun y => f y + g y) x = D i f x + D i g x :=
  congrArg (fun L : V3 →L[ℝ] E => L (basis i))
    (((hf.differentiable x).hasFDerivAt.add (hg.differentiable x).hasFDerivAt).fderiv)

lemma D_sub (i : Idx) (x : Sph) (hf : Smooth 1 f) (hg : Smooth 1 g) :
    D i (fun y => f y - g y) x = D i f x - D i g x :=
  congrArg (fun L : V3 →L[ℝ] E => L (basis i))
    (((hf.differentiable x).hasFDerivAt.sub (hg.differentiable x).hasFDerivAt).fderiv)

lemma D_smul (i : Idx) (x : Sph) (ha : Smooth 1 a) (hf : Smooth 1 f) :
    D i (fun y => a y • f y) x = D i a x • f x + a x • D i f x := by
  have he := congrArg (fun L : V3 →L[ℝ] E => L (basis i))
    (((ha.differentiable x).hasFDerivAt.smul (hf.differentiable x).hasFDerivAt).fderiv)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, pole_pt] at he
  rw [add_comm]
  exact he

lemma D_mul (i : Idx) (x : Sph) (ha : Smooth 1 a) (hb : Smooth 1 b) :
    D i (fun y => a y * b y) x = D i a x * b x + a x * D i b x :=
  D_smul i x ha hb

lemma D_sum (i : Idx) (x : Sph) {u : Idx → Sph → E} (h : ∀ j, Smooth 1 (u j)) :
    D i (fun y => ∑ j, u j y) x = ∑ j, D i (u j) x := by
  have he := HasFDerivAt.fun_sum (u := Finset.univ)
    fun j _ => (h j |>.differentiable x).hasFDerivAt
  change fderiv ℝ (fun v => ∑ j, (u j ∘ pole) v) (pt x) (basis i) = _
  rw [he.fderiv, sum_apply]
  rfl

lemma D_comp (i : Idx) (x : Sph) {F : E → K}
    (h : DifferentiableAt ℝ F (f x)) (hf : Smooth 1 f) :
    D i (fun y => F (f y)) x = fderiv ℝ F (f x) (D i f x) := by
  have h' : DifferentiableAt ℝ F ((f ∘ pole) (pt x)) := by
    rw [Function.comp_apply, pole_pt]
    exact h
  change fderiv ℝ (F ∘ (f ∘ pole)) (pt x) (basis i) = _
  rw [fderiv_comp _ h' (hf.differentiable x),ContinuousLinearMap.comp_apply,
    Function.comp_apply,pole_pt]
  rfl

lemma D_trace (i : Idx) (x : Sph) {F : V3 → E}
    (hF : DifferentiableAt ℝ F (pt x)) :
    D i (fun y => F (pt y)) x = fderiv ℝ F (pt x) (project (pt x) (basis i)) := by
  rw [D_comp i x hF (smooth_pt 1),D_pt]

lemma Smooth.dot {u v : Sph → V3} (hu : Smooth n u) (hv : Smooth n v) :
    Smooth n (fun x => u x ⬝ᵥ v x) :=
  Smooth.sum (u := fun j x => u x j * v x j)
    fun j => (hu.comp (coord j).contDiff).mul (hv.comp (coord j).contDiff)

lemma D_component (i j : Idx) (x : Sph) {u : Sph → V3} (hu : Smooth 1 u) :
    D i (fun y => u y j) x = D i u x j :=
  coord_der (hu.differentiable x) _ _

lemma D_dot (i : Idx) (x : Sph) {u v : Sph → V3} (hu : Smooth 1 u) (hv : Smooth 1 v) :
    D i (fun y => u y ⬝ᵥ v y) x = D i u x ⬝ᵥ v x + u x ⬝ᵥ D i v x := by
  have ha (j : Idx) : Smooth 1 (fun x => u x j) := hu.comp (coord j).contDiff
  have hb (j : Idx) : Smooth 1 (fun x => v x j) := hv.comp (coord j).contDiff
  unfold dotProduct
  rw [D_sum i x (u := fun j y => u y j * v y j) (fun j => (ha j).mul (hb j)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [D_mul i x (ha j) (hb j),D_component i j x hu,D_component i j x hv]

lemma projected (hf : Smooth 1 f) (i : Idx) (x : Sph) :
    fderiv ℝ (f ∘ pole) (pt x) (Sobolev.Hessian.dir i (pt x)) = D i f x := by
  have h := D_trace i x (hf.differentiable x)
  simp only [Function.comp_apply,pole_pt] at h
  exact h.symm

lemma second (hf : Smooth 2 f) (i j : Idx) (x : Sph) :
    D i (D j f) x =
      fderiv ℝ (f ∘ pole) (pt x) (fderiv ℝ (Sobolev.Hessian.dir j) (pt x)
        (Sobolev.Hessian.dir i (pt x))) +
      fderiv ℝ (fderiv ℝ (f ∘ pole)) (pt x) (Sobolev.Hessian.dir i (pt x))
        (Sobolev.Hessian.dir j (pt x)) := by
  let L (v : V3) := fderiv ℝ (f ∘ pole) v (Sobolev.Hessian.dir j v)
  have he : D j f = fun y => L (pt y) := funext fun y => (projected hf.first j y).symm
  have hh := ((hf x).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (Sobolev.Hessian.dir_cont j).differentiable (by simp) (pt x)
  have h := hh.hasFDerivAt.clm_apply hd.hasFDerivAt
  rw [he, D_trace i x (F := L) h.differentiableAt]
  exact congrArg (fun T : V3 →L[ℝ] E => T (Sobolev.Hessian.dir i (pt x))) h.fderiv

theorem bracket (hf : Smooth 2 f) (i j : Idx) (x : Sph) :
    D i (D j f) x - D j (D i f) x = pt x i • D j f x - pt x j • D i f x := by
  have hs := (hf x).isSymmSndFDerivAt (by simp)
  rw [second hf, second hf, hs (Sobolev.Hessian.dir i (pt x)) (Sobolev.Hessian.dir j (pt x)),
    add_sub_add_right_eq_sub, ← map_sub, Sobolev.Hessian.bracket, map_sub, map_smul, map_smul,
    projected hf.first, projected hf.first]

end AngularFrame

end

end NullPenrose.Uniformization.Bondi.Luminosity
