module

public import NullPenrose.Uniformization.SobolevSachs

/-!
# A spacetime collar in luminosity coordinates

The order of the coordinates is radius, retarded time, angular point.
The angular part is represented on the subspace orthogonal to the
unit vector. All derivatives used below are actual spacetime
derivatives of the metric coefficients.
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


namespace Sachs


abbrev Event := ℝ × ℝ × V3

def point (r : ℝ) (x : Sph) : Event := (r,0,pt x)

def ell : Event := (1,0,0)

def angular (v : V3) : Event := (0,0,v)

def screen (x : Sph) (i : Idx) : Event := angular (project (pt x) (basis i))

structure Field where
  val : Event → ℝ
  smooth : ContDiff ℝ ∞ val

namespace Field

variable (f : Field)

def restrict : Coeff := ⟨fun t => f.val (t.1,0,t.2),
  f.smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))⟩

def d (z v : Event) := fderiv ℝ f.val z v

lemma restrict_eq (r : ℝ) (x : Sph) : f.restrict.atPoint r x = f.val (point r x) := rfl

lemma radial (r : ℝ) (x : Sph) :
    f.d (point r x) ell = f.restrict.dot.atPoint r x := by
  have h : HasDerivAt (fun t => point t x) ell r :=
    (hasDerivAt_id' r).prodMk ((hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_const r (pt x)))
  exact (((f.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h).unique
    (f.restrict.point_deriv r x))

lemma horizontal (r : ℝ) (x : Sph) (i : Idx) :
    f.d (point r x) (screen x i) = Sobolev.tangentD i (f.restrict.atRadius r) (pt x) := by
  let A : V3 → Event := fun v => (r,0,v)
  have h : HasFDerivAt A
      ((0 : V3 →L[ℝ] ℝ).prod ((0 : V3 →L[ℝ] ℝ).prod (1 : V3 →L[ℝ] V3))) (pt x) :=
    (hasFDerivAt_const r _).prodMk ((hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_id _))
  change _ = fderiv ℝ (f.val ∘ A) (pt x) _
  rw [fderiv_comp _ (f.smooth.differentiable (by simp) _) h.differentiableAt,h.fderiv]
  rfl

end Field

structure Metric where
  h : Idx → Idx → Field
  Q : Field
  U : Idx → Field
  V : Field

namespace Metric

variable (M : Metric)

def slice : Tensor := fun i j => (M.h i j).restrict

def profiles : Sachs := ⟨M.Q.restrict,fun i => (M.U i).restrict,M.V.restrict⟩

def shift (z : Event) : V3 := fun i => (M.U i).val z

def N (z : Event) : Event := (-M.V.val z / (2 * z.1), 1, M.shift z)

def n (z : Event) : Event := (M.Q.val z)⁻¹ • M.N z

def hForm (z : Event) (u v : V3) := ∑ i, ∑ j, (M.h i j).val z * u i * v j

def screenPart (z a : Event) := a.2.2 - a.2.1 • M.shift z

/-- The full Bondi–Sachs metric, including the shift-square term. -/
def g (z a b : Event) : ℝ :=
  -(M.Q.val z) * (M.V.val z / z.1 * a.2.1 * b.2.1 + a.1 * b.2.1 + a.2.1 * b.1) +
    z.1 ^ 2 * M.hForm z (M.screenPart z a) (M.screenPart z b)

def dg (z a b c : Event) := fderiv ℝ (fun y => M.g y b c) z a

/-- The lower Christoffel symbol on fixed ambient coordinate vectors. -/
def K (z a b c : Event) := (M.dg z a b c + M.dg z b a c - M.dg z c a b) / 2

lemma g_smooth (z a b : Event) (hr : z.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => M.g y a b) z := by
  have hp (w : Event) (i : Idx) : ContDiff ℝ ∞ (fun y => M.screenPart y w i) :=
    contDiff_const.sub (contDiff_const.mul (M.U i).smooth)
  exact ((M.Q.smooth.neg.contDiffAt).mul
    ((((M.V.smooth.contDiffAt.div contDiffAt_fst hr).mul contDiffAt_const).mul
      contDiffAt_const).add contDiffAt_const |>.add contDiffAt_const)).add
      ((contDiffAt_fst.pow 2).mul
        ((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
          (((M.h i j).smooth.mul (hp a i)).mul (hp b j))).contDiffAt))

lemma g_ell (z b : Event) : M.g z ell b = -(M.Q.val z) * b.2.1 := by
  simp [g,screenPart,hForm,ell]

lemma g_ell' (z a : Event) : M.g z a ell = -(M.Q.val z) * a.2.1 := by
  simp [g,screenPart,hForm,ell]

lemma g_N (z a : Event) (hr : z.1 ≠ 0) :
    M.g z a (M.N z) = -(M.Q.val z) * (a.1 + a.2.1 * (M.V.val z / (2*z.1))) := by
  simp [g,screenPart,N,hForm]
  exact Or.inl (by field_simp; ring)

lemma g_N' (z a : Event) (hr : z.1 ≠ 0) :
    M.g z (M.N z) a = -(M.Q.val z) * (a.1 + a.2.1 * (M.V.val z / (2*z.1))) := by
  simp [g,screenPart,N,hForm]
  exact Or.inl (by field_simp; ring)

lemma g_smul (z a b : Event) (c : ℝ) : M.g z (c • a) b = c * M.g z a b := by
  have h : M.screenPart z (c • a) = c • M.screenPart z a := by
    simp only [screenPart,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_sub,mul_smul]
  simp only [g,h,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,hForm,Pi.smul_apply,Finset.mul_sum]
  generalize M.screenPart z a = u
  have he (i j : Idx) : (M.h i j).val z * (c * u i) * M.screenPart z b j =
      c * ((M.h i j).val z * u i * M.screenPart z b j) := by ring
  simp only [he,← Finset.mul_sum]
  ring

lemma g_angular (z : Event) (v w : V3) :
    M.g z (angular v) (angular w) = z.1 ^ 2 * M.hForm z v w := by
  simp [g,screenPart,angular]

lemma null_pair (z : Event) (hr : z.1 ≠ 0) (hq : M.Q.val z ≠ 0) :
    M.g z ell ell = 0 ∧ M.g z (M.n z) (M.n z) = 0 ∧ M.g z ell (M.n z) = -1 ∧
      ∀ v, M.g z (M.n z) (angular v) = 0 ∧ M.g z ell (angular v) = 0 := by
  refine ⟨by rw [M.g_ell]; simp [ell], ?_, ?_,fun v => ?_⟩
  · rw [n,g_smul,M.g_N' _ _ hr]
    simp [N,div_eq_mul_inv]
  · rw [M.g_ell]
    simp [n,N,hq]
  rw [n,g_smul,M.g_N' _ _ hr,g_ell]
  simp [angular]

lemma g_smul' (z a b : Event) (c : ℝ) : M.g z a (c • b) = c * M.g z a b := by
  have h : M.screenPart z (c • b) = c • M.screenPart z b := by
    simp only [screenPart,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_sub,mul_smul]
  simp only [g,h,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,hForm,Pi.smul_apply,Finset.mul_sum]
  generalize M.screenPart z b = u
  have he (i j : Idx) : (M.h i j).val z * M.screenPart z a i * (c * u j) =
      c * ((M.h i j).val z * M.screenPart z a i * u j) := by ring
  simp only [he,← Finset.mul_sum]
  ring

lemma g_add (z a b c : Event) : M.g z (a+b) c = M.g z a c + M.g z b c := by
  have h : M.screenPart z (a+b) = M.screenPart z a + M.screenPart z b := by
    simp only [screenPart,Prod.snd_add,Prod.fst_add,add_smul]
    abel
  simp only [g,h,Prod.snd_add,Prod.fst_add,hForm,Pi.add_apply,mul_add,add_mul,
    Finset.sum_add_distrib]
  ring

lemma g_add' (z a b c : Event) : M.g z c (a+b) = M.g z c a + M.g z c b := by
  have h : M.screenPart z (a+b) = M.screenPart z a + M.screenPart z b := by
    simp only [screenPart,Prod.snd_add,Prod.fst_add,add_smul]
    abel
  simp only [g,h,Prod.snd_add,Prod.fst_add,hForm,Pi.add_apply,mul_add,
    Finset.sum_add_distrib]
  ring

lemma hForm_unit (z : Event) (i j : Idx) :
    M.hForm z (basis i) (basis j) = (M.h i j).val z := by
  simp [hForm,basis,Pi.single_apply,mul_ite]

end Metric

end Sachs

end

end NullPenrose.Uniformization.Bondi.Luminosity
