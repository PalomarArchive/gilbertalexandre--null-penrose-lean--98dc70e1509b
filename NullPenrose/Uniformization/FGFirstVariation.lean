module

public import NullPenrose.Uniformization.FGVariation

/-!
# First variation of the induced metric

Three projected ambient axes form a Parseval frame on the unit sphere.
The second fundamental form in a normal direction is half the first
variation of the physical pullback on that frame. Computations may
use any extension of the variation off the sphere whose velocity is
tangent to the ambient cylinder.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix

def dir (i : J) (p : X) : V3 := project p.2 (axis i)

lemma smooth_dir (i : J) : SmoothVector (dir i) :=
  fun j => by simpa only [P_apply,dir] using smooth_P j i

lemma dir_tangent : ∀ᶠ p in collar, ∀ i : J, p.2 ⬝ᵥ dir i p = 0 :=
  forall_sky fun _ x _ => project_tan x _

def direction (i : J) (p : X) : X := (0, dir i p)

def dfield (W : X → Cyl) (i : J) (p : X) : Cyl :=
  fderiv ℝ W p (direction i p)

namespace Data
variable {A : Data}

def test (A : Data) (i : J) (p : X) : Cyl := A.E p (dir i p)

lemma test_eq (A : Data) : ∀ᶠ p in collar, ∀ i,
    A.test i p = fderiv ℝ A.atGraph p (direction i p) := by
  filter_upwards [A.graph.differentiable,dir_tangent] with p hp ht
  intro i
  rw [← A.liftGraph_eq_fderiv hp (show p.2 ⬝ᵥ (direction i p).2 = 0 from ht i)]
  simp [test,E,frame,liftGraph,direction]

/-- The induced physical metric of a parametrization on the projected frame. -/
def induced (A : Data) (F : X → Cyl) (p : X) : Mat := Matrix.of fun i j =>
  A.physical (F p) (dfield F i p) (dfield F j p)

/-- The first variation in the direction W. -/
def varying (A : Data) (W : X → Cyl) (s : ℝ) (p : X) : Cyl := A.atGraph p + s • W p

def second (A : Data) (W : X → Cyl) (p : X) : Mat := Matrix.of fun i j =>
  deriv (fun t => A.induced (A.varying W t) p i j) 0 / 2

/-- The physical trace of the first variation. -/
def mean (A : Data) (W : X → Cyl) : Scalar := contract A.qInv (A.second W)

lemma varying_diff (A : Data) :
    ∀ᶠ p in collar, ∀ W : X → Cyl, DifferentiableAt ℝ W p →
      ∀ s i, dfield (A.varying W s) i p = A.test i p + s • dfield W i p := by
  have hg : ∀ᶠ p in collar, DifferentiableAt ℝ A.atGraph p :=
    collar_of_near fun x => (((A.atGraph_smooth x).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
      (by simp)).mono fun _ h => h.differentiableAt one_ne_zero
  filter_upwards [A.test_eq,hg] with p ht hp
  intro W hw s i
  rw [ht i]
  have h := (hp.hasFDerivAt.add (hw.hasFDerivAt.const_smul s)).fderiv
  exact congrArg (fun L : X →L[ℝ] Cyl => L (direction i p)) h

lemma moving_deriv (A : Data) :
    ∀ᶠ p in collar, ∀ d u v a b : Cyl, HasDerivAt
      (fun t : ℝ => A.physical (A.atGraph p + t • d) (u + t • a) (v + t • b))
      (A.dphysical d p u v + A.physical (A.atGraph p) u b +
        A.physical (A.atGraph p) a v) 0 := by
  filter_upwards [A.physical_deriv] with p hp
  intro d u v a b
  have hid := hasDerivAt_id' (0:ℝ)
  have h := ((hp d u v).add (hid.mul (hp d u b))).add
    (hid.mul ((hp d a v).add (hid.mul (hp d a b))))
  simp only [Pi.add_apply,Pi.mul_apply,zero_smul,add_zero,one_mul,zero_mul] at h
  apply h.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  dsimp only [Pi.add_apply,Pi.mul_apply]
  rw [physical_left,physical_scale_left,physical_right,physical_scale,
    physical_right,physical_scale]

/-- Explicit derivative at the original graph. -/
def variation (A : Data) (p : X) (i j : J) (d a b : Cyl) : ℝ :=
  A.dphysical d p (A.test i p) (A.test j p) +
    A.physical (A.atGraph p) (A.test i p) b +
    A.physical (A.atGraph p) a (A.test j p)

lemma derivative_induced (A : Data) :
    ∀ᶠ p in collar, ∀ W : X → Cyl, DifferentiableAt ℝ W p → ∀ i j,
      HasDerivAt (fun t => A.induced (A.varying W t) p i j)
        (A.variation p i j (W p) (dfield W i p) (dfield W j p)) 0 := by
  filter_upwards [A.varying_diff,A.moving_deriv] with p hd h
  intro W hw i j
  apply (h (W p) (A.test i p) (A.test j p) (dfield W i p) (dfield W j p)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    simp only [induced,Matrix.of_apply,hd W hw]
    rfl

lemma second_eq (A : Data) :
    ∀ᶠ p in collar, ∀ W : X → Cyl, DifferentiableAt ℝ W p → ∀ i j,
      A.second W p i j = A.variation p i j (W p) (dfield W i p) (dfield W j p) / 2 := by
  filter_upwards [A.derivative_induced] with p hp
  exact fun W hw i j => congrArg (· / 2) (hp W hw i j).deriv

lemma dmetric_add (A : Data) (p : X) (d e u v : Cyl) :
    A.dmetric (d + e) p u v = A.dmetric d p u v + A.dmetric e p u v := by
  have h₁ : A.dtt (d + e) p = A.dtt d p + A.dtt e p := by simp [dtt,partialAt]
  have h₂ : A.dta (d + e) p = A.dta d p + A.dta e p := by ext i; simp [dta,partialAt]
  have h₃ : A.daa (d + e) p = A.daa d p + A.daa e p := by ext i j; simp [daa,partialAt]
  simp only [dmetric,h₁,h₂,h₃,add_dotProduct,Matrix.add_mulVec,dotProduct_add]
  ring

lemma dmetric_smul (A : Data) (p : X) (d u v : Cyl) (r : ℝ) :
    A.dmetric (r • d) p u v = r * A.dmetric d p u v := by
  have h₁ : A.dtt (r • d) p = r • A.dtt d p := by simp [dtt,partialAt]
  have h₂ : A.dta (r • d) p = r • A.dta d p := by ext i; simp [dta,partialAt]
  have h₃ : A.daa (r • d) p = r • A.daa d p := by ext i j; simp [daa,partialAt]
  simp only [dmetric,h₁,h₂,h₃,smul_dotProduct,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  ring

lemma dphysical_add (A : Data) (p : X) (d e u v : Cyl) :
    A.dphysical (d + e) p u v = A.dphysical d p u v + A.dphysical e p u v := by
  simp only [dphysical,dmetric_add,Prod.fst_add]
  ring

lemma dphysical_smul (A : Data) (p : X) (d u v : Cyl) (r : ℝ) :
    A.dphysical (r • d) p u v = r * A.dphysical d p u v := by
  simp only [dphysical,dmetric_smul,Prod.smul_fst,smul_eq_mul]
  ring

lemma mean_add (A : Data) {W Y : X → Cyl}
    (hw : ∀ᶠ p in collar, DifferentiableAt ℝ W p)
    (hy : ∀ᶠ p in collar, DifferentiableAt ℝ Y p) :
    ∀ᶠ p in collar, A.mean (W + Y) p = A.mean W p + A.mean Y p := by
  filter_upwards [A.second_eq,hw,hy] with p h dw dy
  have he : A.second (W + Y) p = A.second W p + A.second Y p := by
    ext i j
    have hd (k : J) : dfield (W + Y) k p = dfield W k p + dfield Y k p :=
      congrArg (fun L : X →L[ℝ] Cyl => L (direction k p))
        (dw.hasFDerivAt.add dy.hasFDerivAt).fderiv
    rw [Matrix.add_apply,h _ (dw.add dy),h _ dw,h _ dy,hd,hd,Pi.add_apply]
    simp only [variation,dphysical_add,physical_left,physical_right]
    ring
  unfold mean contract
  rw [he,mul_add,Matrix.trace_add]

lemma mean_smul (A : Data) {W : X → Cyl}
    (hw : ∀ᶠ p in collar, DifferentiableAt ℝ W p) (r : ℝ) :
    ∀ᶠ p in collar, A.mean (r • W) p = r * A.mean W p := by
  filter_upwards [A.second_eq,hw] with p h dw
  have he : A.second (r • W) p = r • A.second W p := by
    ext i j
    have hd (k : J) : dfield (r • W) k p = r • dfield W k p :=
      congrArg (fun L : X →L[ℝ] Cyl => L (direction k p))
        (dw.hasFDerivAt.const_smul r).fderiv
    rw [Matrix.smul_apply,h _ (dw.const_smul r),h _ dw,hd,hd,Pi.smul_apply]
    simp only [variation,dphysical_smul,physical_scale_left,physical_scale,smul_eq_mul]
    ring
  unfold mean contract
  rw [he,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

lemma diff_N (A : Data) : ∀ᶠ p in collar, DifferentiableAt ℝ A.N p :=
  Eventually.of_forall fun _ => by unfold N; fun_prop

lemma dfield_N (A : Data) (p : X) (i : J) : dfield A.N i p = 0 := by
  have h : DifferentiableAt ℝ A.N p := by unfold N; fun_prop
  have hd : HasDerivAt (fun t : ℝ => A.N (p + t • direction i p)) 0 0 := by
    simpa [N,direction] using hasDerivAt_const (0:ℝ) (A.N p)
  exact HasDerivAt.unique (h.hasFDerivAt.hasLineDerivAt (direction i p)) hd

lemma dir_pair (p : X) (M : Mat) (i j : J) :
    dir i p ⬝ᵥ M *ᵥ dir j p = (P p * M * P p) i j := by
  have he (k) : dir k p = P p *ᵥ axis k := (P_mulVec _ _).symm
  rw [he,he,Matrix.mulVec_mulVec]
  have hg : (P p *ᵥ axis i) = axis i ᵥ* P p := by
    rw [← Matrix.mulVec_transpose,(P_symm p).eq]
  rw [hg,← dotProduct_mulVec,Matrix.mulVec_mulVec,← mul_assoc]
  simp [axis]

theorem mean_N (A : Data) :
    ∀ᶠ p in collar, A.L * A.mean A.N p = A.normal p := by
  filter_upwards [A.second_eq,A.diff_N,A.radial_second,dir_tangent,A.radial_trace,
    (show ∀ᶠ p in collar, P p * P p = P p from forall_sky P_idem)]
    with p h hd hs ht he hid
  have hN : A.N p = (-p.1 / A.L) • radialDir := A.N_graph p
  have hq : P p * A.secondN p * P p = A.secondN p := by
    simp only [secondN,slice,squash,Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul]
    simp only [← mul_assoc,hid]
    simp only [mul_assoc,hid]
  have heq : A.second A.N p = A.secondN p := by
    ext i j
    have h' := hs (dir i p) (dir j p) (ht i) (ht j)
    rw [dir_pair,hq,A.radialPair_eq _ _ _ rfl] at h'
    rw [h _ hd, h', variation, dfield_N,dfield_N,hN,dphysical_smul]
    simp [test, physical,metric]
  unfold mean
  rw [show contract A.qInv (A.second A.N) p = contract A.qInv A.secondN p by
    rw [contract,contract,heq],he]

end Data

end NullPenrose.Uniformization.FG
end
