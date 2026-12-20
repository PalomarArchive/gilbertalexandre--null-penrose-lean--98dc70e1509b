module

public import NullPenrose.Uniformization.FGTimelike

/-!
# Angular Levi-Civita connection of the graph metric

Projecting the ordinary derivative gives the round connection. The
difference tensor is obtained by polarizing the angular derivatives of
the graph metric, raising the output with its inverse and projecting.
These operations preserve the cubic order of the metric variation.
The frame is redundant, so no angular chart has an exceptional pole.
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

/-- Angular derivative of components, before projection. -/
def dv (i : J) (v : Vector) (p : X) : V3 := fun j => da i (fun q => v q j) p

def round (i : J) (v : Vector) (p : X) : V3 := P p *ᵥ dv i v p

lemma smooth_dv {v : Vector} (hv : SmoothVector v) (i : J) : SmoothVector (dv i v) :=
  fun j => (hv j).da i

lemma smooth_round {v : Vector} (hv : SmoothVector v) (i : J) :
    SmoothVector (round i v) := smooth_P.mulVec (smooth_dv hv i)

lemma da_coord (i j : J) (p : X) : da i (fun q => q.2 j) p = dir i p j := by
  let L : V3 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h := (L.hasFDerivAt.comp p hasFDerivAt_snd).fderiv
  exact congrArg (fun M : X →L[ℝ] ℝ => M (direction i p)) h

lemma da_mul {f g : Scalar} {p : X}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : J) :
    da i (fun q => f q * g q) p = da i f p * g p + f p * da i g p := by
  have h := (hf.hasFDerivAt.hasLineDerivAt (direction i p)).mul
    (hg.hasFDerivAt.hasLineDerivAt (direction i p))
  have h' : HasDerivAt (fun t : ℝ => f (p + t • direction i p) * g (p + t • direction i p))
      (da i (fun q => f q * g q) p) 0 :=
    (hf.mul hg).hasFDerivAt.hasLineDerivAt _
  convert h'.unique h using 1
  simp only [zero_smul,add_zero,da,direction,dir]

lemma dv_dir (i j : J) (p : X) :
    dv i (dir j) p = -(dir i p j • p.2) - p.2 j • dir i p := by
  ext k
  have he : (fun q : X => dir j q k) =
      (fun q : X => axis j k - q.2 j * q.2 k) := by
    funext q
    simp [dir,project_apply,axis]
  have hf : DifferentiableAt ℝ (fun q : X => q.2 j) p := by fun_prop
  have hg : DifferentiableAt ℝ (fun q : X => q.2 k) p := by fun_prop
  have ha : da i (fun q => axis j k - q.2 j * q.2 k) p =
      -da i (fun q => q.2 j * q.2 k) p :=
    congrArg (fun L : X →L[ℝ] ℝ => L (direction i p))
      ((hf.mul hg).hasFDerivAt.const_sub (axis j k)).fderiv
  change da i (fun q => dir j q k) p = _
  rw [he,ha,da_mul hf hg,da_coord,da_coord]
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma P_dir (i : J) (z : ℝ) (x : Sph) : P (cut z x) *ᵥ dir i (cut z x) = dir i (cut z x) := by
  rw [P_mulVec]
  exact project_eq (project_tan x _)

/-- Round derivative on the projected frame. -/
lemma round_dir (i j : J) (z : ℝ) (x : Sph) :
    round i (dir j) (cut z x) = -(pt x j) • dir i (cut z x) := by
  rw [round,dv_dir,Matrix.mulVec_sub,Matrix.mulVec_neg,Matrix.mulVec_smul,
    Matrix.mulVec_smul,P_dir,show P (cut z x) *ᵥ (cut z x).2 = 0 from P_self z x,
    smul_zero,neg_zero,zero_sub,neg_smul]
  rfl

/-- Lie bracket of projected coordinate fields. -/
def bracket (i j : J) (p : X) : V3 := dv i (dir j) p - dv j (dir i) p

lemma frame_bracket (i j : J) (p : X) :
    bracket i j p = p.2 i • dir j p - p.2 j • dir i p := by
  have hs : dir i p j = dir j p i := by
    rw [dir,dir,← P_apply,← P_apply,(P_symm p).apply]
  rw [bracket,dv_dir,dv_dir,hs]
  abel

namespace Data
variable {A : Data}

/-- Angular derivative in a projected direction, with other slots held fixed. -/
def metricD (A : Data) (i : J) (p : X) : Mat :=
  Matrix.of fun a b => da i (fun q => A.Q q a b) p

lemma metricD_symmetric (A : Data) :
    ∀ᶠ p in collar, ∀ i : J, (A.metricD i p).IsSymm := by
  have hd : ∀ᶠ p in collar, ∀ a b, DifferentiableAt ℝ (fun q => A.Q q a b) p :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => (A.smooth_Q a b).differentiable
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp hd] with z hz
  intro x i
  ext a b
  have h := hasDerivAt_angular_slice (hz x a b) i
  have he : (fun t : ℝ => A.Q (z,radial (pt x + t • axis i)) a b) =
      (fun t : ℝ => A.Q (z,radial (pt x + t • axis i)) b a) :=
    funext fun t => (A.Q_symm z (pole (pt x + t • axis i))).apply b a
  rw [he] at h
  exact (hasDerivAt_angular_slice (hz x b a) i).unique h

def lower (A : Data) (p : X) (k i j : J) : ℝ :=
  (A.metricD i p k j + A.metricD j p k i - A.metricD k p i j) / 2

def koszul (A : Data) (i : J) (p : X) : Mat :=
  Matrix.of fun k j => dir i p ⬝ᵥ fun l => A.lower p k l j

/-- Connection difference applied in the direction of the i-th projected axis. -/
def correction (A : Data) (i : J) (p : X) : Mat :=
  P p * A.inverse p * A.koszul i p * P p

/-- Covariant derivative along the i-th projected axis. -/
def cov (A : Data) (i : J) (v : Vector) (p : X) : V3 :=
  round i v p + A.correction i p *ᵥ v p

lemma correction_order (hn : A.IsNull) (i j k : J) :
    Flat 3 (fun p => A.correction i p j k) := by
  have hl (a b c : J) : Flat 3 (fun p => A.lower p a b c) :=
    (((Q_angular hn b a c).add (Q_angular hn c a b)).sub (Q_angular hn a b c)).div_const 2
  have ht (a b : J) : Flat 3 (fun p => A.koszul i p a b) :=
    Flat.sum fun l => (hl a l b).mul_left (smooth_dir i l)
  exact Flat.sum fun a => (Flat.sum fun b =>
    (ht b a).mul_left (smooth_P.mul A.smooth_inverse j b)).mul_right (smooth_P a k)

lemma correction_smooth (hn : A.IsNull) (i : J) :
    SmoothTensor (A.correction i) := fun j k => (correction_order hn i j k).reg

lemma cov_smooth (hn : A.IsNull) {v : Vector} (hv : SmoothVector v) (i : J) :
    SmoothVector (A.cov i v) := fun j =>
  (smooth_round hv i j).add ((correction_smooth hn i).mulVec hv j)

lemma correction_dir (A : Data) :
    ∀ᶠ p in collar, ∀ i j, A.correction i p *ᵥ dir j p = A.correction j p *ᵥ dir i p := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.metricD_symmetric] with z hz
  intro x i j
  let p := cut z x
  have he (k a b : J) : A.lower p k a b = A.lower p k b a := by
    unfold lower
    have hs : A.metricD k p a b = A.metricD k p b a := (hz x k).apply b a
    rw [hs,add_comm]
  have h : A.koszul i p *ᵥ dir j p = A.koszul j p *ᵥ dir i p := by
    ext k
    simp only [koszul,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [he k a b]
      ring
  simp only [correction,← Matrix.mulVec_mulVec,P_dir]
  rw [show A.koszul i (cut z x) *ᵥ dir j (cut z x) = _ from h]

/-- Torsion vanishes on the projected frame. -/
theorem torsion_free (A : Data) :
    ∀ᶠ p in collar, ∀ i j, A.cov i (dir j) p - A.cov j (dir i) p = bracket i j p := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.correction_dir] with z hz
  intro x i j
  rw [cov,cov,hz x i j,add_sub_add_right_eq_sub,round_dir,round_dir,frame_bracket,
    neg_smul,neg_smul,neg_sub_neg]
  rfl

lemma cov_tangent (A : Data) :
    ∀ᶠ p in collar, ∀ i W, p.2 ⬝ᵥ A.cov i W p = 0 := by
  refine forall_sky fun z x i W => ?_
  simp only [cov,round,correction,dotProduct_add,← Matrix.mulVec_mulVec,P_mulVec,
    cut,project_tan,add_zero]

lemma koszul_eq (A : Data) :
    ∀ᶠ p in collar, ∀ i, A.koszul i p + (A.koszul i p)ᵀ = A.metricD i p := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.metricD_symmetric] with z hz
  intro x i
  let p := cut z x
  ext a b
  have he (k : J) :
      A.lower p a k b + A.lower p b k a = A.metricD k p a b := by
    unfold lower
    have h (l r s : J) : A.metricD l p r s = A.metricD l p s r := (hz x l).apply s r
    rw [h k b a,h a k b,h b k a]
    ring
  change (dir i p ⬝ᵥ fun k => A.lower p a k b) +
      (dir i p ⬝ᵥ fun k => A.lower p b k a) = da i (fun q => A.Q q a b) p
  rw [← dotProduct_add,dotProduct_comm]
  have hs : (fun k => A.lower p a k b) + (fun k => A.lower p b k a) =
      fun k => A.metricD k p a b := funext he
  rw [hs]
  exact da_dot (f := fun q => A.Q q a b) (p := p) (v := dir i p) (project_tan x _)

lemma Q_tangent (A : Data) :
    ∀ᶠ p in collar, ∀ v : V3, p.2 ⬝ᵥ v = 0 → p.2 ⬝ᵥ A.Q p *ᵥ v = 0 := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.Q_radial] with z hz
  intro x v hv
  rw [Q_move,hz x,smul_dotProduct,hv,smul_zero]

lemma Q_project (A : Data) :
    ∀ᶠ p in collar, ∀ v w : V3, p.2 ⬝ᵥ v = 0 →
      v ⬝ᵥ A.Q p *ᵥ (P p *ᵥ w) = v ⬝ᵥ A.Q p *ᵥ w := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.Q_tangent] with z hz
  intro x v w hv
  rw [Q_move,Q_move _ z x v w,dotProduct_mulVec,← Matrix.mulVec_transpose,
    (P_symm _).eq,P_mulVec,project_eq (hz x v hv)]

lemma correction_pair (A : Data) :
    ∀ᶠ p in collar, ∀ i, ∀ v w : V3, p.2 ⬝ᵥ v = 0 → p.2 ⬝ᵥ w = 0 →
      v ⬝ᵥ A.Q p *ᵥ (A.correction i p *ᵥ w) = v ⬝ᵥ A.koszul i p *ᵥ w := by
  filter_upwards [A.Q_project,A.Q_unit] with p hp hu
  intro i v w hv hw
  simp only [correction,← Matrix.mulVec_mulVec]
  rw [hp v _ hv,P_mulVec,project_eq hw,inverse,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec]

lemma correction_identity (A : Data) :
    ∀ᶠ p in collar, ∀ i, ∀ v w : V3, p.2 ⬝ᵥ v = 0 → p.2 ⬝ᵥ w = 0 →
      (A.correction i p *ᵥ v) ⬝ᵥ A.Q p *ᵥ w + v ⬝ᵥ A.Q p *ᵥ (A.correction i p *ᵥ w) =
      v ⬝ᵥ A.metricD i p *ᵥ w := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp A.correction_pair,eventually_collar.mp A.koszul_eq]
    with z hp he
  intro x i v w hv hw
  rw [Q_move _ z x (A.correction i (cut z x) *ᵥ v) w,dotProduct_comm _ w,
    hp x i w v hw hv,hp x i v w hv hw,← he x i,Matrix.add_mulVec,dotProduct_add,
    dotProduct_mulVec,← Matrix.mulVec_transpose,dotProduct_comm _ v,add_comm]

lemma da_metric (A : Data) {V W : Vector} (hv : SmoothVector V) (hw : SmoothVector W) :
    ∀ᶠ p in collar, ∀ i,
      da i (fun q => V q ⬝ᵥ A.Q q *ᵥ W q) p =
        dv i V p ⬝ᵥ A.Q p *ᵥ W p + V p ⬝ᵥ A.metricD i p *ᵥ W p +
          V p ⬝ᵥ A.Q p *ᵥ dv i W p := by
  have hd (X : Vector) (hx : SmoothVector X) : ∀ᶠ p in collar, ∀ j,
    DifferentiableAt ℝ (fun q => X q j) p := eventually_all.mpr fun j => (hx j).differentiable
  have hq : ∀ᶠ p in collar, ∀ j k,
      DifferentiableAt ℝ (fun q => A.Q q j k) p :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (A.smooth_Q j k).differentiable
  filter_upwards [hd V hv,hd W hw,hq,(hv.dot (A.smooth_Q.mulVec hw)).differentiable]
    with p hV hW hQ h
  intro i
  let line (t : ℝ) := p + t • direction i p
  have h₁ (j : J) : HasDerivAt (fun t => V (line t) j) (dv i V p j) 0 :=
    (hV j).hasFDerivAt.hasLineDerivAt _
  have h₂ (k : J) : HasDerivAt (fun t => W (line t) k) (dv i W p k) 0 :=
    (hW k).hasFDerivAt.hasLineDerivAt _
  have h₃ (j k : J) : HasDerivAt (fun t => A.Q (line t) j k) (A.metricD i p j k) 0 :=
    (hQ j k).hasFDerivAt.hasLineDerivAt _
  have hg (j : J) : HasDerivAt (fun t => (A.Q (line t) *ᵥ W (line t)) j)
      ((A.metricD i p *ᵥ W p) j + (A.Q p *ᵥ dv i W p) j) 0 := by
    have hg' := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (h₃ j k).mul (h₂ k)
    simp only [Pi.mul_apply,Finset.sum_add_distrib,show line 0 = p by simp [line]] at hg'
    exact hg'
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h₁ j).mul (hg j)
  simp only [Pi.mul_apply,Finset.sum_add_distrib,show line 0 = p by simp [line],
    mul_add,← add_assoc] at he
  exact HasDerivAt.unique (h.hasFDerivAt.hasLineDerivAt (direction i p)) he

/-- The angular connection is compatible with the compact graph metric
on arbitrary smooth tangent fields. The physical scaling is constant
along every angular direction on the cut. -/
theorem metric_compatible (A : Data) {V W : Vector} (hv : SmoothVector V) (hw : SmoothVector W) :
    ∀ᶠ p in collar, p.2 ⬝ᵥ V p = 0 → p.2 ⬝ᵥ W p = 0 → ∀ i,
      da i (fun q => V q ⬝ᵥ A.Q q *ᵥ W q) p =
        A.cov i V p ⬝ᵥ A.Q p *ᵥ W p + V p ⬝ᵥ A.Q p *ᵥ A.cov i W p := by
  refine eventually_collar.mpr ?_
  filter_upwards [eventually_collar.mp (A.da_metric hv hw),
    eventually_collar.mp A.correction_identity,eventually_collar.mp A.Q_project] with z hd hc hp
  intro x ht hs i
  let p := cut z x
  have h : round i V p ⬝ᵥ A.Q p *ᵥ W p = dv i V p ⬝ᵥ A.Q p *ᵥ W p := by
    rw [Q_move _ z x (round i V p),Q_move _ z x (dv i V p),dotProduct_comm _ (W p),
      round,hp x _ _ hs,dotProduct_comm]
  rw [hd x,← hc x i _ _ ht hs,cov,cov,add_dotProduct,Matrix.mulVec_add,dotProduct_add,h]
  rw [round,hp x _ _ ht]
  ring

end Data

end NullPenrose.Uniformization.FG
end
