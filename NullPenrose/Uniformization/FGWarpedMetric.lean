module

public import NullPenrose.Uniformization.FGGaussianBoundary
public import NullPenrose.Uniformization.FGStaticComplete


/-!
# Spherical Gaussian metric and its first two derivatives

The line element is `A du² + 2B du ds + Q γ`, with `u = 0` the
outgoing half-sheet. The tensor on the angular part is extended by
orthogonal projection on the unit sphere. Its ordinary second derivative
in the ambient coordinates retains the curvature term `ddh`.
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
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd.Warped


abbrev Pair := ℝ × ℝ

/-- Spherical block in outgoing affine coordinates. The `du ds`
coefficient is written with its sign. -/
structure Block where
  A : Pair → ℝ
  B : Pair → ℝ
  Q : Pair → ℝ
  a_smooth : ContDiff ℝ ∞ A
  b_smooth : ContDiff ℝ ∞ B
  q_smooth : ContDiff ℝ ∞ Q
  a_zero : ∀ s, A (s,0) = 0
  b_zero : ∀ s, B (s,0) = -1

def base (a : Event) : Pair := (a.1,a.2.1)

def axial (a b : Event) := a.2.1 * b.2.1
def crossTerm (a b : Event) := a.1*b.2.1 + a.2.1*b.1
def hpair (y a b : Event) :=
  Gaussian.inner a b - Gaussian.inner y a * Gaussian.inner y b

namespace Block

variable (P : Block)

def metric (y a b : Event) :=
  P.A (base y)*axial a b + P.B (base y)*crossTerm a b + P.Q (base y)*hpair y a b

lemma metric_symm (y a b : Event) : P.metric y a b = P.metric y b a := by
  rw [metric,metric,hpair,hpair,Gaussian.inner_symm a]
  unfold axial crossTerm
  ring

lemma metric_add (y a b c : Event) :
    P.metric y (a+b) c = P.metric y a c + P.metric y b c := by
  simp only [metric,hpair,axial,crossTerm,Gaussian.inner,Prod.fst_add,Prod.snd_add,
    add_dotProduct,dotProduct_add]
  ring

lemma metric_smul (y a b : Event) (r : ℝ) :
    P.metric y (r • a) b = r * P.metric y a b := by
  simp only [metric,hpair,axial,crossTerm,Gaussian.inner,Prod.smul_fst,Prod.smul_snd,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

def tensor (y : Event) : Form :=
  Gaussian.form (P.metric y) (P.metric_symm y) (P.metric_add y) (P.metric_smul y)

lemma smooth : ContDiff ℝ ∞ P.tensor := by
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
  change ContDiff ℝ ∞ (fun y => P.metric y a b)
  have h : ContDiff ℝ ∞ base := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hi (c : Event) : ContDiff ℝ ∞ (fun y : Event => Gaussian.inner y c) :=
    contDiff_dot (contDiff_snd.comp contDiff_snd) contDiff_const
  exact (((P.a_smooth.comp h).mul contDiff_const).add
    ((P.b_smooth.comp h).mul contDiff_const)).add ((P.q_smooth.comp h).mul
      (contDiff_const.sub ((hi a).mul (hi b))))

def raw : Raw where
  g := P.tensor
  smooth := P.smooth.of_le (by simp)
  symm := P.metric_symm
  normal y hx b := by
    change P.metric y (horizontal y.2.2) b = _
    change y.2.2 ⬝ᵥ y.2.2 = 1 at hx
    simp [metric,axial,crossTerm,hpair,Gaussian.inner,horizontal,hx]

lemma raw_eq (y a b : Event) :
    P.raw.g y a b =
      P.A (base y)*axial a b + P.B (base y)*crossTerm a b + P.Q (base y)*hpair y a b := rfl

lemma sheet (z : Base) (a b : Event) :
    P.raw.g (atH z) a b = - crossTerm a b + P.Q (z.1,0)*hpair (atH z) a b := by
  rw [raw_eq,show base (atH z) = (z.1,0) from rfl,P.a_zero,P.b_zero]
  ring

lemma split {z : Base} (hx : z.2 ∈ S2) : P.raw.Split (atH z) := by
  refine ⟨hx,?_,?_⟩
  · intro a
    simp [sheet,crossTerm,hpair,Gaussian.inner,ell]
  · intro a
    simp [sheet,crossTerm,hpair,Gaussian.inner,other]

end Block

def d (F : Pair → ℝ) (a : Event) (p : Pair) := fderiv ℝ F p (base a)
def dd (F : Pair → ℝ) (a b : Event) (p : Pair) := d (d F b) a p

lemma d_smooth {F : Pair → ℝ} (h : ContDiff ℝ ∞ F) (b : Event) :
    ContDiff ℝ ∞ (d F b) := (h.fderiv_right (by simp)).clm_apply contDiff_const

lemma base_deriv (y a : Event) :
    HasDerivAt (fun t => base (affineLine y a t)) (base a) 0 := by
  change HasDerivAt (fun t : ℝ => base y + t • base a) _ 0
  exact (((hasDerivAt_id' (0:ℝ)).smul_const (base a)).const_add (base y)).congr_deriv
    (one_smul ℝ _)

lemma d_line {F : Pair → ℝ} (h : ContDiff ℝ ∞ F) (y a : Event) :
    HasDerivAt (fun t => F (base (affineLine y a t))) (d F a (base y)) 0 :=
  (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (base_deriv y a) (by rw [affine_zero])

lemma d_angle (y a b : Event) :
    HasDerivAt (fun t => Gaussian.inner (affineLine y a t) b) (Gaussian.inner a b) 0 := by
  simp only [Gaussian.inner,affineLine,Prod.snd_add,Prod.smul_snd,add_dotProduct,
    smul_dotProduct,smul_eq_mul]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (a.2.2 ⬝ᵥ b.2.2)).const_add
    (y.2.2 ⬝ᵥ b.2.2))

def dh (y a b c : Event) :=
  -(Gaussian.inner a b * Gaussian.inner y c + Gaussian.inner y b * Gaussian.inner a c)

def ddh (a b c e : Event) :=
  -(Gaussian.inner b c * Gaussian.inner a e + Gaussian.inner a c * Gaussian.inner b e)

lemma dh_line (y a b c : Event) :
    HasDerivAt (fun t => hpair (affineLine y a t) b c) (dh y a b c) 0 := by
  have h := ((d_angle y a b).mul (d_angle y a c)).const_sub (Gaussian.inner b c)
  rw [affine_zero] at h
  exact h

lemma ddh_line (y a b c e : Event) :
    HasDerivAt (fun t => dh (affineLine y a t) b c e) (ddh a b c e) 0 :=
  (((d_angle y a e).const_mul (Gaussian.inner b c)).add
    ((d_angle y a c).mul_const (Gaussian.inner b e))).neg

namespace Block
variable (P : Block)

lemma raw_d (y a b c : Event) :
    P.raw.d y a b c =
      d P.A a (base y)*axial b c + d P.B a (base y)*crossTerm b c +
      (d P.Q a (base y)*hpair y b c + P.Q (base y)*dh y a b c) := by
  apply (P.raw.first y a b c).unique
  have h := (((d_line P.a_smooth y a).mul_const (axial b c)).add
    ((d_line P.b_smooth y a).mul_const (crossTerm b c))).add
    ((d_line P.q_smooth y a).mul (dh_line y a b c))
  rw [affine_zero] at h
  exact h

lemma raw_dd (y a b c e : Event) :
    P.raw.dd y a b c e =
      dd P.A a b (base y)*axial c e + dd P.B a b (base y)*crossTerm c e +
      (dd P.Q a b (base y)*hpair y c e + d P.Q b (base y)*dh y a c e +
        (d P.Q a (base y)*dh y b c e + P.Q (base y)*ddh a b c e)) := by
  apply (P.raw.second y a b c e).unique
  have h := (((d_line (d_smooth P.a_smooth b) y a).mul_const (axial c e)).add
    ((d_line (d_smooth P.b_smooth b) y a).mul_const (crossTerm c e))).add
    (((d_line (d_smooth P.q_smooth b) y a).mul (dh_line y a c e)).add
      ((d_line P.q_smooth y a).mul (ddh_line y a b c e)))
  rw [affine_zero] at h
  simp only [raw_d]
  exact h

variable {z : Base} {a b c e : Event}

lemma on_tangent (ha : Tan z.2 a) (b : Event) :
    P.raw.g (atH z) a b = - crossTerm a b + P.Q (z.1,0) * Gaussian.inner a b := by
  rw [sheet,hpair,Gaussian.inner_symm (atH z) a,show Gaussian.inner a (atH z) = 0 from ha,
    zero_mul,sub_zero]

lemma angular (ha : Tan z.2 a) :
    P.raw.Q (atH z) a b = P.Q (z.1,0) * Gaussian.inner a b := by
  rw [Raw.Q,sheet,hpair,Gaussian.inner_symm (atH z) (horizontal _),
    show Gaussian.inner (horizontal a.2.2) (atH z) = 0 from ha]
  simp [Gaussian.inner,horizontal,crossTerm]

lemma d_tangent (a : Event) (hb : Tan z.2 b) (hc : Tan z.2 c) :
    P.raw.d (atH z) a b c =
      d P.A a (z.1,0)*axial b c + d P.B a (z.1,0)*crossTerm b c +
      d P.Q a (z.1,0)*Gaussian.inner b c := by
  rw [raw_d,hpair,dh,Gaussian.inner_symm (atH z) b,Gaussian.inner_symm (atH z) c,
    show Gaussian.inner b (atH z) = 0 from hb,show Gaussian.inner c (atH z) = 0 from hc]
  simp [base,atH]

lemma G_tangent (a b : Event) (hc : Tan z.2 c) (he : Tan z.2 e) :
    P.raw.G (atH z) a b c e =
      dd P.A a b (z.1,0)*axial c e + dd P.B a b (z.1,0)*crossTerm c e +
      (dd P.Q a b (z.1,0)*Gaussian.inner c e + P.Q (z.1,0)*ddh a b c e) := by
  rw [Raw.G,raw_dd,d_tangent _ _ hc he,hpair,dh,dh,
    Gaussian.inner_symm (atH z) c,Gaussian.inner_symm (atH z) e,
    show Gaussian.inner c (atH z) = 0 from hc,show Gaussian.inner e (atH z) = 0 from he]
  have h (F : Pair → ℝ) : d F (horizontal (atH z).2.2) (z.1,0) = 0 := by
    rw [d,show base (horizontal (atH z).2.2) = 0 from rfl,map_zero]
  simp [h,show base (atH z) = (z.1,0) from rfl]

lemma inaffinity (z : Base) : P.raw.inaffinity z = 0 := by
  rw [Raw.inaffinity,d_tangent _ _ (show Tan z.2 ell from zero_dotProduct _)
    (show Tan z.2 ell from zero_dotProduct _)]
  simp [axial,crossTerm,Gaussian.inner,ell]

end Block
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
