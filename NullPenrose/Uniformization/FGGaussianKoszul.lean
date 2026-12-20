module

public import NullPenrose.Uniformization.FGGaussianSky

/-!
# Change of the Levi-Civita connection at a terminal sphere

Differentiate the isometry along curves in the four-dimensional cylinder.
Projecting the test vectors onto each intermediate tangent plane produces
the spherical correction to the ordinary Hessian. Koszul's formula then
gives the transformation of the lowered Christoffel term.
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

namespace GaussianEnd


namespace Change
open Gaussian.Normal (N)

variable {A : Data} {P : Change} {M : Raw} {p : X}

lemma perpendicular (h : RegularPoint A p) {v : Cyl} (hv : Tan p.2 v) :
    A.physical (A.atGraph p) v (N (A.atGraph p)) = 0 := by
  rcases p with ⟨z,u⟩
  obtain ⟨x,rfl⟩ := SmoothSky.of_sphere (x := u) h.sphere
  have ht : A.ta (z,A.φ (z,pt x),pt x) ⬝ᵥ pt x = 0 :=
    (dotProduct_comm _ _).trans (A.mixed_tan _ _ _)
  have he : v.2.2 ⬝ᵥ pt x = 0 := hv
  simp [Data.physical,Data.metric,Data.gta,Data.gaa,Data.atGraph,N,horizontal,smul_dotProduct,
    ht,Matrix.add_mulVec,Matrix.smul_mulVec,A.angular_tan,dotProduct_smul,he]

lemma projected {c : Cyl} (w : Cyl) :
    proj c.2.2 w = w - Gaussian.inner c w • N c := by
  rcases w with ⟨s,t,w⟩
  simp [proj,tproj,Gaussian.inner,N,horizontal,dotProduct_comm c.2.2 w]

lemma project_pair (h : RegularPoint A p) {v : Cyl} (hv : Tan p.2 v) (w : Cyl) :
    A.physical (A.atGraph p) v (proj p.2 w) = A.physical (A.atGraph p) v w := by
  rw [show p.2 = (A.atGraph p).2.2 from rfl,projected,sub_eq_add_neg,← neg_smul,
    A.physical_right,A.physical_scale,perpendicular h hv,mul_zero,add_zero]

lemma project_curve {c a : Cyl} {γ : ℝ → Cyl} (hγ : γ 0 = c) (hd : HasDerivAt γ a 0)
    {b : Cyl} (hb : Tan c.2.2 b) :
    HasDerivAt (fun t => proj (γ t).2.2 b) (-(Gaussian.inner a b) • N c) 0 := by
  have hh : HasDerivAt (fun t => (γ t).2.2) a.2.2 0 := hd.snd.snd
  have hN : HasDerivAt (fun t => N (γ t)) (horizontal a.2.2) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hh)
  have hi := hasDerivAt_dot hh (hasDerivAt_const (0:ℝ) b.2.2)
  have h₀ := (hasDerivAt_const (0:ℝ) b).sub (hi.smul hN)
  have h : c.2.2 ⬝ᵥ b.2.2 = 0 := (dotProduct_comm _ _).trans hb
  simp only [hγ,h,dotProduct_zero,add_zero,zero_smul,zero_add,zero_sub] at h₀
  simp only [projected,Gaussian.inner,neg_smul]
  exact h₀

def corrected (P : Change) (c a b : Cyl) :=
  P.H c a b - Gaussian.inner a b • P.D c (N c)

lemma pushed_curve {c a : Cyl} {γ : ℝ → Cyl} (hγ : γ 0 = c) (hd : HasDerivAt γ a 0)
    {b : Cyl} (hb : Tan c.2.2 b) (P : Change) :
    HasDerivAt (fun t => P.D (γ t) (proj (γ t).2.2 b)) (P.corrected c a b) 0 := by
  have he := ((P.D_C1.differentiable one_ne_zero c).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd hγ.symm).clm_apply (project_curve hγ hd hb)
  simpa only [Function.comp_apply,hγ,Collar.proj_eq hb,map_smul,map_neg,corrected,H,neg_smul,
    sub_eq_add_neg,add_comm] using he

lemma eval_curve {a b d : Cyl} (h : RegularPoint A p)
    {γ : ℝ → Cyl} (hγ : γ 0 = A.atGraph p) (hd : HasDerivAt γ a 0)
    (hb : Tan p.2 b) (hd' : Tan p.2 d) :
    HasDerivAt (fun t => A.physical (γ t) (proj (γ t).2.2 b) (proj (γ t).2.2 d))
      (A.dphysical a p b d) 0 := by
  have hh := hd.prodMk ((project_curve hγ hd (b := b) hb).prodMk
    (project_curve hγ hd (b := d) hd'))
  have he := (h.evaluation b d).hasFDerivAt.comp_hasDerivAt_of_eq 0 hh (by
    rw [hγ,show (A.atGraph p).2.2 = p.2 from rfl,Collar.proj_eq hb,Collar.proj_eq hd'])
  rw [h.derivative,A.physical_scale,A.physical_scale_left,h.symmetric _ d,
    perpendicular h hb,perpendicular h hd',mul_zero,mul_zero,add_zero,add_zero] at he
  exact he

lemma source_curve {a b d : Cyl} (M : Raw) (P : Change)
    {c : Cyl} {γ : ℝ → Cyl} (hγ : γ 0 = c) (hd : HasDerivAt γ a 0)
    (hb : Tan c.2.2 b) (hd' : Tan c.2.2 d) :
    HasDerivAt (fun t => M.g (P.f (γ t))
      (P.D (γ t) (proj (γ t).2.2 b)) (P.D (γ t) (proj (γ t).2.2 d)))
      (M.d (P.f c) (P.D c a) (P.D c b) (P.D c d) +
        M.g (P.f c) (P.corrected c a b) (P.D c d) +
        M.g (P.f c) (P.D c b) (P.corrected c a d)) 0 := by
  have hh := (P.diff c).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hγ.symm
  have hg := (M.smooth.differentiable (by norm_num) (P.f c)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hh (by rw [Function.comp_apply,hγ])
  have he := (hg.clm_apply (pushed_curve hγ hd hb P)).clm_apply (pushed_curve hγ hd hd' P)
  simp only [hγ,Function.comp_apply,Collar.proj_eq hb,Collar.proj_eq hd',add_apply] at he
  exact he

namespace Isometry

variable (e : P.Isometry A M (A.atGraph p)) (h : RegularPoint A p)
include e h

theorem metric_derivative {a b d : Cyl} (ha : Tan p.2 a)
    (hb : Tan p.2 b) (hd : Tan p.2 d) :
    let c := A.atGraph p
    A.dphysical a p b d =
      M.d (P.f c) (P.D c a) (P.D c b) (P.D c d) +
      M.g (P.f c) (P.corrected c a b) (P.D c d) +
      M.g (P.f c) (P.D c b) (P.corrected c a d) := by
  obtain ⟨γ,hγ,hg,hs⟩ := curve (y := A.atGraph p) h.sphere ha
  apply (eval_curve h hγ hg hb hd).unique
  apply (source_curve M P hγ hg hb hd).congr_of_eventuallyEq
  have ht : Tendsto γ (𝓝 0) (𝓝 (A.atGraph p)) := hγ ▸ hg.continuousAt
  filter_upwards [hs,ht.eventually e] with t h₁ h₂
  exact (h₂ h₁).2 _ _ (Collar.proj_tan h₁ _) (Collar.proj_tan h₁ _)

lemma d_symmetric {a b d : Cyl} (ha : Tan p.2 a) (hb : Tan p.2 b) (hd : Tan p.2 d) :
    A.dphysical a p b d = A.dphysical a p d b := by
  rw [e.metric_derivative h ha hb hd,e.metric_derivative h ha hd hb,M.d_symm _ _ _ (P.D _ d),
    M.symm _ (P.corrected _ _ b),M.symm _ (P.D _ b)]
  ring

end Isometry

lemma corrected_comm (P : Change) (c a b : Cyl) : P.corrected c a b = P.corrected c b a := by
  have h : IsSymmSndFDerivAt ℝ P.f c :=
    P.regular.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [corrected,corrected,Gaussian.inner,Gaussian.inner,dotProduct_comm]
  exact congrArg (· - _) (h a b)

namespace Isometry

theorem koszul (e : P.Isometry A M (A.atGraph p)) (h : RegularPoint A p)
    {a b d : Cyl} (ha : Tan p.2 a) (hb : Tan p.2 b) (hd : Tan p.2 d) :
    let c := A.atGraph p
    A.christoffel p a b d =
      M.K (P.f c) (P.D c a) (P.D c b) (P.D c d) +
      M.g (P.f c) (P.corrected c a b) (P.D c d) := by
  dsimp only
  rw [Data.christoffel,e.metric_derivative h ha hb hd,e.metric_derivative h hb ha hd,
    e.metric_derivative h hd ha hb,Raw.K,P.corrected_comm _ b a,P.corrected_comm _ d a,
    P.corrected_comm _ d b,M.symm _ (P.corrected _ a d)]
  ring

end Isometry
end Change
end GaussianEnd

end NullPenrose.Uniformization.FG
end
