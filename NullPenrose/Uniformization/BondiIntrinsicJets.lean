module

public import NullPenrose.Uniformization.BondiIntrinsic

/-!
# Ambient representatives for angular geometry

Every component of the angular connection, the raised shear,
Gaussian curvature, and divergence has a jointly smooth extension
in radius and sky coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity

open GeometricPullback

def Coeff.tangent (F : Coeff) (i : Idx) : Coeff where
  val z := Sobolev.tangentD i (F.atRadius z.1) z.2
  smooth := by
    simp_rw [Coeff.tangent_eq]
    have hp : ContDiff ℝ ∞ (fun z : Base3 => project z.2 (basis i)) := by
      simp only [project_apply,Sobolev.ContinuousGradient.coordinate_dot]
      fun_prop
    exact (F.smooth.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hp)

namespace Fields

variable (X : Fields)

def residual (i j : Idx) : Coeff :=
  ⟨fun z => (X.g.atRadius z.1 - sphere) i j z.2,
    (X.g i j).smooth.sub (show ContDiff ℝ ∞ (fun z : Base3 => sphere i j z.2)
      by unfold sphere;fun_prop)⟩

lemma residual_smooth (k i j : Idx) :
    ContDiff ℝ ∞ (fun z : Base3 => Ambient.deriv (X.g.atRadius z.1 - sphere) k i j z.2) :=
  ((((X.residual i j).tangent k).smooth.add
    (((CK.coord i).contDiff.comp contDiff_snd).mul (X.residual k j).smooth))).add
      (((CK.coord j).contDiff.comp contDiff_snd).mul (X.residual i k).smooth)

def christoffel (l i j : Idx) : Coeff where
  val z := Ambient.gamma (X.g.atRadius z.1 - sphere) l i j z.2
  smooth := ContDiff.sum fun b _ => (X.inverse_smooth l b).mul
    ((((X.residual_smooth i j b).add (X.residual_smooth j i b)).sub
      (X.residual_smooth b i j)).div_const _)

def raised (i j : Idx) : Coeff where
  val z := Ambient.raise (X.g.atRadius z.1 - sphere) (X.g.dot.atRadius z.1) i j z.2
  smooth := ContDiff.sum fun k _ => (X.inverse_smooth k i).mul (X.g.dot j k).smooth

lemma connection_smooth (k l i j : Idx) :
    ContDiff ℝ ∞ (fun z : Base3 =>
      Ambient.deriv3 (Ambient.gamma (X.g.atRadius z.1 - sphere)) k l i j z.2) := by
  have hv (m : Idx) : ContDiff ℝ ∞ (fun z : Base3 => z.2 m) :=
    (CK.coord m).contDiff.comp contDiff_snd
  exact (((((X.christoffel l i j).tangent k).smooth.add
    ((hv l).mul (X.christoffel k i j).smooth)).add
      ((hv i).mul (X.christoffel l k j).smooth))).add
        ((hv j).mul (X.christoffel l i k).smooth)

def ricci (i j : Idx) : Coeff where
  val z := Ambient.ricci (X.g.atRadius z.1 - sphere) i j z.2
  smooth := by
    have hg : ContDiff ℝ ∞ (fun z : Base3 => sphere i j z.2) := by unfold sphere; fun_prop
    exact hg.add (ContDiff.sum fun l _ =>
      ((X.connection_smooth l l i j).sub (X.connection_smooth j l i l)).add
        (ContDiff.sum fun m _ =>
          ((X.christoffel l l m).smooth.mul (X.christoffel m i j).smooth).sub
            ((X.christoffel l j m).smooth.mul (X.christoffel m i l).smooth)))

def gaussProfile : Coeff where
  val z := (∑ i, ∑ j, Ambient.inverse (X.g.atRadius z.1 - sphere) i j z.2 *
    (X.ricci i j).val z) / 2
  smooth := (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (X.inverse_smooth i j).mul (X.ricci i j).smooth).div_const _

def divProfile : Coeff where
  val z := ∑ i, (((X.lifted X.w i).tangent i).val z + z.2 i * (X.lifted X.w i).val z +
    ∑ j, (X.christoffel i i j).val z * (X.lifted X.w j).val z)
  smooth := ContDiff.sum fun i _ =>
    ((((X.lifted X.w i).tangent i).smooth.add
      (((CK.coord i).contDiff.comp contDiff_snd).mul (X.lifted X.w i).smooth))).add
        (ContDiff.sum fun j _ => (X.christoffel i i j).smooth.mul (X.lifted X.w j).smooth)

lemma gaussProfile_eq (r : ℝ) (x : Sph) : X.gaussProfile.atPoint r x = X.curvature r x := rfl

lemma divProfile_eq (r : ℝ) (x : Sph) : X.divProfile.atPoint r x = X.div r x := rfl

end Fields

end Luminosity

end NullPenrose.Uniformization.Bondi
end
