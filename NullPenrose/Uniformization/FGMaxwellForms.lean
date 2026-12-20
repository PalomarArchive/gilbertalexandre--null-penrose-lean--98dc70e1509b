module

public import NullPenrose.Uniformization.FGMaxwellObservations

/-!
# Smooth radial electric and magnetic two-forms

The electric form is the wedge of the affine and transverse coordinates
times a smooth radial coefficient. Its dual is a fixed multiple of the
oriented sphere area form. Both exterior derivatives vanish on tangent
triples, including the radial and transverse directions.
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


namespace Warped

open EM BoundaryMaxwell ChargedPenrose
namespace Charged

def alternating (B : Event → Event → ℝ)
    (hs : ∀ a b, B a b = - B b a)
    (ha : ∀ a b c, B (a+b) c = B a c + B b c)
    (hr : ∀ a b r, B (r • a) b = r * B a b) : Form :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a => LinearMap.toContinuousLinearMap {
      toFun := B a
      map_add' := by intro b c; rw [hs,ha,hs b a,hs c a]; ring
      map_smul' := by intro r b; rw [hs,hr,hs b a,mul_neg,neg_neg]; rfl
    }
    map_add' := fun a b => ContinuousLinearMap.ext (ha a b)
    map_smul' := fun r a => ContinuousLinearMap.ext (fun b => hr a b r)
  }

def plane : Form := alternating (fun a b => a.1*b.2.1-a.2.1*b.1)
  (by intros; ring) (by intros; simp; ring) (by intros; simp; ring)

lemma plane_eq (a b : Event) : plane a b = a.1*b.2.1-a.2.1*b.1 := rfl

def electric (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) : TwoForm where
  F y := g y.1 • plane
  smooth := by
    refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
    exact (hg.comp contDiff_fst).mul contDiff_const
  skew y a b := by
    change g y.1 * plane a b = -(g y.1 * plane b a)
    rw [plane_eq,plane_eq]
    ring

lemma electric_eq {g : ℝ → ℝ} {hg : ContDiff ℝ 2 g} (y a b : Event) :
    (electric g hg).F y a b = g y.1 * (a.1*b.2.1-a.2.1*b.1) := rfl

lemma electric_d {g : ℝ → ℝ} {hg : ContDiff ℝ 2 g} (y a b c : Event) :
    (electric g hg).derivative y a b c = deriv g y.1 * a.1 * (b.1*c.2.1-b.2.1*c.1) := by
  rw [← TwoForm.component_diff]
  have hd := ((hg.differentiable (by norm_num) _).hasDerivAt.comp_hasFDerivAt
    y (hasFDerivAt_fst (𝕜 := ℝ) (p := y))).mul_const (b.1*c.2.1-b.2.1*c.1)
  simp_rw [electric_eq]
  simp only [Function.comp_def] at hd
  rw [hd.fderiv]
  simp
  ring

theorem electric_closed {g : ℝ → ℝ} {hg : ContDiff ℝ 2 g} (y : Event) :
    (electric g hg).ClosedAt y := by
  intro a b c _ _ _
  rw [TwoForm.exterior,electric_d,electric_d,electric_d]
  ring

def areaForm (x : V3) : Form := alternating (fun a b => triple x a.2.2 b.2.2)
  (fun a b => triple_swap23 _ _ _) (by intro a b c; rw [Prod.snd_add,Prod.snd_add,triple_add_mid])
  (fun a b r => triple_smul_mid r x a.2.2 b.2.2)

def magnetic (Q : ℝ) : TwoForm where
  F y := (-Q) • areaForm y.2.2
  smooth := by
    refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
    exact contDiff_const.mul (contDiff_dot (contDiff_snd.comp contDiff_snd) contDiff_const)
  skew y a b := by
    change -Q * triple y.2.2 a.2.2 b.2.2 = -(-Q * triple y.2.2 b.2.2 a.2.2)
    rw [triple_swap23,mul_neg]

lemma magnetic_eq (Q : ℝ) (y a b : Event) :
    (magnetic Q).F y a b = -Q * triple y.2.2 a.2.2 b.2.2 := rfl

lemma magnetic_d (Q : ℝ) (y a b c : Event) :
    (magnetic Q).derivative y a b c = -Q * triple a.2.2 b.2.2 c.2.2 := by
  let f : Event →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun d => -Q * triple d.2.2 b.2.2 c.2.2
    map_add' := by intro x z; rw [Prod.snd_add,Prod.snd_add,triple,add_dotProduct,mul_add]; rfl
    map_smul' := by
      intro r x
      change -Q * triple (r • x.2.2) b.2.2 c.2.2 = r * (-Q * triple x.2.2 b.2.2 c.2.2)
      rw [triple_smul_left,mul_left_comm]
  }
  rw [← TwoForm.component_diff]
  change fderiv ℝ f y a = f a
  rw [f.hasFDerivAt.fderiv]

theorem magnetic_closed (Q : ℝ) {y : Event} (hy : y.2.2 ∈ S2) :
    (magnetic Q).ClosedAt y := by
  intro a b c ha hb hc
  obtain ⟨u,v,h⟩ := CK.frame_at hy
  simp only [TwoForm.exterior,magnetic_d,h.triple_eq,
    show a.2.2 ⬝ᵥ y.2.2 = 0 from ha,show b.2.2 ⬝ᵥ y.2.2 = 0 from hb,
    show c.2.2 ⬝ᵥ y.2.2 = 0 from hc,mul_zero,zero_mul,sub_zero,add_zero]

end Charged
end Warped
end GaussianEnd

end NullPenrose.Uniformization.FG
end
