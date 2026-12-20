module

public import NullPenrose.Uniformization.FGGaussianGraph

/-!
# Six derivatives of the terminal labeling

Use a higher-order aligned uniformization and a higher-order flow of
the null generators. The limiting observer acts by the smooth positive
factor on the sphere. Its off-sphere extension is chosen with a radial
cutoff so it does not lose differentiability.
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


namespace SmoothSky

open NullPenrose.Potential.Schauder NullPenrose.Uniformization.Sky
open NullPenrose.Uniformization.Angular

variable {A : Data} {B : A.Atlas} {z : ℝ}

structure Coordinates (B : A.Atlas) (z : ℝ) extends B.Coordinates z where
  forward : ∀ x : Sph, ContDiffAt ℝ 6 F (pt x)
  backward : ContDiff ℝ 6 G

theorem charts (hn : A.IsNull) :
    ∃ B : A.Atlas, B.AlignedJets ∧ ∀ᶠ z in 𝓝[>] (0:ℝ), Nonempty (Coordinates B z) := by
  obtain ⟨Q,hQ,he⟩ := Data.compact_expansion hn
  obtain ⟨C,hC,scale,angle,h⟩ :=
    AdS.aligned_fg_order 5 A.compact (wallEnd Q) (smooth_wallEnd_infty hQ)
      (he.mono fun t ht => ⟨A.compact_radial t,A.compact_symm t,ht⟩)
  let B : A.Atlas :=
    ⟨scale,angle,C,hC,h.mono fun _ ht => ⟨ht.1,ht.2.1,AdS.ConformalAt.basic ht.2.2.2.2⟩⟩
  refine ⟨B,⟨C,h.mono (fun _ ht i => Classic.lower (ht.2.2.2.1 i) (by norm_num))⟩,?_⟩
  filter_upwards [h,Data.regularCut hn,A.physical_compact] with t ht hr hg
  obtain ⟨F,hF,hφ,hq⟩ := ht.2.2.2.2
  obtain ⟨φ,G,hG,h₁,h₂⟩ := hF.inverse
  have hid : φ = angle t := by
    ext x i
    exact congrFun ((h₁ x).trans (hφ x).symm) i
  subst φ
  have hF₃ : PositiveDiffeo F (3:ℕ) :=
    ⟨fun x => (hF.smooth x).of_le (by norm_num),hF.positive,
      angle t,G,hG.of_le (by norm_num),h₁,h₂⟩
  refine ⟨⟨⟨hr,F,G,hF₃,hG.of_le (by norm_num),fun x => (hφ x).symm,fun y => (h₂ y).symm,?_⟩,
    fun x => by simpa using hF.smooth x,by simpa using hG⟩⟩
  intro x u v hu hv
  rw [hg x u v hu hv,hq x u v hu hv,Data.Atlas.radius,div_pow,mul_pow]
  change _ = A.L ^ 2 * (scale t (angle t x)) ^ 2 / t ^ 2 * _
  ring

def restrict (G : A.GeneratorFlow 5) : A.GeneratorFlow 1 :=
  ⟨G.field,G.regular.of_le (by norm_num),G.tangent,G.near,G.wall_eq,
    G.flow.map,G.flow.regular.of_le (by norm_num),G.flow.zero,G.flow.solve⟩

def boost (O : Observer) (p : V3) : V3 :=
  taper p • ((Boost.raw O.v O.t (CK.radial p))⁻¹ • Boost.num O.v O.t (CK.radial p))

lemma boost_eq (O : Observer) (x : Sph) : boost O (pt x) = O.y (pt x) := by
  rw [boost,taper_pt,one_smul,radial_pt,Observer.y,Boost.act,Boost.fac_eq O.unit O.t (pt_dot_self x)]

lemma boost_smooth (O : Observer) : ContDiff ℝ 6 (boost O) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  by_cases hp : p ∈ shell
  · have hr : ContDiffAt ℝ 6 CK.radial p :=
      (ofLpL.contDiff.contDiffAt.comp _ ((contDiffAt_nrmE (shell_ne hp)).comp _
        lift.contDiff.contDiffAt)).congr_of_eventuallyEq (radial_near (shell_ne hp))
    have hn : Boost.raw O.v O.t (CK.radial p) ≠ 0 := by
      change Boost.raw O.v O.t (pt (pole p)) ≠ 0
      rw [← Boost.fac_eq O.unit O.t (pt_dot_self (pole p))]
      exact (Boost.fac_pos _ _ _).ne'
    have hraw : ContDiff ℝ 6 (Boost.raw O.v O.t) :=
      contDiff_const.add (contDiff_const.mul (contDiff_dot contDiff_const contDiff_id))
    have hnum : ContDiff ℝ 6 (Boost.num O.v O.t) :=
      contDiff_id.add (((contDiff_const.mul (contDiff_dot contDiff_const contDiff_id)).add
        contDiff_const).smul contDiff_const)
    exact (taper_smooth 6).contDiffAt.smul
      (((hraw.contDiffAt.comp p hr).inv hn).smul (hnum.contDiffAt.comp p hr))
  · apply (contDiffAt_const (c := (0:V3))).congr_of_eventuallyEq
    filter_upwards [taper_off hp] with q hq
    rw [boost,hq,zero_smul]

variable (C : Coordinates B z) (O : Observer) (G : A.GeneratorFlow 5)

def labels (x : V3) : V3 := boost O (G.toWall (z,C.G x))

lemma labels_C6 : ContDiff ℝ 6 (labels C O G) := by
  have h : ContDiff ℝ 6 G.toWall := by simpa using G.to_regular
  exact (boost_smooth O).comp (h.comp (contDiff_const.prodMk C.backward))

def sky := LastCut.backToSky C.toCoordinates O (restrict G)

lemma labels_eq (x : Sph) : labels C O G (pt x) = pt ((sky C O G).φ x) := by
  rw [labels,C.inv]
  exact boost_eq O (((restrict G).backward z).φ ((B.angle z).symm x))

lemma of_sphere {x : V3} (hx : x ∈ S2) : ∃ p : Sph, pt p = x := by
  obtain ⟨θ,φ,he⟩ := exists_nVec_eq hx
  exact ⟨skyPt (θ,φ),he⟩

lemma labels_bij : BijOn (labels C O G) S2 S2 := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := of_sphere hx
    rw [labels_eq]
    exact pt_dot_self _
  · intro x hx y hy h
    obtain ⟨u,rfl⟩ := of_sphere hx
    obtain ⟨v,rfl⟩ := of_sphere hy
    rw [labels_eq,labels_eq] at h
    apply congrArg pt
    apply (sky C O G).φ.injective
    ext i
    exact congrFun h i
  · intro x hx
    obtain ⟨u,rfl⟩ := of_sphere hx
    refine ⟨pt ((sky C O G).φ.symm u),pt_dot_self _,?_⟩
    rw [labels_eq,Homeomorph.apply_symm_apply]

lemma labels_deriv (x : Sph) (u : V3) (hu : u ⬝ᵥ pt x = 0) :
    fderiv ℝ (labels C O G) (pt x) u = fderiv ℝ (sky C O G).F (pt x) u :=
  derivative_on_sphere ((labels_C6 C O G).differentiable (by norm_num) _)
    ((sky C O G).diff x) (fun y => (labels_eq C O G y).trans ((sky C O G).f_eq y).symm)
    ((dotProduct_comm _ _).trans hu)

end SmoothSky
end GaussianEnd

end NullPenrose.Uniformization.FG
end
