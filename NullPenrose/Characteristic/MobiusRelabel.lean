module

public import NullPenrose.Characteristic.MobiusCovariance

/-!
# Realizing every Lorentz frame on a given sky

Each boost and spatial orthogonal map produces another admissible
parametrization of the same cut. The inverse transformation then
relates all four measured components in the two parametrizations.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Affine

namespace Mobius

namespace Lorentz

variable (L : Lorentz)

lemma inj : Injective L.O := by
  intro u v h
  apply ext_dot
  intro w
  rw [← L.ortho u w,← L.ortho v w,h]

lemma bij : BijOn L.O S2 S2 := by
  refine ⟨fun x hx => (L.ortho x x).trans hx,L.inj.injOn,?_⟩
  intro x hx
  have hs : Surjective L.O :=
    LinearMap.surjective_of_injective (f := L.O.toLinearMap) L.inj
  obtain ⟨u,rfl⟩ := hs x
  exact ⟨u,(L.ortho u u).symm.trans hx,rfl⟩

def rotation : Conformal where
  f := L.O
  k _ := 1
  smooth := L.O.contDiff
  scale := contDiff_const
  pos _ := one_pos
  maps := L.bij.mapsTo
  law x _ a b _ _ := by rw [L.O.hasFDerivAt.fderiv,L.ortho,one_pow,one_mul]

def sky := L.rotation.compose (boost L.unit L.t)

lemma sky_bij : BijOn L.sky.f S2 S2 := by
  apply L.bij.comp
  refine ⟨(boost L.unit L.t).maps,?_,?_⟩
  · intro x hx y hy he
    change Boost.act _ _ x = Boost.act _ _ y at he
    rw [← Boost.act_inverse L.unit L.t hx,he,Boost.act_inverse L.unit L.t hy]
  · intro x hx
    have hh := Boost.act_inverse L.unit (-L.t) hx
    rw [neg_neg] at hh
    exact ⟨Boost.act L.v (-L.t) x,Boost.act_unit L.unit (-L.t) hx,hh⟩

lemma scale_eq (x : V3) :
    L.sky.k x = (Boost.fac L.v L.t x)⁻¹ ∧ L.sky.f x = L.O (Boost.act L.v L.t x) :=
  ⟨one_mul _,rfl⟩

def relabel {G : Geometry} (S : Sky G) : Sky G where
  φ := S.φ ∘ L.sky.f
  smooth := S.smooth.comp L.sky.smooth
  bij := S.bij.comp L.sky_bij
  conformal x hx := by
    obtain ⟨r,hr,he⟩ := S.conformal _ (L.sky.maps hx)
    refine ⟨r * L.sky.k x,mul_pos hr (L.sky.pos _),?_⟩
    intro u v hu hv
    have ht {a : V3} (ha : a ⬝ᵥ x = 0) :=
      map_tangent (L.sky.smooth.of_le (by norm_num)) L.sky.maps hx ha
    rw [fderiv_comp _ (S.smooth.differentiable (by norm_num) _)
      (L.sky.smooth.differentiable (by norm_num) _),
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      Function.comp_apply,he _ _ (ht hu) (ht hv),L.sky.law _ hx _ _ hu hv,mul_pow,mul_assoc]

lemma related {G : Geometry} (S : Sky G) : Relates S (L.relabel S) L.sky.f :=
  ⟨L.sky.smooth,L.sky.maps,fun _ _ => rfl⟩

theorem action {G : Geometry} (S : Sky G) (τ ν : ℝ) :
    S.momentum τ ν = L.map ((L.relabel S).momentum τ ν) :=
  (L.related S).momentum (fun x _ => L.scale_eq x) τ ν

def inverseTime (p : Four) := cosh L.t * p.1 - sinh L.t * (L.O L.v ⬝ᵥ p.2)

theorem inverse_time (p : Four) : L.inverseTime (L.map p) = p.1 := by
  simp only [inverseTime,L.apply,time,space,L.ortho,dotProduct_add,dotProduct_smul,
    smul_eq_mul,L.unit]
  linear_combination p.1 * cosh_sq_sub_sinh_sq L.t

def observer {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) : Lorentz where
  O := ContinuousLinearMap.id ℝ V3
  ortho _ _ := rfl
  v := v
  unit := hv
  t := -t

theorem observed {G : Geometry} (S : Sky G) {v : V3} (hv : v ⬝ᵥ v = 1) (t τ ν : ℝ) :
    SkyMomentum.pair v t (S.aspect τ ν) =
      2 * SkyMomentum.energy (((observer hv t).relabel S).aspect τ ν) := by
  let H := observer hv t
  have he := H.inverse_time ((H.relabel S).momentum τ ν)
  rw [← H.action] at he
  rw [SkyMomentum.pair_eq (S.aspect_cont _ _) hv]
  congr 1
  rw [inverseTime] at he
  change cosh (-t) * SkyMomentum.energy (S.aspect τ ν) -
    sinh (-t) * (v ⬝ᵥ WithLp.ofLp (SkyMomentum.dipole (S.aspect τ ν))) = _ at he
  rw [cosh_neg,sinh_neg,neg_mul,sub_neg_eq_add] at he
  rw [← Schauder.dotE_eq_inner]
  exact he

end Lorentz

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
