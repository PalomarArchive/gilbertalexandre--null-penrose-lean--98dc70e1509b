module

public import NullPenrose.Characteristic.MaxwellObservable

/-!
# Lorentz action on additional cut observables

For any continuous scalar carried by the cut, the cubed conformal
radius turns its sky representation into the density of a
four-vector. This includes the electromagnetic correction.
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

open NullPenrose.Theorem12Fit NullPenrose.ShearedComplete

structure Scalar (G : Geometry) where
  val : Sky G → V3 → ℝ
  continuous : ∀ S, Continuous (val S)
  transform : ∀ {A B : Sky G} {C : Conformal}, Relates A B C.f → ∀ x ∈ S2,
    val B x = val A (C.f x)

namespace Scalar

variable {G : Geometry} (a : Scalar G) (S : Sky G)

def density (x : V3) := S.R x ^ 3 * a.val S x

def polar (θ φ : ℝ) := a.density S (nVec θ φ)

def weighted (x : V3) : Four := a.density S x • cone x

def momentum : Four := (SkyMomentum.energy (a.polar S),WithLp.ofLp (SkyMomentum.dipole (a.polar S)))

lemma density_cont : Continuous (a.density S) :=
  (S.R_C5.continuous.pow 3).mul (a.continuous S)

lemma polar_cont : C2 (a.polar S) := (a.density_cont S).comp continuous_nVec

lemma weighted_cont : Continuous (a.weighted S) :=
  (a.density_cont S).smul (continuous_const.prodMk continuous_id)

lemma weighted_integrable :
    Integrable (fun ω : ℝ × ℝ => a.weighted S (nVec ω.1 ω.2)) skyProb := by
  have hc := (a.weighted_cont S).comp continuous_nVec
  obtain ⟨c,hc'⟩ := isCompact_skyDomain.exists_bound_of_continuousOn hc.continuousOn
  exact SphereGreenOperator.integrable_skyProb_of_bound hc.aestronglyMeasurable
    (C := c) fun ω hω => (mul_le_of_le_one_left (norm_nonneg _) (sin_le_one _)).trans (hc' ω hω)

theorem momentum_eq :
    a.momentum S =
      (1/2:ℝ) • ∫ ω : ℝ × ℝ, a.weighted S (nVec ω.1 ω.2) ∂skyProb := by
  have ht := (ContinuousLinearMap.fst ℝ ℝ V3).integral_comp_comm (a.weighted_integrable S)
  have hs := (ContinuousLinearMap.snd ℝ ℝ V3).integral_comp_comm (a.weighted_integrable S)
  have hd := ofLpL.integral_comp_comm (SkyMomentum.int_dipole (a.polar_cont S))
  apply Prod.ext
  · rw [Prod.smul_fst,smul_eq_mul,one_div,inv_mul_eq_div]
    change (∫ ω : ℝ × ℝ, a.polar S ω.1 ω.2 ∂skyProb) / 2 = _
    apply congrArg (fun t : ℝ => t / 2)
    refine Eq.trans ?_ ht
    apply integral_congr_ae
    refine Eventually.of_forall (fun ω => ?_)
    change a.polar S ω.1 ω.2 = (a.weighted S _).1
    rw [weighted,cone,polar,Prod.smul_fst,smul_eq_mul,mul_one]
  · rw [Prod.smul_snd]
    change ofLpL ((1/2:ℝ) • _) = _
    rw [map_smul]
    apply congrArg (fun v : V3 => (1/2:ℝ) • v)
    refine hd.symm.trans (Eq.trans ?_ hs)
    apply integral_congr_ae
    refine Eventually.of_forall (fun ω => ?_)
    change ofLpL (a.polar S ω.1 ω.2 • _) = (a.weighted S _).2
    rw [weighted,cone,polar,Prod.smul_snd,map_smul]
    rfl

lemma momentum_sq :
    normSq (a.momentum S) =
      SkyMomentum.energy (a.polar S) ^ 2 - ‖SkyMomentum.dipole (a.polar S)‖ ^ 2 := by
  rw [normSq,momentum]
  exact congrArg (_ - ·) (dot_ofLp _)

variable {A B : Sky G} {C : Conformal} (h : Relates A B C.f) {L : Lorentz}
    (hL : ∀ x ∈ S2, C.k x = (Boost.fac L.v L.t x)⁻¹ ∧ C.f x = L.O (Boost.act L.v L.t x))

include h hL

lemma transport {x : V3} (hx : x ∈ S2) :
    C.k x ^ 2 • a.weighted A (C.f x) = L.map (a.weighted B x) := by
  obtain ⟨hk,hf⟩ := hL x hx
  have he := L.cone_eq hx
  rw [← hf] at he
  rw [weighted,weighted,map_smul,he,density,density,a.transform h x hx,h.radius hx,
    hk,smul_smul,smul_smul]
  congr 1
  field_simp [(Boost.fac_pos L.v L.t x).ne']

theorem covariance : a.momentum A = L.map (a.momentum B) := by
  rw [a.momentum_eq A,a.momentum_eq B,map_smul,
    ← L.map.integral_comp_comm (a.weighted_integrable B),h.change (a.weighted_cont A)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun ω => a.transport h hL (nVec_dot_self ω.1 ω.2))

omit h hL in
theorem action (L : Lorentz) : a.momentum S = L.map (a.momentum (L.relabel S)) :=
  a.covariance (L.related S) (fun x _ => L.scale_eq x)

omit h hL in
theorem observed {v : V3} (hv : v ⬝ᵥ v = 1) (t : ℝ) :
    SkyMomentum.pair v t (a.polar S) =
      2 * SkyMomentum.energy (a.polar ((Lorentz.observer hv t).relabel S)) := by
  let K := Lorentz.observer hv t
  have he := K.inverse_time (a.momentum (K.relabel S))
  rw [← a.action] at he
  rw [SkyMomentum.pair_eq (a.polar_cont S) hv]
  congr 1
  rw [Lorentz.inverseTime] at he
  change cosh (-t) * SkyMomentum.energy (a.polar S) -
    sinh (-t) * (v ⬝ᵥ WithLp.ofLp (SkyMomentum.dipole (a.polar S))) = _ at he
  rw [cosh_neg,sinh_neg,neg_mul,sub_neg_eq_add] at he
  rw [← Schauder.dotE_eq_inner]
  exact he

omit h hL in
theorem invariant (B : Sky G) : normSq (a.momentum S) = normSq (a.momentum B) := by
  obtain ⟨M,hM⟩ := (Transition.change S B).classification
  rw [a.covariance (Transition.compatible S B) hM,M.invariant]

end Scalar

end Mobius

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
