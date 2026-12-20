module

public import NullPenrose.Uniformization.BondiAmbientIntercept

/-!
# All-order smoothness of the Bondi horizon potential

Only the leading shear, the initial graph and the conormal orders
of the angular metric and the outgoing source enter the bootstrap.
No expansion in successive inverse powers is required.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder Ambient
open scoped ContDiff

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x)) {θ : Voltage} (Z : Test θ)

structure Conormal (X : Luminosity.Fields) : Prop where
  metric : ∀ i j k, ScaledOrder 1 k (SkyFamily.perturb X i j)
  outgoing : ∀ k, ScaledOrder 4 k X.j.val

namespace Conormal

variable (hc : Conormal X)
include hc

lemma derivative (i j : Idx) (k : ℕ) : ScaledOrder 2 k (X.g.dot i j).val := by
  have he : (X.g.dot i j).val = fun z => fderiv ℝ (SkyFamily.perturb X i j) z (1,0) := by
    funext z
    have hd : HasDerivAt (fun r => SkyFamily.perturb X i j (r,z.2))
        ((X.g.dot i j).val z) z.1 :=
      (Sobolev.slice_hasDeriv (X.g i j).smooth z.1 z.2).sub_const (sphere i j z.2)
    have hr : ContDiff ℝ ∞ (SkyFamily.perturb X i j) :=
      (X.g i j).smooth.sub ((show ContDiff ℝ ∞ (sphere i j) by unfold sphere;fun_prop).comp
        contDiff_snd)
    exact hd.unique (Sobolev.slice_hasDeriv hr z.1 z.2)
  rw [he]
  exact (hc.metric i j (k+1)).radial_derivative

theorem nonaffinity (k : ℕ) : ScaledOrder 3 k (Function.uncurry X.kappa) := by
  have hm (i j : Idx) := (hc.metric i j k).weaken (Nat.zero_le _)
  have hi (i j : Idx) : ScaledOrder 0 k
      (fun z => Ambient.inverse (X.g.atRadius z.1 - sphere) i j z.2) := by
    have hs : ScaledOrder 0 k (fun z => sphere i j z.2) :=
      ScaledOrder.fixed (by unfold sphere;fun_prop)
    exact (ScaledOrder.const (if i = j then (1:ℝ) else 0)).add
      (((ScaledOrder.sum Finset.univ (fun i => hm i i)).mul hs).sub (hm i j))
  have hs (i j : Idx) : ScaledOrder 2 k (fun z =>
      Ambient.raise (X.g.atRadius z.1-sphere) (X.g.dot.atRadius z.1) i j z.2 / 2) := by
    simp only [div_eq_mul_inv]
    exact (ScaledOrder.sum Finset.univ fun b => (hi b i).mul
      (hc.derivative j b k)).mul (ScaledOrder.const ((2:ℝ)⁻¹))
  let f := fun z : Base3 => traceSq (X.g.atRadius z.1) (X.g.dot.atRadius z.1) z.2 +
    2 * X.j.val z
  have hf : ScaledOrder 4 k f :=
    (ScaledOrder.sum Finset.univ fun i => ScaledOrder.sum Finset.univ fun j =>
      (hs i j).mul (hs j i)).add ((ScaledOrder.const 2).mul (hc.outgoing _))
  have he : Function.uncurry X.kappa = fun z : Base3 => z.1 • ((2:ℝ)⁻¹ * f z) := by
    funext z
    rw [Function.uncurry,Fields.kappa,smul_eq_mul,div_eq_mul_inv,mul_assoc]
    rfl
  rw [he]
  exact ((ScaledOrder.const ((2:ℝ)⁻¹)).mul hf).radius

theorem remaining : ContDiff ℝ ∞ (SkyFamily.affine C O Y h d).remaining := by
  apply contDiff_infty.mpr
  intro k
  have hr := (((hc.nonaffinity k).divided O).integrate (by decide : 0 < 2)).delta
  exact (hr.integrate (by decide : 0 < 1)).smooth

theorem intercept (hC : ContDiff ℝ ∞ C.radius) :
    ContDiff ℝ ∞ (SkyFamily.affine C O Y h d).intercept := by
  have ho : ContDiff ℝ ∞ (SkyFamily.affine C O Y h d).origin :=
    (Boosted.fac_smooth _ _ le_rfl).mul hC
  exact ho.add ((hc.remaining C O Y h d).comp (ho.prodMk contDiff_id))

theorem horizon (hC : ContDiff ℝ ∞ C.radius) (hY : ContDiff ℝ ∞ Y.H)
    (hr : Exterior.Realized (data C O Y h d ha).toComplete Z) :
    ContDiff ℝ ∞ (Exterior.radialExt Z.b) ∧ ∃ ψ, ContDiff ℝ ∞ ψ ∧ Exterior.Generates Z ψ := by
  have hI := ambientIntercept C O Y h d ha (k := ⊤) (hc.intercept C O Y h d hC) hY
  exact ⟨hr.impact_smooth hI,hr.potential_smooth hI⟩

end Conormal

theorem compact_horizon (P : Compact.Profiles X) (hC : ContDiff ℝ ∞ C.radius)
    (hr : Exterior.Realized (data C O (P.orders h) h P.differentiated ha).toComplete Z) :
    ContDiff ℝ ∞ (Exterior.radialExt Z.b) ∧ ∃ ψ, ContDiff ℝ ∞ ψ ∧ Exterior.Generates Z ψ := by
  have hc : Conormal X := ⟨fun i j => (P.metric i j).scaled,P.outgoing.scaled⟩
  exact hc.horizon C O _ h _ ha Z hC P.deviation.leading_smooth hr

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
