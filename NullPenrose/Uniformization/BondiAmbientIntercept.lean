module

public import NullPenrose.Uniformization.BondiReadings
public import NullPenrose.Uniformization.BondiFalloffPressure
public import NullPenrose.ShearedComplete.ExteriorPotential

/-!
# Smooth intercepts and horizon potentials

The ambient dyad of the asymptotic optical coframe is the sum of
the affine delay and half the rotated leading angular shear.  This
avoids differentiating the angle-dependent diagonalizing frame.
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

open Luminosity NullPenrose.Potential.Schauder

variable {X : Luminosity.Fields} {p : Ex} {a : ℝ}
  (C : Cut) (O : Observer) (Y : Smooth.Orders X) (h : X.Solves p a) (d : SkyFamily.Differentiated X)
  (ha : ∀ x : Sph, a < C.radius (pt x)) {θ : Voltage} (Z : Test θ) (ω : RN.Angle)

open NullPenrose.NonzeroImpactAndBalance NullPenrose.GeneralCoframeReduction

namespace Boosted

open NullPenrose.ShearedComplete Boost

variable {k : WithTop ℕ∞}

lemma fac_smooth (v : V3) (t : ℝ) (hk : k ≤ (⊤ : ℕ∞)) : ContDiff ℝ k (fac v t) := by
  have h : ContDiff ℝ k (fun t : ℝ => smoothTransition (4 * t - 1)) :=
    ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le hk).comp (by fun_prop)
  have hf : ContDiff ℝ k Fid :=
    (contDiff_id.mul h).add ((contDiff_const.sub h).div_const 4)
  exact (hf.comp (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
    (contDiff_dot contDiff_const contDiff_id))))).div_const _

lemma act_smooth (v : V3) (t : ℝ) (hk : k ≤ (⊤ : ℕ∞)) : ContDiff ℝ k (act v t) :=
  ((fac_smooth v t hk).inv (fun x => (fac_pos v t x).ne')).smul
    (contDiff_id.add (((contDiff_const.mul
      (contDiff_dot contDiff_const contDiff_id)).add contDiff_const).smul contDiff_const))

lemma lift_smooth (v : V3) (t : ℝ) (hk : k ≤ (⊤ : ℕ∞)) : ContDiff ℝ k (Lift.U v t) := by
  apply contDiff_clm_apply_iff.mpr
  intro a
  simp only [Lift.apply, Lift.correction]
  have haa := act_smooth v t hk
  have hdr : ContDiff ℝ k (fun x : V3 => x ⬝ᵥ a) := contDiff_dot contDiff_id contDiff_const
  fun_prop

end Boosted

def affineIntercept (y : V3) :=
  let x := O.x y
  delay O (SkyFamily.affine C O Y h d) y • ContinuousLinearMap.id ℝ V3 +
    O.f x • (O.U x).comp (((1/2:ℝ) • (Y.expansion h).H x).comp (dual (O.U x)))

lemma affineIntercept_block :
    block (axes ω) (affineIntercept C O Y h d (RN.sky ω)) =
      ((data C O Y h d ha).X ω).intercept := by
  change block (axes ω) (_ + O.f (pt (sourceAt O ω)) •
    (O.U (pt (sourceAt O ω))).comp (((1/2:ℝ) • (Y.expansion h).H (pt (sourceAt O ω))).comp
      (dual (O.U (pt (sourceAt O ω)))))) = ofPM (delay O (SkyFamily.affine C O Y h d)
        (RN.sky ω) : ℂ) (interceptShear O ω (Y.expansion h))
  rw [block_add,block_smul,block_identity (axes_frame ω),block_smul,block_lift]
  refine (ofPM_decompose _).symm.trans ?_
  rw [plus_add,plus_smul,plus_smul,plus_one,
    plus_tracefree _ _ _ ((rays_of_fields C O Y h d ha).endMetric (sourceAt O ω)),
    mul_one,mul_zero,add_zero,minus_add,minus_smul,minus_smul,minus_identity,
    mul_zero,zero_add]
  rfl

theorem ambientIntercept {k : ℕ∞}
    (hD : ContDiff ℝ k (SkyFamily.affine C O Y h d).intercept)
    (hY : ContDiff ℝ k (Y.expansion h).H) :
    Exterior.AmbientIntercept (data C O Y h d ha).toComplete k := by
  refine ⟨affineIntercept C O Y h d,?_,affineIntercept_block C O Y h d ha⟩
  have hk : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  have hU : ContDiff ℝ k O.U := Boosted.lift_smooth _ _ hk
  have hx : ContDiff ℝ k O.x := Boosted.act_smooth _ _ hk
  have hf : ContDiff ℝ k O.f := Boosted.fac_smooth _ _ hk
  have hF : ContDiff ℝ k (affineIntercept C O Y h d) :=
    ((hD.comp hx).smul contDiff_const).add ((hf.comp hx).smul
      ((hU.comp hx).clm_comp (((contDiff_const (c := (1/2 : ℝ))).smul (hY.comp hx)).clm_comp
        (smooth_dual (hU.comp hx)))))
  exact fun _ _ => hF.contDiffAt

theorem ambientIntercept_two (hY : ContDiff ℝ 2 (Y.expansion h).H) :
    Exterior.AmbientIntercept (data C O Y h d ha).toComplete 2 :=
  ambientIntercept C O Y h d ha (SkyFamily.affine C O Y h d).intercept_smooth hY

theorem falloff_intercept (P : Falloff X) :
    Exterior.AmbientIntercept (data C O (P.orders h) h P.differentiated ha).toComplete 2 :=
  ambientIntercept_two C O _ h P.differentiated ha (P.regular.of_le (by norm_num))

theorem compact_intercept (P : Compact.Profiles X) :
    Exterior.AmbientIntercept (data C O (P.orders h) h P.differentiated ha).toComplete 2 :=
  ambientIntercept_two C O _ h P.differentiated ha (P.deviation.leading_smooth.of_le (by simp))

/-- Two additional potential derivatives follow from finite
differentiated falloff, with no regularity assumption on test angles. -/
theorem regular_horizon (P : Falloff X)
    (hr : Exterior.Realized (data C O (P.orders h) h P.differentiated ha).toComplete Z) :
    ContDiff ℝ 3 (Exterior.radialExt Z.b) ∧ ∃ ψ, ContDiff ℝ 4 ψ ∧ Exterior.Generates Z ψ := by
  have hI := falloff_intercept C O h ha P
  obtain ⟨ψ,hψ,hb⟩ := hr.potential_of_intercept (k := 2) hI
  exact ⟨hr.impact (k := 2) hI,ψ,hψ,hψ.of_le (by norm_num),hb⟩

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
