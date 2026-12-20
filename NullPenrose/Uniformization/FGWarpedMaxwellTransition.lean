module

public import NullPenrose.Uniformization.FGWarpedCoulomb

/-!
# Maxwell fields in the compactified radial chart

Pull back the electric wedge by the same change of coordinates that
identifies the two metrics. Its Jacobian cancels the inverse square of
the area radius. The spherical magnetic form is unchanged, so both forms
extend smoothly to the conformal boundary.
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

open Static
variable {P : Mass} (Q : ℝ) {U : Solution P.γ P.β} {z : ℝ} (T : P.Transition U z)

lemma wedge (h : P.Exterior U z) (x : V3) (a b : Event) :
    let y := (z,U.time z,x)
    let A := T.chart.D y a
    let B := T.chart.D y b
    A.1*B.2.1 - A.2.1*B.1 =
      P.L^2*U.D z/z^2*(a.1*b.2.1-a.2.1*b.1) := by
  let y : Cyl := (z,U.time z,x)
  let A := T.chart.D y a
  let B := T.chart.D y b
  have ha := congrArg Prod.fst (T.derivatives (y := y) h T.equation a)
  have hb := congrArg Prod.fst (T.derivatives (y := y) h T.equation b)
  rw [P.forward_d] at ha hb
  have hy : base (T.chart.f y) = (U.radius P.L z-P.a,0) := T.center
  rw [hy] at ha hb
  change A.1 * B.2.1 - A.2.1 * B.1 = _
  let c := P.potential (P.a + (U.radius P.L z-P.a))/2
  have he : A.1 - c*A.2.1 = -P.L*U.D z/z^2*a.1 := by
    simp only [zero_mul,zero_div,sub_zero,one_mul] at ha
    exact ha
  have hf : B.1 - c*B.2.1 = -P.L*U.D z/z^2*b.1 := by
    simp only [zero_mul,zero_div,sub_zero,one_mul] at hb
    exact hb
  rw [sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp hf]
  rw [show A.2.1 = P.L*((U.D z)⁻¹*a.1-a.2.1) from T.du (y := y) h T.equation a,
      show B.2.1 = P.L*((U.D z)⁻¹*b.1-b.2.1) from T.du (y := y) h T.equation b]
  ring

def compactField (Q : ℝ) (U : Solution P.γ P.β) (y : Cyl) : Form :=
  (Q * U.D y.1 / (U.q y.1)^2) • plane

lemma compactField_smooth (U : Solution P.γ P.β) (x : V3) :
    ContDiffAt ℝ ∞ (compactField (P := P) Q U) (0,0,x) := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => t • plane) := by
    refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
    exact contDiff_id.mul contDiff_const
  have hd : ContDiffAt ℝ ∞ (fun z => Q * U.D z / (U.q z)^2) 0 :=
    (contDiffAt_const.mul U.D_smooth).div (U.smooth.pow 2) (by simp [U.q₀])
  exact hc.contDiffAt.comp ((0,0,x) : Cyl) (hd.comp ((0,0,x) : Cyl) contDiffAt_fst)

lemma electric_at_cut (h : P.Exterior U z) (x : V3) (a b : Event) :
    let y := (z,U.time z,x)
    (field P Q).F (T.chart.f y) (T.chart.D y a) (T.chart.D y b) =
      compactField (P := P) Q U y a b := by
  let y : Cyl := (z,U.time z,x)
  have hz := h.positive
  have hr := sub_pos.mpr h.outside
  have hy : T.chart.f y = atH (U.radius P.L z-P.a,x) := (T.on_sheet h x).self_of_nhds
  dsimp only
  rw [hy,field_eq _ _ _ hr.le,add_sub_cancel,wedge T h x a b]
  change Q / (U.radius P.L z)^2 * _ =
    Q * U.D z / (U.q z)^2 * (a.1*b.2.1 - a.2.1*b.1)
  have hL := P.length
  rw [Solution.radius]
  field_simp

lemma magnetic_smooth (y : Event) : ContDiffAt ℝ ∞ (magnetic Q).F y := by
  suffices ContDiff ℝ ∞ (magnetic Q).F from this.contDiffAt
  refine contDiff_clm_apply_iff.mpr fun a => contDiff_clm_apply_iff.mpr fun b => ?_
  exact contDiff_const.mul (contDiff_dot (contDiff_snd.comp contDiff_snd) contDiff_const)

lemma magnetic_at_cut (x : V3) (a b : Event) :
    let y := (z,U.time z,x)
    (magnetic Q).F (T.chart.f y) (T.chart.D y a) (T.chart.D y b) =
      (magnetic Q).F y a b := by
  dsimp only
  rw [magnetic_eq,magnetic_eq,(T.differential _ a).2,(T.differential _ b).2]
  rfl

variable {X : ℝ → Cyl → Event}
  (hX : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ R : P.Transition U t, X t = R.chart.f)

def compact_electric : Compactification (U.data P.length) (field P Q) X where
  F := compactField (P := P) Q U
  smooth x := compactField_smooth (P := P) Q U _
  match_cut := by
    filter_upwards [hX,P.exterior_fg U] with t ht he x
    obtain ⟨R,hR⟩ := ht
    rw [hR]
    exact fun a b _ _ => electric_at_cut Q R he (pt x) a b

def compact_magnetic : Compactification (U.data P.length) (magnetic Q) X where
  F := (magnetic Q).F
  smooth x := magnetic_smooth Q _
  match_cut := by
    filter_upwards [hX] with t ht x
    obtain ⟨R,hR⟩ := ht
    rw [hR]
    exact fun a b _ _ => magnetic_at_cut Q R (pt x) a b

end Charged
end Warped
end GaussianEnd

end NullPenrose.Uniformization.FG
end
