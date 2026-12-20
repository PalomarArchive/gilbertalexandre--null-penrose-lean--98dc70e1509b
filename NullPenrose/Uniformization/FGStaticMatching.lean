module

public import NullPenrose.Uniformization.FGGaugeMatching
public import NullPenrose.Uniformization.FGStaticWitness

/-!
# The static exterior in the affine normal gauge

The boost is z/D at the last cut. With this choice the affine expansion
is 2/R. The induced metric, the normal connection and the transverse
expansion agree with the finite screen evolved from the initial data.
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



open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar

open NullPenrose.ShearedFit.Tensor
open Screen (Base)
open NullPenrose.ShearedFit (radial)

namespace Static

open LastCut

variable {a R : ℝ} (ha : 0 < a) (hR : a < R) (ν : ℝ)

lemma Strip.affine_zero (x : V3) : affineConnection (Strip.metric ha hR) 0 x = 0 := by
  have ht (A : Endo) : Screen.trans A 0 = 0 := by ext i; simp [Screen.trans]
  simp [affineConnection, show (Strip.metric ha hR).T = fun _ => R-a from rfl,
    tgrad_const, ShearedFit.Tensor.dual, ht, tproj]

lemma Strip.raw_pressure (θ φ : ℝ) :
    (Strip.metric ha hR).rawPg 0 (Strip.pressure ha hR ν) θ φ =
    -(1 - 2 * mν ν a / R + ν * R^2) / R := by
  have hs := (Strip.metric ha hR).graph_pressure 0 0 (Strip.pressure ha hR ν) contDiff_const
    continuous_const (Strip.pressure_cont ha hR ν) (Strip.dominant ha hR)
    (Strip.pressure_nonneg ha hR ν) _ ν ((Strip.metric ha hR).intrinsicGauss_eq _)
    (Strip.cross ha hR ν) θ φ
  exact hs.symm.trans (Strip.graph_pressure ha hR ν θ φ)

variable {L : ℝ} (hL : 0 < L) (U : Solution (parameter L a))

def affineBoost (z : ℝ) : Scalar := fun _ => z / U.D z

lemma boost_positive : ∀ᶠ z in 𝓝[>] 0, ∀ p, 0 < affineBoost U z p := by
  filter_upwards [self_mem_nhdsWithin,U.valid.filter_mono nhdsWithin_le_nhds] with z hz hv _
  exact div_pos hz hv.2.1

lemma boost_normalized : ∀ᶠ z in 𝓝[>] 0, ∀ x : Sph,
    affineBoost U z (cut z x) * (U.data hL).theta (cut z x) = 2 / endpoint U z := by
  filter_upwards [U.theta_eq hL,endpoint_eq hL U,U.valid.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z ht he hv hz x
  rw [ht,he,Solution.radius,affineBoost]
  have hq := hv.1
  have hd := hv.2.1
  change 0 < z at hz
  field_simp

theorem matching_affine : ∀ᶠ z in 𝓝[>] 0, ∀ C : (U.atlas hL).Coordinates z,
    Matching C (strip ha U z) 0 (pressure ha hL U z) (affineBoost U z) := by
  have H := eventually_collar.mp ((Data.expansion_scale (U.null hL)).and
    ((U.data hL).mean_null.and (Data.normalForm_scale (U.null hL))))
  filter_upwards [H,boost_positive U,boost_normalized hL U,endpoint_eq hL U,
    U.pressure_eq hL] with z h hp ht he hu C
  have hd (x : Sph) : DifferentiableAt ℝ (affineBoost U z) (cut z x) :=
    differentiableAt_const _
  have hb (x : Sph) := (h x).1 (affineBoost U z) (hd x) (hp _)
  refine ⟨fun x => ⟨hd x,hp _⟩,?_,?_,?_,?_⟩
  · intro x u v h₁ h₂
    dsimp only
    rw [C.metric x u v h₁ h₂,terminal_pair _ _ _ _ (chart_tangent C x u h₁)
      (chart_tangent C x v h₂),U.atlas_radius,← he]
    rfl
  · intro x
    exact (hb x).1.trans (ht x)
  · intro θ φ
    let x := skyPt (θ,φ)
    rw [strip,pressure,Strip.raw_pressure,U.atlas_point,(hb x).2]
    have hq : -(1 - 2 * mν (U.data hL).nu a / endpoint U z +
        (U.data hL).nu * (endpoint U z)^2) / endpoint U z =
        U.radius L z * ((U.data hL).theta (cut z x) *
        (U.data hL).mean (U.data hL).inward (cut z x) / 2) := by
      rw [← (h x).2.1.1,hu,he,potential_mass hL]
      rfl
    rw [hq]
    have ha' := ht x
    have hs := hp (cut z x)
    have hr := ha.trans (endpoint_gt ha U z)
    rw [eq_div_iff hr.ne'] at ha'
    rw [← he]
    field_simp
    linear_combination (U.data hL).mean (U.data hL).inward (cut z x) * ha'
  · intro x v hv
    rw [(h x).2.2 _ (hd x) (hp _) _ hv,strip,Strip.affine_zero,U.w_zero]
    unfold affineBoost
    simp

theorem matched_strips : ∀ᶠ z in 𝓝[>] 0, StripMatch (U.atlas hL) z a (strip ha U z) 0 0 0 := by
  filter_upwards [matching_affine ha hL U,U.classical hL] with z hm hc
  obtain ⟨C⟩ := hc
  exact ⟨contDiff_const,continuous_const,continuous_const,Strip.dominant _ _,
    fun _ _ => le_rfl,Strip.area _ _,C,affineBoost U z,hm C⟩

end Static

end NullPenrose.Uniformization.FG
end
