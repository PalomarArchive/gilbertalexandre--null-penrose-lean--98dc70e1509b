module

public import NullPenrose.Uniformization.FGMatchedBoundary
public import NullPenrose.Uniformization.FGStaticIntrinsic

/-!
# Matched equality for Schwarzschild–AdS

The static metric and its outgoing null hypersurface realize the complete
comparison in one fixed set of generator labels. The metric, first
variations, normal connection and common-sheet fields are exhibited for
every positive horizon radius and AdS length.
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


open Rest AngularFlow LastCut

def fixedSheet {a : ℝ} (ha : 0 < a) : Sheet where
  q _ := roundQ a
  regular := by
    change Continuous (fun p : Sph × ℝ => (p.2+a)^2 • ContinuousLinearMap.id ℝ V3)
    fun_prop
  initial x := by
    refine (((hasDerivAt_id' (0:ℝ)).add_const a).differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (neg_lt_zero.mpr ha)] with t ht
    exact roundQ_radius a t (by linarith) x
  w _ := 0
  p _ := 0
  e _ _ := 0
  w_cont := continuous_const
  p_cont := continuous_const
  e_cont := continuous_const
  tangent _ := zero_dotProduct _

variable {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (U : Solution (parameter L a)) (O : Observer)

lemma fixed_area : (fixedSheet ha).horizon = a := by
  have he (x : Sph) : (fixedSheet ha).radius x 0 = a := by
    change Geometry.radius x (roundQ a 0) = a
    rw [roundQ_radius a _ (by positivity),zero_add]
  simp [Sheet.horizon,he,Real.sqrt_sq ha.le]

lemma back_identity {z : ℝ} (C : (U.atlas hL).Coordinates z) (ht : O.t = 0) (x : Sph) :
    (backToSky C O (radialFlow hL U)).φ x = Diffeo.identity.φ x := by
  apply sph_ext
  change O.y (pt x) = pt x
  rw [Observer.y,ht,Boost.act_zero O.unit (pt_dot_self x)]

def identification {z : ℝ} (C : (U.atlas hL).Coordinates z) (ht : O.t = 0) :
    Rest.Screen.Identification (fixedSheet ha) (strip ha U z) 0 0 0
      (backToSky C O (radialFlow hL U)) := by
  have hz (w : ℝ × ℝ) : Momentum.project (axes w) 0 = 0 := by
    ext i
    exact zero_dotProduct _
  have hr : Rest.Screen.Identification (fixedSheet ha) (strip ha U z) 0 0 0 Diffeo.identity := {
    scale := fun _ => 1
    smooth := contDiff_const
    positive := fun _ => one_pos
    metric := fun x s _ u v _ _ => by
      simp only [show Diffeo.identity.F = id from rfl,fderiv_id,ContinuousLinearMap.id_apply,div_one]
      rfl
    pressure := fun _ => by simp [fixedSheet]
    torsion := fun _ _ _ => by simp [fixedSheet,backShift,tgrad_const]
    matter := fun _ _ _ => by
      simp only [Rest.Screen.mixed,backShift,tgrad_const,Pi.zero_apply,smul_zero,hz,
        dotProduct_zero,mul_zero,sub_zero,add_zero,fixedSheet]
  }
  exact hr.relabel (fun x => (back_identity hL U O C ht x).symm)

theorem consistent (ht : O.t = 0) :
    ∀ᶠ z in 𝓝[>] 0, Consistent (U.atlas hL) O (radialFlow hL U)
      (fixedSheet ha) z (strip ha U z) 0 0 0 := by
  filter_upwards [matched_strips ha hL U] with z h
  obtain ⟨C,σ,hm⟩ := h.match_cut
  exact ⟨h.regular,h.matter,h.initial,h.dominant,h.trapped,C,σ,hm,
    ⟨identification ha hL U O C ht⟩⟩

/-- At every positive length and horizon radius there is a matched
static exterior. It realizes the full intrinsic comparison criterion in
the original, unboosted finite strips. -/
theorem matched_equality :
    ∃ (U : Solution (parameter L a)) (O : Observer),
      (U.data hL).IsNull ∧ (U.atlas hL).AlignedJets ∧ AtRest (U.data hL) a O ∧
      (∀ᶠ z in 𝓝[>] 0, Consistent (U.atlas hL) O (radialFlow hL U)
        (fixedSheet ha) z (strip ha U z) 0 0 0) ∧
      (fixedSheet ha).horizon = a ∧ (U.data hL).boundaryEnergy = mν (1/L^2) a ∧
      (U.data hL).boundaryDipole = 0 ∧ (fixedSheet ha).Schwarzschild a ∧
      BoundaryLaw (U.data hL) (fixedSheet ha) (strip ha U) 0 0 0 := by
  obtain ⟨U⟩ := solution (parameter L a)
  obtain ⟨O,hO⟩ := at_rest (U.data hL) a
  have ht : O.t = 0 := Real.sinh_eq_zero.mp (by
    rw [hO.rapidity,dipole_eq ha,norm_zero,zero_div])
  have h₀ := consistent ha hL U O ht
  have h₁ := fixed_area ha
  have ho : AtRest (U.data hL) (fixedSheet ha).horizon O := by rw [h₁]; exact hO
  have hb := Consistent.boundary (U.null hL) (aligned_identity hL U)
    (S := strip ha U) (W := 0) (e := 0) (p₀ := 0) h₀ ho
  have hs := hb.2.2.2.2.2.2.2
  rw [h₁] at hs
  exact ⟨U,O,U.null hL,aligned_identity hL U,hO,h₀,h₁,exterior_mass hL U,
    dipole_eq ha hL U,hs.mp (saturates ha hL U),hb⟩

end Static

end NullPenrose.Uniformization.FG
end
