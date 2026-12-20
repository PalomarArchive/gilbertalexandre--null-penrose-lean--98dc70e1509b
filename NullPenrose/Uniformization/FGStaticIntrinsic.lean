module

public import NullPenrose.Uniformization.FGIntrinsicRigidity
public import NullPenrose.Uniformization.FGStaticMatching

/-!
# Sharpness in common affine geometry

For the static exterior the actual null flow fixes the angles, so the
pullback between the finite and limiting rest frames acts as the identity.
The round two-metric and the vanishing initial and flux fields realize the
intrinsic rigidity criterion for every positive horizon radius and length.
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


open Rest AngularFlow

lemma aligned_identity {γ L : ℝ} (hL : 0 < L) (U : Solution γ) :
    (U.atlas hL).AlignedJets := by
  refine ⟨0,Eventually.of_forall (fun z i => ?_)⟩
  have he : (fun x => pt ((U.atlas hL).angle z x) i - pt x i) = (fun _ => 0) :=
    funext fun x => sub_self _
  rw [he,zero_mul]
  apply Classic.of_ball
  exact ⟨0,fun _ => rfl,le_of_eq norm_zero⟩

def radialFlow {γ L : ℝ} (hL : 0 < L) (U : Solution γ) : (U.data hL).GeneratorFlow 1 where
  field := fun _ => 0
  regular := contDiff_const
  tangent _ := dotProduct_zero _
  near := eventually_collar.mpr (Eventually.of_forall (fun z x => by
    rw [Data.velocity,U.shift_zero,smul_zero]))
  wall_eq x := by rw [wall,Data.velocity,U.shift_zero,smul_zero]
  flow := {
    map := fun p => (p.1.1 + p.2,p.1.2)
    regular := by fun_prop
    zero := fun v => by simp
    solve := fun v t => ((hasDerivAt_id' t).const_add v.1).prodMk (hasDerivAt_const t v.2)
  }

variable {a L : ℝ} {hL : 0 < L} {U : Solution (parameter L a)}
  (D : Exhaustion (U.atlas hL) a) (O : Observer)

lemma radial_labels (n : ℕ) (x : Sph) : (D.labels O (radialFlow hL U) n).φ x = x :=
  (Bondi.Rest.sky O).apply_symm_apply x

lemma radial_axes (n : ℕ) (w : ℝ × ℝ) :
    Geometry.pulledAxes (D.labels O (radialFlow hL U) n) w = axes w := by
  funext i
  let f := D.labels O (radialFlow hL U) n
  have he : ∀ x, f.φ x = Diffeo.identity.φ x := radial_labels D O n
  have ht : pt (skyPt w) ⬝ᵥ axes w i = 0 :=
    (dotProduct_comm _ _).trans (Screen.tangent (axes_frame w) i)
  change fderiv ℝ f.F (pt (skyPt w)) (axes w i) = _
  rw [← f.frame_tangent ht,Diffeo.frame_congr he,Diffeo.frame_identity]
  rfl

def roundQ (a t : ℝ) : Endo := (t+a)^2 • ContinuousLinearMap.id ℝ V3

lemma roundQ_block (a t : ℝ) (w : ℝ × ℝ) :
    block (axes w) (roundQ a t) = (t+a)^2 • (1:M2) := by
  refine (Exhaustion.round_iff (axes_frame w) _ _).mpr ?_
  intro u v _ _
  exact smul_dotProduct ((t+a)^2) u v

lemma roundQ_radius (a t : ℝ) (h : 0 < t+a) (x : Sph) :
    Geometry.radius x (roundQ a t) = t+a := by
  obtain ⟨w,hw⟩ := represents x
  rw [Geometry.radius,Geometry.gramDet,← hw]
  change Real.sqrt (Real.sqrt (Screen.det (nVec w.1 w.2)
    (tangentPart (nVec w.1 w.2) (roundQ a t)))) = _
  rw [det_block (axes_frame w),roundQ_block,Matrix.det_smul,Matrix.det_one,mul_one]
  change Real.sqrt (Real.sqrt (((t+a)^2)^2)) = _
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq h.le]

def radialCommon (ha : 0 < a) {ν : ℝ} (h : ∀ n, (D.boosted O n).SchwarzschildData ν) :
    D.Common O (radialFlow hL U) where
  q _ := roundQ a
  regular := by
    change Continuous (fun p : Sph × ℝ => (p.2+a)^2 • ContinuousLinearMap.id ℝ V3)
    fun_prop
  normalized x := by
    refine ((hasDerivAt_id' 0).add_const a).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (neg_lt_zero.mpr ha)] with t ht
    exact roundQ_radius a t (by linarith) x
  scale _ _ := 1
  smooth _ := contDiff_const
  positive _ _ := one_pos
  metric n w s hs := by
    dsimp only
    rw [(h n).metric w s hs,D.boosted_area,radial_axes,div_one,roundQ_block]
  w₀ _ := 0
  p₀ _ := 0
  e _ _ := 0
  w_cont := continuous_const
  p_cont := continuous_const
  e_cont := continuous_const
  tangent _ := zero_dotProduct _
  pressure n x := (gauge h (D.boosted_area O)).pressure n x
  torsion n x v hv := by
    have he := (gauge h (D.boosted_area O)).torsion n x v hv
    simp only [gauge,zero_dotProduct] at he
    simpa only [zero_dotProduct] using he
  matter n x s hs := (gauge h (D.boosted_area O)).matter n x s hs

/-- A genuinely matched exhaustion realizing equality for every horizon
radius and every AdS length. -/
theorem intrinsic_witness {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ∃ (U : Solution (parameter L a)) (D : Exhaustion (U.atlas hL) a) (O : Observer)
      (P : D.Common O (radialFlow hL U)),
      (U.data hL).IsNull ∧ (U.atlas hL).AlignedJets ∧
      (∀ᶠ z in 𝓝[>] 0, LastCut.StripMatch (U.atlas hL) z a (strip ha U z) 0 0 0) ∧
      (∀ n, D.sheet n = finite ha hL U (D.z n)) ∧ AtRest (U.data hL) a O ∧
      (U.data hL).boundaryEnergy = mν (1/L^2) a ∧ (U.data hL).boundaryDipole = 0 ∧
      P.Schwarzschild ∧ SchwarzschildLimit (D.boosted O) a (1/L^2) := by
  obtain ⟨U⟩ := solution (parameter L a)
  obtain ⟨D,hD⟩ := exhaustion ha hL U
  obtain ⟨O,hO⟩ := at_rest (U.data hL) a
  have ht : O.t = 0 := Real.sinh_eq_zero.mp (by
    rw [hO.rapidity,dipole_eq ha,norm_zero,zero_div])
  have h (n : ℕ) : (D.boosted O n).SchwarzschildData (U.data hL).nu := by
    rw [Exhaustion.boosted,hD]
    exact observed_radial (U.data hL).nu_pos.le (radial ha hL U _) ht
  let P := radialCommon D O ha h
  have hB := P.boundary (aligned_identity hL U) (U.null hL) ha hO
  have hP := hB.2.2.2.1.mp (saturates ha hL U)
  exact ⟨U,D,O,P,U.null hL,aligned_identity hL U,matched_strips ha hL U,hD,hO,
    exterior_mass hL U,dipole_eq ha hL U,hP,hB.2.2.2.2.mp hP⟩

end Static

end NullPenrose.Uniformization.FG
end
