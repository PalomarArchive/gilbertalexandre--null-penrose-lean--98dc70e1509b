module

public import NullPenrose.Uniformization.FGWarpedLayer


/-!
# Initial and terminal invariants for a spherical exterior

The Gaussian area derivative is one. The outer metric may have a
different mass parameter from that of the starting horizon. Its
boundary charge is at rest for the round angular coordinates.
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

namespace GaussianEnd.Warped


open Static

namespace Mass
variable (P : Mass)

lemma area (x : Sph) (s : ℝ) (hs : 0 < P.a+s) :
    Rest.Geometry.radius x (P.source.angular (s,pt x)) = P.a+s := by
  obtain ⟨w,hw⟩ := represents x
  rw [Rest.Geometry.radius,Rest.Geometry.gramDet,← hw]
  let z : Base := (s,nVec w.1 w.2)
  have he : NullPenrose.Characteristic.Momentum.block (axes w) (P.source.angular z) = (P.a+s)^2 • (1:M2) := by
    apply (Exhaustion.round_iff (axes_frame w) _ _).mpr
    intro u v _ hv
    rw [P.source.angular_pair]
    change P.block.raw.g (atH z) (horizontal v) (horizontal u) = _
    rw [P.block.on_tangent (show Tan z.2 (horizontal v) from hv),
      P.value]
    simp [horizontal,crossTerm,Gaussian.inner,z,dotProduct_comm v u]
  change Real.sqrt (Real.sqrt (Screen.det (nVec w.1 w.2)
    (tangentPart (nVec w.1 w.2) (P.source.angular z)))) = _
  rw [det_block (axes_frame w),he,Matrix.det_smul,Matrix.det_one,mul_one]
  change Real.sqrt (Real.sqrt (((P.a+s)^2)^2)) = _
  rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hs.le]

lemma horizon_eq : P.source.initialRadius = P.a := by
  have h (x : Sph) : Rest.Geometry.radius x (P.source.angular (0,pt x)) = P.a := by
    simpa using P.area x 0 (by simpa using P.horizon)
  simp only [Source.initialRadius,h,integral_const,probReal_univ,one_smul,Real.sqrt_sq P.horizon.le]

lemma speed_eq (x : Sph) : P.source.initialSpeed x = 1 := by
  have h : HasDerivAt (fun s => Rest.Geometry.radius x (P.source.angular (s,pt x))) 1 0 := by
    apply ((hasDerivAt_id' (0:ℝ)).const_add P.a).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (neg_lt_zero.mpr P.horizon)] with s hs
    exact P.area x s (by linarith)
  exact h.deriv

lemma mass_pos : 0 < P.M := by
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop P.a).and P.exterior).exists
  have h := P.growth hr
  rw [P.initial,he] at h
  have hr' : 0 < r := P.horizon.trans_le hr
  apply lt_of_lt_of_le _ (h.trans (sub_le_self P.M (by positivity)))
  have ha := P.horizon
  unfold mν
  positivity

/-- The exterior has the same mass parameter as an uncharged static
black hole, possibly with a different horizon radius. -/
lemma parameter_eq : ∃ b, 0 < b ∧ P.γ = parameter P.L b := by
  have hm := P.mass_pos
  let f := mν (1/P.L^2)
  have hc : Continuous f := by unfold f mν; fun_prop
  have h₁ : f 0 ≤ P.M := by simpa [f,mν] using hm.le
  have h₂ : P.M ≤ f (2*P.M) := by
    have : 0 ≤ 1/P.L^2 * (2*P.M)^3 := by positivity
    unfold f mν
    linarith
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc
    (show 0 ≤ 2*P.M by positivity) hc.continuousOn ⟨h₁,h₂⟩
  have hp : 0 < b := lt_of_le_of_ne hb.1 fun e => by
    subst b
    simp [f,mν] at he
    exact hm.ne he
  exact ⟨b,hp,by rw [γ,parameter,← he]⟩

variable (U : Solution P.γ P.β)

lemma energy_eq : (U.data P.length).boundaryEnergy = P.M := by
  rw [U.mass,γ]
  have h := P.length
  field_simp

lemma dipole_zero : (U.data P.length).boundaryDipole = 0 := by
  obtain ⟨b,hb,he⟩ := P.parameter_eq
  obtain ⟨V⟩ := solution (parameter P.L b)
  have hz := Static.dipole_eq hb P.length V
  simp only [Data.boundaryDipole,Solution.boundary_value] at hz ⊢
  change (3*P.L/4 : ℝ) • _ = _
  rw [he]
  exact hz

lemma rest : ∃ O, AtRest (U.data P.length) P.source.initialRadius O ∧ O.t = 0 := by
  obtain ⟨O,hO⟩ := at_rest (U.data P.length) P.source.initialRadius
  exact ⟨O,hO,Real.sinh_eq_zero.mp (by rw [hO.rapidity,P.dipole_zero,norm_zero,zero_div])⟩

end Mass
end GaussianEnd.Warped

end NullPenrose.Uniformization.FG
end
