module

public import NullPenrose.Uniformization.FGAdSDirection


/-!
# Direct Gaussian last-cut observations

On each angular chart compute the two expansions from the normal fields,
the embedding and the lower Christoffel symbols. The normal connection
contains the correction for the outgoing gauge and for the radius.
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


namespace AffineChart


def meridian (M : Raw) (C N : V3 → Event) (x u : V3) :=
  M.g (C x) (fderiv ℝ N x u) (fderiv ℝ C x u) +
    M.K (C x) (fderiv ℝ C x u) (N x) (fderiv ℝ C x u)

def contraction (M : Raw) (C N : V3 → Event) (w : Sky) :=
  ∑ i, meridian M C N (nVec w.1 w.2) (axes w i)

def reading (M : Raw) (ν : ℝ) (C N : V3 → Event) (R : V3 → ℝ) (Z : V3 → V3)
    (τ : ℝ) (w : Sky) :=
  let x := nVec w.1 w.2
  let r := R x
  r*(1-lapS (fun y => Real.log (R y)) w.1 w.2 + divS Z w.1 w.2 + τ*(Z x ⬝ᵥ Z x)) +
    contraction M C N w + ν*r^3

namespace Meridian

variable {D : Affine.Geometry} (Y : Affine.Sky D)

lemma differential {x u : V3} (hu : u ⬝ᵥ x = 0) :
    fderiv ℝ Y.cut x u = Y.V x u :=
  ((Y.cut_C6.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x u) (gc_zero x u).symm).unique (Y.cut_deriv hu)

lemma value (N : V3 → Event) {x u : V3} (hu : u ⬝ᵥ x = 0) :
    meridian D.M Y.cut N x u = Y.secondForm N x u := by
  rw [meridian,differential Y hu]
  rfl

lemma trace_eq (N : V3 → Event) (w : Sky) :
    contraction D.M Y.cut N w = Y.R (nVec w.1 w.2)^2 * Y.expansion N w.1 w.2 := by
  rw [contraction,Fin.sum_univ_two,value Y N (Screen.tangent (axes_frame w) 0),
    value Y N (Screen.tangent (axes_frame w) 1)]
  rw [Affine.Sky.expansion,mul_div_cancel₀ _ (pow_ne_zero 2 (Y.R_pos _).ne')]
  rfl

lemma outgoing (w : Sky) : contraction D.M Y.cut Y.outgoing w = 2 * Y.R (nVec w.1 w.2) := by
  rw [trace_eq,Y.outgoing_expansion]
  field_simp [(Y.R_pos _).ne']

lemma connection {x u : V3} (hu : u ⬝ᵥ x = 0) :
    Y.Z x ⬝ᵥ u = fderiv ℝ Y.lapse x u / Y.lapse x -
      D.M.K (Y.cut x) (fderiv ℝ Y.cut x u) (Y.outgoing x) (Y.normal x) +
        fderiv ℝ Y.R x u / Y.R x := by
  rw [differential Y hu,Y.Z_dot hu,Y.connection_dot hu,Affine.Sky.outgoing,
    Affine.Sky.normal,Tetrad.k_smul']
  have hh : D.M.K (Y.cut x) (Y.V x u) ell ((Y.lapse x)⁻¹ • Y.unscaled x) =
      (Y.lapse x)⁻¹ * Y.lower x u :=
    (D.M.lowerForm (Y.cut x) (Y.V x u) ell).map_smul _ _
  rw [hh,mul_inv_cancel_left₀ (Y.lapse_pos x).ne']

lemma measured (ν τ : ℝ) (w : Sky) :
    reading D.M ν Y.cut Y.normal Y.R Y.Z τ w =
      Y.measured ν w.1 w.2 + (τ-1/3) * Y.R (nVec w.1 w.2) *
        (Y.Z (nVec w.1 w.2) ⬝ᵥ Y.Z (nVec w.1 w.2)) := by
  rw [reading,Affine.Sky.measured,Y.curvature_eq,trace_eq]
  field_simp [(Y.R_pos _).ne']
  ring

end Meridian

def Measurement (A : Data) (M : Raw) (z : ℝ) (P : Cyl → Event)
    (F Z : V3 → V3) (C N : V3 → Event) (R b : V3 → ℝ) (K : ℝ) : Prop :=
  ContDiff ℝ 6 F ∧ BijOn F S2 S2 ∧ ContDiff ℝ 2 C ∧ ContDiff ℝ 2 R ∧
  ContDiff ℝ 1 N ∧ ContDiff ℝ 1 Z ∧ ContDiff ℝ 1 b ∧
  ∀ x ∈ S2, let y := C x
    let r := R x
    let l := b x • ell
    ‖F x-x‖ ≤ K*z^3 ∧ |z*r/A.L - (1-z^2/4)| ≤ K*z^3 ∧
    y = P (A.atGraph (z,F x)) ∧ 0 < r ∧ 0 < b x ∧ Tan y.2.2 (N x) ∧
    M.g y l (N x) = -1 ∧ M.g y (N x) (N x) = 0 ∧ Z x ⬝ᵥ x = 0 ∧ ∀ u, u ⬝ᵥ x = 0 →
    M.g y (N x) (fderiv ℝ C x u) = 0 ∧
    Z x ⬝ᵥ u = fderiv ℝ b x u/b x - M.K y (fderiv ℝ C x u) l (N x) + fderiv ℝ R x u/r ∧
    ∀ w, w ⬝ᵥ x = 0 → M.g y (fderiv ℝ C x u) (fderiv ℝ C x w) = r^2*(u ⬝ᵥ w)

variable {A : Data} {B : A.Atlas} {S : Source} {O : Observer} {G : A.GeneratorFlow 5}
    {z : ℝ}

lemma chart_bij (C : SmoothSky.Coordinates B z) : BijOn C.G S2 S2 := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := SmoothSky.of_sphere hx
    rw [C.inv]
    exact pt_dot_self _
  · intro x hx y hy h
    obtain ⟨u,rfl⟩ := SmoothSky.of_sphere hx
    obtain ⟨v,rfl⟩ := SmoothSky.of_sphere hy
    rw [C.inv,C.inv] at h
    apply congrArg pt
    apply (B.angle z).symm.injective
    ext i
    exact congrFun h i
  · intro x hx
    obtain ⟨u,rfl⟩ := SmoothSky.of_sphere hx
    refine ⟨pt (B.angle z u),pt_dot_self _,?_⟩
    rw [C.inv,Homeomorph.symm_apply_apply]

lemma angular_dist (x y : Sph) : ‖pt x - pt y‖ ≤ dist x y := by
  rw [Subtype.dist_eq,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact PiLp.norm_apply_le ((x:Fit.E3) - (y:Fit.E3)) i

lemma measurement (s : Sample B S O G) (hS : S.Hypotheses A.nu) {K : ℝ}
    (hz : 0 < s.atZ)
    (hr : ∀ x, |B.scale s.atZ x - (1 - s.atZ^2/4)| ≤ K*s.atZ^3)
    (hd : ∀ x, dist ((B.angle s.atZ).symm x) x ≤ K*s.atZ^3) :
    let Y := s.sky hS
    Measurement A S.M s.atZ s.match_chart.transition.f s.chart.G Y.Z Y.cut Y.normal
      Y.R Y.lapse K := by
  let Y := s.sky hS
  have hu := s.match_chart.target_radius s.chart s.good hS (s.match_chart.expanding s.chart s.good)
  have hR (x : Sph) : Y.R (pt x) = B.radius s.atZ x := hu x
  refine ⟨s.chart.backward,chart_bij _,Y.cut_C6.of_le (by norm_num),Y.R_C5.of_le (by norm_num),
    Y.normal_C1,Y.Z_C1,Y.lapse_C5.of_le (by norm_num),?_⟩
  intro x hx
  obtain ⟨u,rfl⟩ := SmoothSky.of_sphere hx
  dsimp only
  refine ⟨?_,?_,?_,Y.R_pos _,Y.lapse_pos _,Y.normal_tan hx,?_,Y.normal_null hx,Y.Z_tan hx,?_⟩
  · rw [s.chart.inv]
    exact (angular_dist _ _).trans (hd u)
  · change |s.atZ * Y.R (pt u) / A.L - _| ≤ _
    rw [hR,Data.Atlas.radius,show s.atZ * (A.L * B.scale s.atZ u / s.atZ) / A.L =
      B.scale s.atZ u by field_simp [A.length.ne']]
    exact hr _
  · have he := s.match_chart.center s.chart ((B.angle s.atZ).symm u)
    rw [Homeomorph.apply_symm_apply] at he
    rw [s.chart.inv]
    exact he.symm
  · exact (S.M.symm ..).trans (Y.normal_pair hx)
  · intro a ha
    refine ⟨?_,Meridian.connection Y ha,?_⟩
    · change S.M.g (Y.cut _) (Y.normal _) (fderiv ℝ Y.cut _ _) = 0
      rw [Meridian.differential Y ha]
      exact Y.normal_orthogonal hx ha
    · intro w hw
      change S.M.g (Y.cut _) (fderiv ℝ Y.cut _ _) (fderiv ℝ Y.cut _ _) = _
      rw [Meridian.differential Y ha,Meridian.differential Y hw]
      exact Y.induced hx ha hw

end AffineChart
end GaussianEnd

end NullPenrose.Uniformization.FG
end
