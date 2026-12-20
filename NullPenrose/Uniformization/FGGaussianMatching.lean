module

public import NullPenrose.Characteristic.CutTrace
public import NullPenrose.Uniformization.FGGaussianNormals

/-!
# Matching all finite and asymptotic observables

Push both null normals through the coordinate isometry. Their first
variations and normal connection recover the two expansions and torsion
on the actual source graph. This supplies the full strip identification
needed by the finite inequality and its equality argument.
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


open SmoothSky
variable {A : Data} {B : A.Atlas} {z : ℝ}
  {S : Source} {O : Observer} {G : A.GeneratorFlow 5} {K : Source.Cut}

namespace Junction

variable (P : Junction S O G K z) (C : Coordinates B z) (h : Good B z)
  (hS : S.Hypotheses A.nu)

local notation "Y" => P.normalizedSky C h hS

lemma secondForm (N : V3 → Event) {y v : V3} (hv : v ⬝ᵥ y = 0) :
    K.form S.M (labels C O G) N y v v = (Y).secondForm N y v := by
  rw [Source.Cut.form,Source.Cut.covariant,P.target_vector C h hS (P.expanding C h) y hv]
  rfl

lemma expansion {W : X → Cyl} {N : V3 → Event}
    (hw : ∀ x, DifferentiableAt ℝ W (cut z x)) (ht : ∀ y : Sph, Tan (pt y) (W (cut z y)))
    (hN : Differentiable ℝ N)
    (he : ∀ q : Sph, P.transition.push A W (cut z q) = N (pt (B.angle z q)))
    {x : Sph} {θ φ : ℝ} (hx : nVec θ φ = pt (B.angle z x)) :
    A.mean W (cut z x) = (Y).expansion N θ φ := by
  have F : Frame (eθ θ φ) (eφ θ φ) (pt (B.angle z x)) := hx ▸ frameS θ φ
  have hh := P.mean C h F (hw x) ht (hN _) he
  rw [P.secondForm C h hS N F.hux,P.secondForm C h hS N F.hvx,
    ← P.target_radius C h hS (P.expanding C h)] at hh
  dsimp only [Affine.Sky.expansion]
  rw [hx,eq_div_iff (pow_ne_zero _ ((Y).R_pos _).ne'),mul_comm]
  exact hh

lemma outgoing_eq_expansion (x : Sph) :
    A.mean (P.outgoing C h hS) (cut z x) = 2 / (Y).R (pt (B.angle z x)) := by
  obtain ⟨θ,φ,hx⟩ := exists_nVec_eq (pt_dot_self (B.angle z x))
  have hd : Differentiable ℝ (Y).outgoing :=
    fun a => ((Y).lapse_C5.differentiable (by norm_num) a).smul_const _
  rw [P.expansion C h hS (P.outgoing_diff C h hS) (P.outgoing_tan C h hS) hd
    (P.push_outgoing C h hS) hx,(Y).outgoing_expansion,hx]

lemma incoming_eq_pressure (θ φ : ℝ) :
    (Y).pressure θ φ = A.mean (P.incoming C h hS) (B.point z (skyPt (θ,φ))) := by
  let x := (B.angle z).symm (skyPt (θ,φ))
  have hx : nVec θ φ = pt (B.angle z x) := by
    rw [show B.angle z x = _ from Homeomorph.apply_symm_apply _ _]
    rfl
  exact ((P.expansion C h hS (P.incoming_diff C h hS) (P.incoming_tan C h hS)
    ((Y).normal_C1.differentiable one_ne_zero) (P.push_incoming C h hS) hx).trans
      ((Y).transverse_expansion θ φ)).symm

lemma connection (x : Sph) {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    A.normalForm (P.outgoing C h hS) (P.incoming C h hS) (cut z x) v =
      (Y).connection (pt (B.angle z x)) ⬝ᵥ C.J x v := by
  have hu : C.J x v ⬝ᵥ pt (B.angle z x) = 0 := (dotProduct_comm _ _).trans (C.J_tangent x hv)
  have hd : DifferentiableAt ℝ (Y).outgoing (pt (B.angle z x)) :=
    ((Y).lapse_C5.differentiable (by norm_num) _).smul_const _
  have hi : P.transition.D (A.atGraph (cut z x)) (P.incoming C h hS (cut z x)) =
      (Y).normal (pt (B.angle z x)) := P.push_incoming C h hS x
  rw [Data.normalForm,P.covariant C h (P.outgoing_diff C h hS x) (P.outgoing_tan C h hS)
    hd (P.push_outgoing C h hS) hv (P.incoming_tan C h hS x),hi,Source.Cut.covariant,
    P.target_vector C h hS (P.expanding C h) _ hu,(Y).outgoing_derivative,(Y).connection_dot hu]
  change -(_ + (Source.segment hS K (P.expanding C h)).geometry.M.K ((Y).cut _)
    ((Y).V _ _) ((Y).outgoing _) ((Y).normal _)) = _
  rw [(Y).connection_symbol,map_smul,smul_apply,smul_eq_mul]
  change -(_ * (Source.segment hS K (P.expanding C h)).geometry.M.g ((Y).cut _) ell
    ((Y).normal _) + _) = _
  rw [(Y).normal_ell (pt_dot_self _)]
  ring

theorem admissible : (Y).normalized.Admissible A.nu :=
  (Source.segment hS K (P.expanding C h)).admissible (Source.energy hS K (P.expanding C h)) (Y)

local notation "H" => P.admissible C h hS
local notation "D" => Affine.Sky.normalized (P.normalizedSky C h hS)

theorem matching :
    LastCut.Matching C.toCoordinates (D).S (D).M.torsion
      ((D).S.prescribed (D).M.torsion (stress H) (Trace.p₀ Y H) A.nu) (P.scale C h hS) := by
  refine ⟨fun x => ⟨P.scale_diff C h hS x,P.scale_pos C h hS x⟩,?_,
    P.outgoing_eq_expansion C h hS,?_,?_⟩
  · intro x u v hu hv
    dsimp only
    rw [C.metric x u v hu hv,LastCut.terminal_pair (D).S (B.angle z x) _ _
      (LastCut.chart_tangent C.toCoordinates x _ hu) (LastCut.chart_tangent C.toCoordinates x _ hv)]
    change _ = (Y).R _ ^ 2 * _
    rw [show (Y).R (pt (B.angle z x)) = B.radius z (B.angle z x) from
      P.target_radius C h hS _ _]
  · intro θ φ
    exact (Trace.prescribed_eq Y H θ φ).trans (P.incoming_eq_pressure C h hS θ φ)
  · intro x v hv
    exact (P.connection C h hS x hv).trans
      (Trace.connection_pair Y H (pt_dot_self _) (C.J_tangent x hv)).symm

theorem consistent :
    LastCut.Consistent B O (restrict G) (S.sheet A.nu) z (D).S (D).M.torsion (stress H)
      (Trace.p₀ Y H) := by
  refine ⟨Trace.torsion_C1 Y,stress_cont H,Trace.p₀_cont Y H,dominant H,
    pressure_initial H,C.toCoordinates,P.scale C h hS,P.matching C h hS,?_⟩
  exact ⟨Source.identification (I := (Y).input) (S := S) (F := sky C O G) rfl
    (labels_eq C O G) H⟩

end Junction
end GaussianEnd

end NullPenrose.Uniformization.FG
end
