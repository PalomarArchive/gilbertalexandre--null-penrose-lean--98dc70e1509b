module

public import NullPenrose.Uniformization.FGGaussianClock

/-!
# Initial data from Gaussian coordinates

Read both initial traces and the normal connection from the metric before
fitting. The mixed Hessian of the coordinate change supplies precisely the
logarithmic lapse correction for torsion. The pulled-back Einstein tensor
determines the sources of the screen equations.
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

variable {I : Input} {z : Base}

lemma torsion_K {M : Raw} {T : V3 → ℝ} (H : M.HorizonFrame T) (hz : z ∈ tube T)
    {v : V3} (hv : v ⬝ᵥ z.2 = 0) :
    M.torsion z ⬝ᵥ v = -M.K (atH z) (horizontal v) ell other := by
  have ht : Tan z.2 (horizontal v) := hv
  rw [M.torsion_dot,Raw.K,H.outgoing hz ht rfl, M.d_symm _ ell _ other,
    H.incoming hz (ell_tan _) rfl, M.d_symm _ other _ ell]
  ring

lemma mixed_jet (I : Input) (x v : V3) :
    I.map.H (atH (0,x)) (horizontal v) ell = fderiv ℝ (speed I) x v • ell := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hh := (((speed_C5 I).differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (by simp)).smul_const ell
  refine (I.map.line_derivative _ _ _).unique (hh.congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  dsimp only
  rw [show affineLine (atH (0,x)) (horizontal v) t = atH (0, x + t • v) by
    simp [affineLine,horizontal,atH],I.derivative_eq,I.L_ell]
  rfl

lemma initial_connection (I : Input) {x v : V3} (hx : x ∈ S2) (hv : v ⬝ᵥ x = 0) :
    I.chart.M.torsion (0,x) ⬝ᵥ v =
      I.M.torsion (0,I.φ x) ⬝ᵥ I.ψ x v + backShift (dilation I) x ⬝ᵥ v := by
  have hp := I.map_at (z := (0,x)) hx
  have ht : Tan (atH (0,x)).2.2 (horizontal v) := hv
  have hl := ell_tan (atH (0,x)).2.2
  have hn := other_tan (atH (0,x)).2.2
  have hz : (0,I.φ x) ∈ tube I.endTime :=
    ⟨I.sky hx,le_rfl,(I.frame.pos _ (I.sky hx)).le⟩
  have hz' : (0,x) ∈ tube I.A.screen.T := ⟨hx,le_rfl,(I.A.screen.hT _ hx).le⟩
  change I.pulled.torsion _ ⬝ᵥ v = _
  rw [torsion_K I.normalizedFrame hz' hv,torsion_K I.frame hz (I.ψ_tan hx hv),
    backShift_dot I hv,Input.pulled,hp.koszul I.M ht hl hn,hp.hessian ht hl,mixed_jet,
    I.initial,I.horizontal_zero,I.derivative_other,I.n_zero,I.derivative_eq,I.L_ell,
    show Gaussian.inner (horizontal v) ell = 0 by simp [Gaussian.inner,ell],
    zero_smul,sub_zero,Tetrad.k_smul',map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    (I.frame.basis _ hz).hl]
  rw [show other.2.1 = (1:ℝ) from rfl]
  simp only [Raw.K,Raw.d,map_smul,smul_apply,smul_eq_mul,speed]
  field_simp [(I.α_pos (0,x)).ne']
  ring

section Initial

variable {C : Gaussian.Chart} {ν : ℝ}

def pressure (H : C.Admissible ν) := (C.data H.dominant.convergence).p
def stress (H : C.Admissible ν) := (C.data H.dominant.convergence).energy ν

lemma pressure_cont (H : C.Admissible ν) : Continuous (pressure H) :=
  (C.data H.dominant.convergence).p_C2.continuous

lemma stress_cont (H : C.Admissible ν) : Continuous (stress H) :=
  (C.data H.dominant.convergence).energy_cont ν

lemma pressure_initial (H : C.Admissible ν) (x : V3) (hx : x ∈ S2) : 0 ≤ pressure H (0,x) :=
  H.optical.expansion x hx

lemma dominant (H : C.Admissible ν) : C.S.Dominant C.M.torsion (stress H) :=
  (C.S.collar_dominant H.dominant.convergence C.M.torsion (C.P H.dominant.convergence)
    C.torsion_C2 (C.P_C2 H.dominant.convergence) ν).mp H.optical.dominant

lemma cross (H : C.Admissible ν) :
    C.S.Cross C.S.intrinsicGauss C.M.torsion (stress H) (pressure H) ν :=
  C.S.collar_cross H.dominant.convergence C.M.torsion (C.P H.dominant.convergence)
    C.torsion_C2 (C.P_C2 H.dominant.convergence) ν

lemma initial_pressure (H : I.chart.Admissible ν) {x : V3} (hx : x ∈ S2) {u v : Event}
    (hv : (Tetrad.standard u v).Valid I.M (atH (0,I.φ x))) :
    pressure H (0,x) = dilation I x *
      (I.M.K (atH (0,I.φ x)) u other u + I.M.K (atH (0,I.φ x)) v other v) := by
  obtain ⟨θ,φ,rfl⟩ := exists_nVec_eq hx
  have hz : (0,nVec θ φ) ∈ tube I.chart.S.T := ⟨hx,le_rfl,(I.chart.S.hT _ hx).le⟩
  unfold pressure
  rw [← I.chart.expansion_eq H.dominant.convergence hz (frameS θ φ),I.expansion_zero hx,
    Affine.expansion_eq hv (I.initialValid hx (frameS θ φ))]
  rfl

end Initial

end GaussianEnd

end NullPenrose.Uniformization.FG
end
