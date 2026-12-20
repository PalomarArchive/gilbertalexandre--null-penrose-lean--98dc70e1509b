module

public import NullPenrose.ShearedComplete.RestObserver

/-!
# Cancellation of the connection and spin fluxes in an arbitrary sky

For a saturated generator the level is locally conformal, with radius
s+u. In a non-rest sky the spin flux is the logarithmic gradient of
this radius and the metric connection flux is its negative.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


lemma split_of_realizes {U : Fin 2 → V3} {x : V3} {C : Endo} {M : M2}
    (F : Frame (U 0) (U 1) x) (h : Represents U x C M) : Angular.Split x C := by
  constructor
  · intro v hv
    rw [F.decomp v,hv,zero_smul,add_zero,dotProduct_add,dotProduct_smul,dotProduct_smul,
      h.normal,h.normal,smul_zero,smul_zero,add_zero]
  · intro v hv
    rw [F.decomp v,hv,zero_smul,add_zero,map_add,map_smul,map_smul,add_dotProduct,
      smul_dotProduct,smul_dotProduct,h.tangent,h.tangent,smul_zero,smul_zero,add_zero]

namespace Polar

def isotropic (S : Polar) (z : Base) : Endo := (z.1 + S.u z.2) • ContinuousLinearMap.id ℝ V3

lemma isotropic_C1 (S : Polar) : ContDiff ℝ 1 S.isotropic :=
  (contDiff_fst.add ((S.delay.of_le (by norm_num)).comp contDiff_snd)).smul contDiff_const

lemma isotropic_block (S : Polar) (ω : ℝ × ℝ) (s : ℝ) :
    skyBlock S.isotropic ω s = (s + S.u (nVec ω.1 ω.2)) • (1 : M2) := by
  rw [skyBlock,isotropic,block_smul,block_identity (axes_frame ω)]

lemma isotropic_jet (S : Polar) (ω : ℝ × ℝ) (s : ℝ) (i : Fin 2) :
    angularJet S.isotropic ω s i =
      (tgrad S.u (nVec ω.1 ω.2) ⬝ᵥ axes ω i) • (1 : M2) := by
  let x := nVec ω.1 ω.2
  have hx : Angular.Split x (S.isotropic (s,x)) := by
    constructor
    · intro v hv
      simp [isotropic,smul_dotProduct,dotProduct_comm x v,hv]
    · intro v hv
      simp [isotropic,smul_dotProduct,hv]
  have h := (((S.delay.differentiable (by norm_num) x).hasFDerivAt).const_add s).smul_const
    (ContinuousLinearMap.id ℝ V3)
  rw [Angular.jet_raw S.isotropic_C1 ω s hx,tgrad_dot_tan (Screen.tangent (axes_frame ω) i)]
  change block (axes ω) (fderiv ℝ (fun y => (s + S.u y) • ContinuousLinearMap.id ℝ V3)
      x (axes ω i)) = _
  rw [h.fderiv,ContinuousLinearMap.smulRight_apply,block_smul,block_identity (axes_frame ω)]

end Polar

namespace Physical.Saturated

variable {S : Physical} (h : S.Saturated) (ω : ℝ × ℝ) {s : ℝ}
include h

lemma C_scalar (hs : s ∈ Icc 0 (S.X ω).T) :
    skyBlock S.C ω s = (s+S.u (nVec ω.1 ω.2)) • (1 : M2) := by
  have he : skyBlock S.C ω s = adj (E (S.X ω) s) := (S.realize ω s hs).matrix
  rw [he,h.coframe ω hs.1,adj_scalar]

lemma coframe_jet (hs : s ∈ Ico 0 (S.X ω).T) (i : Fin 2) :
    S.d ω s i = (tgrad S.u (nVec ω.1 ω.2) ⬝ᵥ axes ω i) • (1 : M2) := by
  have hc : ContDiff ℝ 1 S.C := S.C_C2.of_le (by norm_num)
  have he := Angular.congr_cap (ω := ω) hc S.isotropic_C1 S.time.continuous
    (s := s) (fun a ha => (h.C_scalar a (by rw [S.graph]; exact ⟨hs.1,ha.le⟩)).trans
      (S.isotropic_block a s).symm) (hs.2.trans_eq (S.graph ω))
  have hh := congrFun he i
  have ht : Angular.Split (nVec ω.1 ω.2) (S.C (s,nVec ω.1 ω.2)) :=
    split_of_realizes (axes_frame ω) (S.realize ω s (Ico_subset_Icc_self hs))
  rw [Angular.jet_raw hc ω s ht,S.isotropic_jet] at hh
  exact (congrArg adj hh).trans (adj_scalar _)

lemma column (hs : s ∈ Ico 0 (S.X ω).T) :
    L (S.d ω s) = project (axes ω) (tgrad S.u (nVec ω.1 ω.2)) := by
  ext i
  fin_cases i <;> simp [L,h.coframe_jet ω hs,project]


lemma spin (hs : s ∈ Ico 0 (S.X ω).T) :
    S.fitted.H (s,nVec ω.1 ω.2) =
      (1/(s+S.u (nVec ω.1 ω.2))) • tgrad S.u (nVec ω.1 ω.2) := by
  have hc := Ico_subset_Icc_self hs
  have hp := add_pos_of_nonneg_of_pos hs.1 (S.upos _ (nVec_dot_self ω.1 ω.2))
  refine tangent_ext (axes_frame ω) (S.fitted.H_tangent s ω.1 ω.2) ?_ ?_
  · rw [smul_dotProduct,tgrad_tan _ _ (nVec_dot_self _ _),smul_zero]
  · refine (Angular.project_flux S.C_C2 ω s (S.q (s,nVec ω.1 ω.2))).trans ?_
    change (1 / S.q (s,nVec ω.1 ω.2)) • (skyBlock S.C ω s *ᵥ L (S.d ω s)) = _
    rw [h.area ω hc,h.C_scalar ω hc,h.column ω hs,Matrix.smul_mulVec,Matrix.one_mulVec,
      project_smul,smul_smul]
    congr 1
    field_simp

lemma hodge (hs : s ∈ Icc 0 (S.X ω).T) :
    S.fitted.J S.fitted.torsion (s,nVec ω.1 ω.2) = tproj (nVec ω.1 ω.2) (S.W s (nVec ω.1 ω.2)) := by
  have F := axes_frame ω
  have hp := add_pos_of_nonneg_of_pos hs.1 (S.upos _ F.hxx)
  refine tangent_ext F (S.fitted.J_tangent _ _ _ _) (tproj_tangent F.hxx _) ?_
  refine (star_project F (S.C (s,nVec ω.1 ω.2)) (S.q (s,nVec ω.1 ω.2))
    (S.W s (nVec ω.1 ω.2))).trans ?_
  have hm : block (axes ω) (S.C (s,nVec ω.1 ω.2)) =
      (s+S.u (nVec ω.1 ω.2)) • (1 : M2) := h.C_scalar ω hs
  rw [h.area ω hs,hm,Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,
    Matrix.one_mul,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    smul_smul,smul_smul,_root_.mul_assoc,← sq,one_div,inv_mul_cancel₀ (pow_ne_zero 2 hp.ne'),
    one_smul,project_tangent F]

end Physical.Saturated


end

end NullPenrose.ShearedFit
