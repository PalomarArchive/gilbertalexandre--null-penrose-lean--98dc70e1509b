module

public import NullPenrose.ShearedComplete.D2Extension

/-!
# A smooth angular representative of the coframe cofactor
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


namespace RN


namespace D2


namespace Piece

variable (P : Piece)

def coefficient (z : Base) :=
  Tensor.adjugate z.2 (Extension.lift P.residue z)

def C (z : Base) :=
  z.1 • ContinuousLinearMap.id ℝ V3 + P.coefficient z

lemma residue_smooth : ContDiff ℝ 3 P.residue :=
  P.frame.sub (contDiff_fst.smul contDiff_const)

lemma coefficient_smooth : ContDiff ℝ 3 P.coefficient :=
  smooth_adjugate contDiff_snd (Extension.lift_smooth P.residue_smooth)

lemma C_smooth : ContDiff ℝ 3 P.C :=
  (contDiff_fst.smul contDiff_const).add P.coefficient_smooth

lemma C_split {x : V3} (hx : x ∈ S2) (s : ℝ) : Angular.Split x (P.C (s,x)) := by
  constructor
  · intro v hv
    simp [C,coefficient,adj_normal hx,smul_dotProduct,dotProduct_comm x v,hv]
  · intro v hv
    simp [C,coefficient,add_dotProduct,adj_tangent hx,smul_dotProduct,hv]

lemma C_block (ω : Angle) (s : ℝ) : skyBlock P.C ω s = adj (P.M ω s) := by
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have F := axes_frame ω
  change block (axes ω) (P.C (s,sky ω)) = _
  rw [C,coefficient,Extension.lift_eq _ hx,block_add,block_smul,block_identity F]
  rw [sky,block_adjugate F,residue,block_sub,block_smul,block_identity F]
  change s • (1:M2) + adj (P.M ω s - s • (1:M2)) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]


lemma C_rep (ω : Angle) (s : ℝ) :
    Represents (axes ω) (sky ω) (P.C (s,sky ω)) (P.M ω s) :=
  ⟨P.C_block ω s,fun i => (P.C_split (nVec_dot_self _ _) s).1 _ (Screen.tangent (axes_frame ω) i),
    fun i => (P.C_split (nVec_dot_self _ _) s).2 _ (Screen.tangent (axes_frame ω) i)⟩

lemma C_jet (ω : Angle) (s : ℝ) :
    Momentum.jet (axes ω) (sky ω) (fun x => P.C (s,x)) = P.D ω s := by
  have hq : ContDiff ℝ 1 P.E := P.frame.of_le (by norm_num)
  have hc : ContDiff ℝ 1 P.C := P.C_smooth.of_le (by norm_num)
  have he := Angular.congr_cap (T := fun _ => s+1) (ω := ω) hc (Angular.cofactor_smooth hq)
    continuous_const (fun p _ => (P.C_block p s).trans (Angular.cofactor_block P.E p s).symm)
    (lt_add_one s)
  funext i
  have hh := congrFun he i
  rw [Angular.jet_raw hc ω s (P.C_split (nVec_dot_self _ _) s),Angular.cofactor_jet hq] at hh
  exact (congrArg adj hh).trans (adj_adj _)

end Piece


namespace Datum

variable (S : Datum)

lemma compose_controlled {F : ℝ → V3 → Endo} (hc : Controlled F)
    {G : V3 × Endo → Endo} (ha : ContDiff ℝ 2 G) :
    Controlled (fun s x => G (x,F s x)) :=
  (Controlled.static ha).comp ((Controlled.static contDiff_id).prod hc)

lemma adj_controlled {F : ℝ → V3 → Endo} (hc : Controlled F) :
    Controlled (fun s x => Tensor.adjugate x (F s x)) :=
  compose_controlled (G := fun p => Tensor.adjugate p.1 p.2) hc
    (smooth_adjugate contDiff_fst contDiff_snd)

lemma controlled : Controlled (fun s x => S.outside.coefficient (s,x)) :=
  adj_controlled (Extension.lift_controlled S.outside.residue_smooth S.endCondition.angular)

def base : Residual :=
  Residual.ofControlled ((Controlled.static
    (show ContDiff ℝ 2 (fun p : Endo × ℝ => p.1 - p.2 • ContinuousLinearMap.id ℝ V3) from
      contDiff_fst.sub (contDiff_snd.smul contDiff_const))).comp
    (S.controlled.prod (Controlled.static S.delay)))

lemma base_eq (s : ℝ) (x : V3) : S.base.C S.u s x = S.outside.C (s,x) := by
  change (s+S.u x) • ContinuousLinearMap.id ℝ V3 + (S.outside.coefficient (s,x) -
    S.u x • ContinuousLinearMap.id ℝ V3) =
    s • ContinuousLinearMap.id ℝ V3 + S.outside.coefficient (s,x)
  rw [add_smul]
  abel

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
