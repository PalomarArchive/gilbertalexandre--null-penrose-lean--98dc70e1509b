module

public import NullPenrose.ShearedComplete.AtomCofactor
public import NullPenrose.ShearedComplete.AtomFlux

/-!
# Construction of the atom-free coframe and its angular jet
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


namespace Atom


open D2.Extension

namespace Sheet

variable (S : Sheet)

lemma C_split {x : V3} (hx : x ∈ S2) (s : ℝ) : Angular.Split x (S.C (s,x)) := by
  constructor
  · intro v hv
    simp [C,coefficient,adj_normal hx,smul_dotProduct,dotProduct_comm x v,hv]
  · intro v hv
    simp [C,coefficient,add_dotProduct,adj_tangent hx,smul_dotProduct,hv]

lemma C_block (ω : Angle) (s : ℝ) : skyBlock S.C ω s = adj (S.M ω s) := by
  have hx : sky ω ∈ S2 := nVec_dot_self _ _
  have F := axes_frame ω
  change block (axes ω) (S.C (s,sky ω)) = _
  rw [C,coefficient,lift_eq _ hx,block_add,block_smul,block_identity F]
  rw [sky,block_adjugate F,Raw.residue,block_sub,block_smul,block_identity F]
  change s • (1:M2) + adj (S.M ω s - s • (1:M2)) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj]


lemma C_rep (ω : Angle) (s : ℝ) :
    Represents (axes ω) (sky ω) (S.C (s,sky ω)) (S.M ω s) :=
  ⟨S.C_block ω s,fun i => (S.C_split (nVec_dot_self _ _) s).1 _ (Screen.tangent (axes_frame ω) i),
    fun i => (S.C_split (nVec_dot_self _ _) s).2 _ (Screen.tangent (axes_frame ω) i)⟩

lemma C_jet (ω : Angle) (s : ℝ) :
    Momentum.jet (axes ω) (sky ω) (fun x => S.C (s,x)) = S.D ω s := by
  have hq : ContDiff ℝ 1 S.E := S.frame_C1
  have hc : ContDiff ℝ 1 S.C := S.C_smooth
  have he := Angular.congr_cap (T := fun _ => s+1) (ω := ω) hc (Angular.cofactor_smooth hq)
    continuous_const (fun p _ => (S.C_block p s).trans (Angular.cofactor_block S.E p s).symm)
    (lt_add_one s)
  funext i
  have hh := congrFun he i
  rw [Angular.jet_raw hc ω s (S.C_split (nVec_dot_self _ _) s),Angular.cofactor_jet hq] at hh
  exact (congrArg adj hh).trans (adj_adj _)

end Sheet

namespace Exterior

variable {S : Sheet} (B : Exterior S)

lemma atlas_eq (s : ℝ) (x : V3) : B.atlas.C S.u s x = S.C (s,x) := by
  change (s+S.u x) • ContinuousLinearMap.id ℝ V3 + (B.coefficient (s,x) -
    S.u x • ContinuousLinearMap.id ℝ V3) + (S.coefficient (s,x) - B.coefficient (s,x)) =
    s • ContinuousLinearMap.id ℝ V3 + S.coefficient (s,x)
  rw [add_smul]
  abel

def free : Free where
  toComplete := S.complete
  atlas := B.atlas
  realize ω s _ := by
    change Represents (axes ω) (sky ω) (B.atlas.C S.u s (sky ω)) ((S.X ω).M s)
    rw [B.atlas_eq,S.X_M]
    exact S.C_rep ω s
  jet ω s _ := by
    have he : B.atlas.C S.u s = fun x => S.C (s,x) := funext (B.atlas_eq s)
    change Momentum.L (S.D ω s) = Momentum.L (Momentum.jet (axes ω) (sky ω) (B.atlas.C S.u s))
    rw [he,S.C_jet]

end Exterior

end Atom

end RN


end

end NullPenrose.ShearedFit
