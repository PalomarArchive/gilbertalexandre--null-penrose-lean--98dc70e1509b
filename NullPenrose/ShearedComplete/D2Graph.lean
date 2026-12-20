module

public import NullPenrose.ShearedComplete.D2Data

/-!
# Angular transmission from the three geometric traces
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


open Angular

namespace Piece

variable (P : Piece) {T : V3 → ℝ} (ω : Angle)

def pulled (T : V3 → ℝ) (z : Base) := P.E (T z.2,z.2)

lemma pulled_smooth (ht : ContDiff ℝ 2 T) : ContDiff ℝ 1 (P.pulled T) :=
  (P.frame.of_le (by norm_num)).comp
    (((ht.of_le (by norm_num)).comp contDiff_snd).prodMk contDiff_snd)

lemma pulling (ht : ContDiff ℝ 2 T) (i : Fin 2) :
    angularJet (P.pulled T) ω 0 i =
      P.D ω (T (sky ω)) i + slope T ω i • P.V ω (T (sky ω)) := by
  let x := sky ω
  let v := axes ω i
  let t := T x
  let c := slope T ω i
  have he : ContDiff ℝ 1 P.E := P.frame.of_le (by norm_num)
  have hf := (smooth he).differentiable one_ne_zero (t,x)
  have hd := (ht.differentiable (by norm_num) x).hasFDerivAt.prodMk
    (hasFDerivAt_id (𝕜 := ℝ) x)
  have hh := (hf.hasFDerivAt.comp (f := fun y => (T y,id y)) x hd).fderiv
  have hg : fderiv ℝ (fun y => Angular.restrict (P.pulled T) (0,y)) x v =
      fderiv ℝ (Angular.restrict P.E) (t,x) (c,v) :=
    congrArg (fun u : V3 →L[ℝ] Endo => u v) hh
  change block (axes ω) (fderiv ℝ (fun y => Angular.restrict (P.pulled T) (0,y)) x v) =
    angularJet P.E ω t i + c • P.V ω t
  rw [hg,show (c,v) = ((0,v):Base) + c • ((1,0):Base) by simp,
    map_add,map_smul,block_add,block_smul,angular_deriv_eq he]
  have hv : block (axes ω) (fderiv ℝ (Angular.restrict P.E) (t,x) (1,0)) = P.V ω t := by
    change skyBlock (radial (Angular.restrict P.E)) ω t = _
    rw [radial_restrict he,Angular.block_eq]
    rfl
  rw [hv]
  rfl

end Piece


lemma flux_graph (M B : M2) (D : Jet) (w q : Plane) :
    L D - P M w = L (fun i => D i + q i • (M * B)) -
      B.trace • P M q - P M (w - Bᵀ *ᵥ q) := by
  ext i
  fin_cases i <;>
    simp [L,P,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

namespace Piece

def flux (P : Piece) (ω : Angle) (s : ℝ) :=
  L (P.D ω s) - Momentum.P (P.M ω s) (P.v ω s)

lemma flux_eq (P : Piece) {T : V3 → ℝ} (ω : Angle) (ht : ContDiff ℝ 2 T)
    (h : P.Constraint ω (T (sky ω))) :
    P.flux ω (T (sky ω)) = L (angularJet (P.pulled T) ω 0) -
      (P.B ω (T (sky ω))).trace • Momentum.P (P.M ω (T (sky ω))) (slope T ω) -
        Momentum.P (P.M ω (T (sky ω))) (graph P T ω) := by
  have hv : P.M ω (T (sky ω)) * P.B ω (T (sky ω)) = P.V ω (T (sky ω)) := by
    rw [B,← Matrix.mul_assoc,inverse_right _ h.orientation.ne',Matrix.one_mul]
  rw [flux,flux_graph _ (P.B ω (T (sky ω))) _ _ (slope T ω),hv,
    ← show angularJet (P.pulled T) ω 0 = _ from funext (P.pulling ω ht)]
  rfl

end Piece


namespace Datum

variable (S : Datum) (ω : Angle)

lemma graph_derivatives :
    angularJet (S.inside.pulled S.T) ω 0 = angularJet (S.outside.pulled S.T) ω 0 :=
  congr_cap (T := fun _ => 1) (ω := ω)
    (S.inside.pulled_smooth S.time) (S.outside.pulled_smooth S.time)
    continuous_const (fun η _ => (S.transmission η).coframe) zero_lt_one

/-- The angular derivative jump and the normal connection jump cancel
even when the second fundamental forms have different shears. -/
theorem flux_match :
    S.inside.flux ω (S.T (sky ω)) = S.outside.flux ω (S.T (sky ω)) := by
  rw [S.inside.flux_eq ω S.time (S.lower _ _ ⟨(S.time_pos ω).le,le_rfl⟩),
    S.outside.flux_eq ω S.time (S.upper _ _ le_rfl),S.graph_derivatives,
    (S.transmission ω).coframe,(S.transmission ω).expansion,(S.transmission ω).connection]

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
