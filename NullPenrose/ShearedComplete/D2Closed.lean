module

public import NullPenrose.ShearedComplete.D2Criterion

/-!
# The one-sided values in the equality criterion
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

variable (R : Piece) (ω : Angle) {D : Set ℝ}

lemma A_cont (hD : ∀ s ∈ D, R.Constraint ω s) (i j : Fin 2) :
    ContinuousOn (fun s => R.A ω s i j) D := by
  have hh (k : Fin 2) : Continuous (fun s => adj (R.M ω s) k j) := by
    have hm := R.Mc ω
    fin_cases k <;> fin_cases j <;> simp only [adj,Matrix.of_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,Fin.zero_eta,Fin.mk_one] <;> fun_prop
  have he (s : ℝ) : R.A ω s i j =
      (R.M ω s).det⁻¹ * (∑ k, R.V ω s i k * adj (R.M ω s) k j) := by
    rw [A,inverse,Matrix.mul_smul,← Matrix.mul_apply]
    rfl
  simp only [he]
  exact ((R.det_cont ω).continuousOn.inv₀ (fun t ht => (hD _ ht).orientation.ne')).mul
    (continuousOn_finsetSum _ fun k _ => ((R.Vc ω i k).mul (hh k)).continuousOn)

lemma c_cont : Continuous (fun s => P (R.M ω s) (R.v ω s)) := by
  have hw (i) : Continuous (fun t => R.v ω t i) :=
    (R.connection.continuous.comp (continuous_id.prodMk continuous_const)).dotProduct
      continuous_const
  have hm := R.Mc ω
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((hm 1 1).mul (hw 0)).sub ((hm 1 0).mul (hw 1))
  exact ((hm 0 0).mul (hw 1)).sub ((hm 0 1).mul (hw 0))


def target (N : Beam) (a s : ℝ) : Plane :=
  N.ρ s • ((1/2:ℝ) • N.Xvec s - Turn.matrix a (R.A ω s) *ᵥ N.Uvec s)

lemma target_cont (N : Beam) (a : ℝ) (hd : D ⊆ Ici 0) (hD : ∀ s ∈ D, R.Constraint ω s) :
    ContinuousOn (R.target ω N a) D := by
  have ha (i j) : ContinuousOn (fun s => Turn.matrix a (R.A ω s) i j) D := by
    simp only [Turn.matrix,Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun k _ =>
      (continuousOn_finsetSum _ fun l _ =>
        continuousOn_const.mul (R.A_cont ω hD l k)).mul continuousOn_const
  have hx : ContinuousOn N.Xvec D := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact continuousOn_const.mul (N.h.k_cont.mono hd)
    exact continuousOn_const
  have hv : ContinuousOn (fun s => Turn.matrix a (R.A ω s) *ᵥ N.Uvec s) D :=
    continuousOn_pi.mpr fun i => continuousOn_finsetSum Finset.univ fun j _ =>
      (ha i j).mul ((N.Uvec_cont j).mono hd)
  exact (N.ρ_cont.mono hd).smul (((continuousOn_const (c := (1/2:ℝ))).smul hx).sub hv)

def Exact (N : Beam) (a s : ℝ) :=
  R.j ω s = 0 ∧ R.e (s,sky ω) = 0 ∧ R.J ω s = 0 ∧
    Turn.vec a (P (R.M ω s) (R.v ω s)) = R.target ω N a s

lemma exact_closure (N : Beam) (a : ℝ) {U : Set ℝ}
    (hd : D ⊆ Ici 0) (hD : ∀ s ∈ D, R.Constraint ω s)
    (hu : U ⊆ D) (hc : D ⊆ closure U) (he : ∀ s ∈ U, R.Exact ω N a s) :
    ∀ s ∈ D, R.Exact ω N a s := by
  have hj : ContinuousOn (R.j ω) D := fun s hs =>
    (R.focus_cont ω (hD s hs)).continuousWithinAt
  have hJ : Continuous (R.J ω) := continuous_pi fun _ =>
    (R.current.comp (continuous_id.prodMk continuous_const)).dotProduct continuous_const
  have hE : Continuous (fun s => R.e (s,sky ω)) :=
    R.energy.comp (continuous_id.prodMk continuous_const)
  have hl := (vec_continuous a).comp (R.c_cont ω)
  intro s hs
  exact ⟨EqOn.of_subset_closure (fun _ ht => (he _ ht).1) hj continuousOn_const hu hc hs,
    EqOn.of_subset_closure (fun _ ht => (he _ ht).2.1) hE.continuousOn continuousOn_const hu hc hs,
    EqOn.of_subset_closure (fun _ ht => (he _ ht).2.2.1) hJ.continuousOn continuousOn_const hu hc hs,
    EqOn.of_subset_closure (fun _ ht => (he _ ht).2.2.2) hl.continuousOn
      (R.target_cont ω N a hd hD) hu hc hs⟩

end Piece


namespace Datum

variable (S : Datum) (Z : Test uncharged) (ω : Angle)

lemma piece_exact (s : ℝ) :
    (S.piece ω s).Exact ω (S.complete.beam Z ω) (Z.angle ω) s ↔
    (S.X ω).j s = 0 ∧ S.complete.e (s,sky ω) = 0 ∧ S.complete.mixed ω s = 0 ∧
      S.complete.Aligned Z ω s := by
  simp only [Complete.Aligned,Beam.target,Beam.Vvec,Complete.connection,S.complete.beam_A,
    show S.complete.X = S.X from rfl,S.X_M,S.X_A]
  rfl

def Rigidity :=
  let N := S.complete.beam Z ω
  N.moment = 0 ∧ N.MatchedJacobi ∧
    (∀ s ∈ Icc 0 (S.T (sky ω)), S.inside.Exact ω N (Z.angle ω) s) ∧
    ∀ s ∈ Ici (S.T (sky ω)), S.outside.Exact ω N (Z.angle ω) s


lemma traces : S.equality Z ω ↔ S.Rigidity Z ω := by
  have hp := S.time_pos ω
  constructor
  · rintro ⟨hm,hj,he⟩
    refine ⟨hm,hj,?_,?_⟩
    · apply S.inside.exact_closure ω _ _ Icc_subset_Ici_self (S.lower ω)
        Ioo_subset_Icc_self (closure_Ioo hp.ne).ge
      intro s hs
      have hh := (S.piece_exact Z ω s).mpr (he s hs.1 hs.2.ne)
      rw [S.piece_left hs.2.le] at hh
      exact hh
    apply S.outside.exact_closure ω _ _ (Ici_subset_Ici.mpr hp.le) (S.upper ω)
      Ioi_subset_Ici_self (closure_Ioi _).ge
    intro s hs
    have hh := (S.piece_exact Z ω s).mpr (he s (hp.trans hs) (ne_of_gt hs))
    rw [S.piece_right hs] at hh
    exact hh
  rintro ⟨hm,hj,hi,ho⟩
  refine ⟨hm,hj,fun s hs hn => (S.piece_exact Z ω s).mp ?_⟩
  rcases lt_or_gt_of_ne hn with h|h
  · rw [S.piece_left h.le]
    exact hi s ⟨hs.le,h.le⟩
  rw [S.piece_right h]
  exact ho s h.le

end Datum

end D2

end RN


end

end NullPenrose.ShearedFit
