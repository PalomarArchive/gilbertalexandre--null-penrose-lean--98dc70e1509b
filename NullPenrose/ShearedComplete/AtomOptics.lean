module

public import NullPenrose.ShearedComplete.AtomBalance

/-!
# Optical data on regular portions of a generator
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


namespace Raw

variable (R : Raw)

/-- The artificial marked point makes the first positive interval available
even on a generator with no actual positive graph time. -/
def marked (x : V3) := insert (1:ℝ) (R.cuts x ∩ Ioi 0)

lemma marked_finite (x : V3) : (R.marked x).Finite := ((R.finite x).inter_of_left _).insert 1

lemma avoids {x : V3} {s : ℝ} (hs : 0 < s) (hn : s ∉ R.marked x) : R.off (s,x) :=
  ⟨hs,fun h => hn (Or.inr ⟨h,hs⟩)⟩


lemma least (x : V3) :
    ∃ s ∈ R.marked x, 0 < s ∧ ∀ t ∈ R.marked x, s ≤ t := by
  obtain ⟨s,hs,hm⟩ := (R.marked_finite x).exists_minimal ⟨1,Or.inl rfl⟩
  refine ⟨s,hs,?_,fun t ht => le_of_not_gt fun h => h.not_ge (hm ht h.le)⟩
  rcases hs with h|h
  · rw [show s = 1 from h]
    exact one_pos
  exact h.2

def start (x : V3) := (R.least x).choose

end Raw

namespace Sheet

variable (S : Sheet) (ω : Angle) {s : ℝ}

lemma Mc (i j) : Continuous (fun s => S.M ω s i j) :=
  block_cont S.frame_C1.continuous ω i j

lemma Vc (i j) : Continuous (fun s => S.V ω s i j) :=
  block_cont (radial_cont S.frame_C1) ω i j

lemma dM (s : ℝ) (i j) : HasDerivAt (fun t => S.M ω t i j) (S.V ω s i j) s :=
  block_radial S.frame_C1 (axes ω) i j

lemma pair_cont : Continuous (fun s => pairing (S.M ω s) (S.V ω s)) :=
  ((cont_plus (S.Mc ω)).star.mul (cont_plus (S.Vc ω))).sub
    ((cont_minus (S.Mc ω)).star.mul (cont_minus (S.Vc ω)))


lemma exists_piece (ho : S.off (s,sky ω)) : ∃ P, Germ S.toRaw P (s,sky ω) :=
  S.germ (z := (s,sky ω)) (nVec_dot_self _ _) ho

lemma near {P : D2.Piece} (hg : Germ S.toRaw P (s,sky ω)) (ho : S.off (s,sky ω)) :
    ∀ᶠ t in 𝓝 s, Germ S.toRaw P (t,sky ω) ∧ P.Constraint ω t := by
  have h : ∀ᶠ z in 𝓝 (s,sky ω), Germ S.toRaw P z ∧ S.off z :=
    hg.near.and (S.off_open.mem_nhds ho)
  filter_upwards [(continuous_id'.prodMk continuous_const |>.tendsto s).eventually h] with t ht
  exact ⟨ht.1,(S.pointwise ht.1 ht.2).1⟩

lemma dV (ho : S.off (s,sky ω)) (i j) :
    HasDerivAt (fun t => S.V ω t i j) (S.N ω s i j) s := by
  obtain ⟨P,hg⟩ := S.exists_piece ω ho
  rw [hg.N]
  exact (P.dV ω s i j).congr_of_eventuallyEq ((S.near ω hg ho).mono fun _ ht =>
    congrArg (fun M : M2 => M i j) ht.1.V)

lemma twist (ho : S.off (s,sky ω)) : (pairing (S.M ω s) (S.V ω s)).im = 0 := by
  obtain ⟨P,hg⟩ := S.exists_piece ω ho
  rw [hg.M,hg.V]
  exact P.twist ω (S.pointwise hg ho).1


open scoped Classical in
/-- A representative of the focusing density. The finite exceptional set
carries no atom since the whole first jet of E is continuous. -/
def j (s : ℝ) := if S.off (s,sky ω) then S.focus ω s else 0

lemma j_eq {P : D2.Piece} (hg : Germ S.toRaw P (s,sky ω)) (ho : S.off (s,sky ω)) :
    S.j ω s = P.j ω s := by
  classical
  rw [j,ite_eq_left ho,Raw.focus,hg.M,hg.N]
  rfl

lemma j_nonneg (s : ℝ) : 0 ≤ S.j ω s := by
  classical
  by_cases ho : S.off (s,sky ω)
  · obtain ⟨P,hg⟩ := S.exists_piece ω ho
    rw [S.j_eq ω hg ho]
    exact (S.pointwise hg ho).1.convergence
  rw [j,ite_eq_right ho]

lemma twist_second (ho : S.off (s,sky ω)) :
    pairing (S.M ω s) (S.N ω s) = ((-(S.j ω s * (S.M ω s).det) : ℝ) : ℂ) := by
  obtain ⟨P,hg⟩ := S.exists_piece ω ho
  rw [hg.M,hg.N,S.j_eq ω hg ho]
  exact P.twist_second ω ((S.near ω hg ho).mono fun _ h => h.2)

end Sheet

end Atom

end RN


end

end NullPenrose.ShearedFit
