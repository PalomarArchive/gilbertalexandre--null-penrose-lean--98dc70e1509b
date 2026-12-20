module

public import NullPenrose.ShearedComplete.AtomExterior

/-!
# Factorizing the sphere cofactor without a differentiable second jet at the graphs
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

def coefficient (z : Base) := Tensor.adjugate z.2 (lift S.residue z)

def C (z : Base) := z.1 • ContinuousLinearMap.id ℝ V3 + S.coefficient z

lemma residue_first (z : Base) : First S.residue z := by
  have h : ContDiff ℝ 2 (fun q : Endo × ℝ =>
      q.1 - q.2 • ContinuousLinearMap.id ℝ V3) :=
    contDiff_fst.sub (contDiff_snd.smul contDiff_const)
  exact (First.of_two h.contDiffAt).comp ((S.frame z).prodMk (First.of_two contDiffAt_fst))

lemma lift_first (z : Base) : First (lift S.residue) z := by
  have h : ContDiff ℝ 2 (fun q : ℝ × Endo => q.1 • q.2) :=
    contDiff_fst.smul contDiff_snd
  have hn : ContDiff ℝ 2 (fun p : Base => (p.1,normal p.2)) :=
    contDiff_fst.prodMk ((normal_smooth.of_le (by norm_num)).comp contDiff_snd)
  have hf := (S.residue_first (z.1,normal z.2)).comp
    (f := fun p : Base => (p.1,normal p.2)) (x := z) (First.of_two hn.contDiffAt)
  exact (First.of_two h.contDiffAt).comp
    ((First.of_two ((cut_smooth.of_le (by norm_num)).comp contDiff_snd).contDiffAt).prodMk hf)

lemma first_apply {F : Base → Endo} {G : V3 × Endo → Endo} {z : Base}
    (hg : ContDiff ℝ 2 G) (hf : First F z) :
    First (fun p => G (p.2,F p)) z :=
  (First.of_two hg.contDiffAt).comp ((First.of_two contDiffAt_snd).prodMk hf)

lemma smooth_apply {F : Base → Endo} {G : V3 × Endo → Endo} {z : Base}
    (hg : ContDiff ℝ 2 G) (hf : ContDiffAt ℝ 2 F z) :
    ContDiffAt ℝ 2 (fun p => G (p.2,F p)) z :=
  hg.contDiffAt.comp z (contDiffAt_snd.prodMk hf)

lemma coefficient_first (z : Base) : First S.coefficient z := by
  have h : ContDiff ℝ 2 (fun p : V3 × Endo => Tensor.adjugate p.1 p.2) :=
    smooth_adjugate contDiff_fst contDiff_snd
  exact first_apply h (S.lift_first z)

lemma C_smooth : ContDiff ℝ 1 S.C :=
  (contDiff_fst.smul contDiff_const).add
    (contDiff_iff_contDiffAt.mpr fun z => (S.coefficient_first z).smooth)


lemma coefficient_off {s : ℝ} {x : V3} (hs : 0 < s) (hn : s ∉ S.cuts (normal x)) :
    ContDiffAt ℝ 2 S.coefficient (s,x) := by
  have hh : ContDiffAt ℝ 2 (lift S.residue) (s,x) :=
    lift_smooth_at (by norm_num) fun hx =>
      (S.residue_smooth (z := (s,normal x)) hx ⟨hs,hn⟩).of_le (by norm_num)
  have h : ContDiff ℝ 2 (fun p : V3 × Endo => Tensor.adjugate p.1 p.2) :=
    smooth_adjugate contDiff_fst contDiff_snd
  exact smooth_apply h hh

end Sheet


namespace Exterior

variable {S : Sheet} (B : Exterior S)

def coefficient (z : Base) := Tensor.adjugate z.2 (B.field z)

lemma coefficient_smooth : ContDiff ℝ 2 B.coefficient :=
  smooth_adjugate contDiff_snd (B.smooth.of_le (by norm_num))

lemma controlled_coeff : Controlled (fun s x => B.coefficient (s,x)) :=
  D2.Datum.adj_controlled B.controlled

def base : Residual :=
  Residual.ofControlled ((Controlled.static
    (show ContDiff ℝ 2 (fun p : Endo × ℝ => p.1 - p.2 • ContinuousLinearMap.id ℝ V3) from
      contDiff_fst.sub (contDiff_snd.smul contDiff_const))).comp
    (B.controlled_coeff.prod (Controlled.static S.delay)))

def band : Band where
  D z := S.coefficient z - B.coefficient z
  R := B.L+1
  positive := zero_lt_one.trans_le (B.lower.trans (le_add_of_nonneg_right one_pos.le))
  zero s hs x := by
    rw [coefficient,field,B.clock_eq hs]
    exact sub_self _
  hD z := by
    have h : ContDiff ℝ 2 (fun p : Endo × Endo => p.1 - p.2) := contDiff_fst.sub contDiff_snd
    exact (First.of_two h.contDiffAt).comp
      ((S.coefficient_first z).prodMk (First.of_two B.coefficient_smooth.contDiffAt))
  finite x := ⟨_,S.finite (normal x),fun s hs hn =>
    (S.coefficient_off hs.1 hn).sub B.coefficient_smooth.contDiffAt⟩

def atlas : Atlas := ⟨B.base,B.band⟩

end Exterior

end Atom

end RN


end

end NullPenrose.ShearedFit
