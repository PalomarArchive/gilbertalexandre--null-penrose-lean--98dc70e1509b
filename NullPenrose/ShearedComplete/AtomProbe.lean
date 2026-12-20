module

public import NullPenrose.ShearedComplete.AtomAtlas

/-!
# C² admissibility of the atom-free div-curl moments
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


namespace Band

variable (B : Band) {I : Arg → Endo →ₗ[ℝ] ℝ}

def amplitude (I : Arg → Endo →ₗ[ℝ] ℝ) (p : Arg) (s : ℝ) := I p (B.D (s,p.1))

lemma first (hi : ContDiff ℝ 2 (fun z : Arg × Endo => I z.1 z.2)) (z : Arg × ℝ) :
    First (B.amplitude I).uncurry z := by
  have he := (B.hD (z.2,z.1.1)).comp (f := fun p : Arg × ℝ => (p.2,p.1.1)) (x := z)
    (First.of_two (contDiffAt_snd.prodMk contDiffAt_fst.fst))
  exact (First.of_two hi.contDiffAt).comp
    ((First.of_two (f := @Prod.fst Arg ℝ) contDiffAt_fst).prodMk he)

lemma off (hi : ContDiff ℝ 2 (fun z : Arg × Endo => I z.1 z.2)) (p : Arg) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ t ∈ Ioc 0 B.R, t ∉ D →
      ContDiffAt ℝ 2 (B.amplitude I).uncurry (p,t) := by
  obtain ⟨Y,hY,hy⟩ := B.finite p.1
  refine ⟨Y,hY,fun t ht hn => ?_⟩
  have he := (hy _ ht hn).comp (p,t) (contDiffAt_snd.prodMk contDiffAt_fst.fst)
  exact hi.contDiffAt.comp (p,t) (contDiffAt_fst.prodMk he)


def termI (P : Probe) : Term where
  A := B.amplitude P.I
  W := isotropic uncharged
  n := 0
  R := B.R
  hR := B.positive.le
  hA := B.first P.hI
  finite := B.off P.hI
  hW h hs := h.normalize (F := kY uncharged) (h.smooth_kY hs)
  degree d p s := by rw [pow_zero,one_mul]; exact P.iD _ _ _
  bounded l hl := by
    have hm := length_pos (θ := uncharged) (one_div_pos.mpr (peak_pos uncharged))
    refine ⟨2 / (l * length uncharged 0),by positivity,?_⟩
    intro a y s ha h hs
    rw [pow_zero,mul_one]
    exact h.normalized_k hl ha hs

def termJ (P : Probe) : Term where
  A := B.amplitude P.J
  W := anisotropic uncharged
  n := 2
  R := B.R
  hR := B.positive.le
  hA := B.first P.hJ
  finite := B.off P.hJ
  hW h hs := h.normalize (F := hY uncharged) (h.smooth_hY hs)
  degree d p s := P.jD d p (B.D (s,p.1))
  bounded l hl := ⟨112/l,by positivity,fun ha h hs => h.normalized_h hl ha hs⟩

def correction (P : Probe) (a : ℝ) (p : Arg) :=
  (B.termI P).corr a p + (B.termJ P).corr a p

end Band


namespace Atlas

variable (A : Atlas)

def total (P : Probe) (a : ℝ) (p : Arg) :=
  P.center A.base a p + A.band.correction P a p

lemma admits (P : Probe) {l : ℝ} (hl : 0 < l) : Probe.Admits l (A.total P) := by
  exact Probe.Admits.add
    (Probe.Admits.add ((P.baseI A.base).kernel l) ((P.baseJ A.base).kernel l))
    (Probe.Admits.add ((A.band.termI P).kernel hl) ((A.band.termJ P).kernel hl))

lemma both_admit {l : ℝ} (hl : 0 < l) :
    ∃ m, 0 ≤ m ∧ ∃ F G : Kernel uncharged l m,
      F.Q = A.total Probe.trace ∧ G.Q = A.total Probe.twist := by
  obtain ⟨r,hr,R,hR⟩ := A.admits Probe.trace hl
  obtain ⟨i,_,I,hI⟩ := A.admits Probe.twist hl
  exact ⟨max r i,hr.trans (le_max_left _ _),R.enlarge (le_max_left _ _),
    I.enlarge (le_max_right _ _),hR,hI⟩

end Atlas

end Atom

end RN


end

end NullPenrose.ShearedFit
