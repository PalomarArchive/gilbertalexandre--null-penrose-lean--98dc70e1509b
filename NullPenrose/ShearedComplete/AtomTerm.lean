module

public import NullPenrose.ShearedComplete.AtomAmplitude

/-!
# Normalized moments across finitely many atom-free graphs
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


/-- One homogeneous angular correction over a bounded slab. No ordering or
transversality of the exceptional affine times is needed. -/
structure Term where
  A : Arg → ℝ → ℝ
  W : ℝ → ℝ → ℝ → ℝ
  n : ℕ
  R : ℝ
  hR : 0 ≤ R
  hA : ∀ z, First A.uncurry z
  finite : ∀ p, ∃ D : Set ℝ, D.Finite ∧ ∀ t ∈ Ioc 0 R, t ∉ D →
    ContDiffAt ℝ 2 A.uncurry (p,t)
  hW : ∀ {a y s}, Sub uncharged a y → 0 ≤ s →
    ContDiffAt ℝ 2 (fun z : Triple => W z.1 z.2.1 z.2.2) (a,y,s)
  degree : ∀ d p s, A (dilate d p) s = d^n * A p s
  bounded : ∀ l : ℝ, 0 < l → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a y s}, l ≤ a → Sub uncharged a y → 0 ≤ s → |W a y s| * (Real.sqrt y)^n ≤ C

namespace Term

variable (P : Term) {a s : ℝ} {p q : Arg}

def dens (a : ℝ) (p : Arg) (s : ℝ) := P.W a (impact p) s * P.A p s
def corr (a : ℝ) (p : Arg) := ∫ t in Ioc (0:ℝ) P.R, P.dens a p t

lemma smooth : ContDiff ℝ 1 P.A.uncurry := contDiff_iff_contDiffAt.mpr fun z => (P.hA z).smooth

lemma regular (h : Sub uncharged a (impact p)) (hs : 0 ≤ s) :
    First (fun z : (ℝ × Arg) × ℝ => P.dens z.1.1 z.1.2 z.2) ((a,p),s) := by
  have hw := (P.hW h hs).comp ((a,p),s)
    (show ContDiffAt ℝ 2 (fun z : (ℝ × Arg) × ℝ => (z.1.1,impact z.1.2,z.2)) ((a,p),s) from
      contDiffAt_fst.fst.prodMk ((smooth_impact.comp
        (contDiff_snd.comp contDiff_fst)).contDiffAt.prodMk contDiffAt_snd))
  exact (First.of_two hw).mul ((P.hA (p,s)).comp (f := fun z : (ℝ × Arg) × ℝ => (z.1.2,z.2)) (x := ((a,p),s))
    (First.of_two (contDiffAt_fst.snd.prodMk contDiffAt_snd)))


lemma smooth_corr (h : Sub uncharged a (impact p)) :
    ContDiffAt ℝ 2 P.corr.uncurry (a,p) := by
  apply Segment.smooth (p := (a,p)) (R := P.R) (f := fun (z : ℝ × Arg) t => P.dens z.1 z.2 t)
  filter_upwards [RN.Term.subnear h] with x hx
  obtain ⟨D,hD,ha⟩ := P.finite x.2
  refine ⟨fun s hs => P.regular hx hs.1,D,hD,?_⟩
  intro s hs hn
  have hw := (P.hW hx hs.1.le).comp (x,s)
    (show ContDiffAt ℝ 2 (fun z : (ℝ × Arg) × ℝ => (z.1.1,impact z.1.2,z.2)) (x,s) from
      contDiffAt_fst.fst.prodMk ((smooth_impact.comp
        (contDiff_snd.comp contDiff_fst)).contDiffAt.prodMk contDiffAt_snd))
  exact hw.mul ((ha s hs hn).comp (x,s) (contDiffAt_fst.snd.prodMk contDiffAt_snd))

lemma derivative (h : Sub uncharged a (impact p)) (q : Arg) :
    fderiv ℝ (P.corr a) p q = ∫ t in Ioc (0:ℝ) P.R, Tail.angular (P.dens a) p t q := by
  apply Segment.diff_eq
  filter_upwards [RN.Term.subnear_fixed h] with r hr s hs
  exact (P.regular hr hs.1).smooth.comp (r,s)
    (show ContDiffAt ℝ 1 (fun z : Arg × ℝ => ((a,z.1),z.2)) (r,s) by fun_prop)

lemma diff_dens (h : Sub uncharged a (impact p)) (hs : 0 ≤ s)
    (ho : p.2 ⬝ᵥ q.2 = 0) :
    Tail.angular (P.dens a) p s q = P.W a (impact p) s * Tail.angular P.A p s q := by
  have hw := (P.hW h hs).comp (impact p)
    (show ContDiffAt ℝ 2 (fun v => (a,v,s)) (impact p) by fun_prop)
  have hx := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp p
    (smooth_impact.differentiable (by norm_num) p).hasFDerivAt
  have hd := hx.mul (slice_diff P.smooth p s).hasFDerivAt
  have he := congrArg (fun L : Arg →L[ℝ] ℝ => L q) hd.fderiv
  refine he.trans ?_
  simp [impact_angular ho,Tail.angular]

end Term

end Atom

end RN


end

end NullPenrose.ShearedFit
