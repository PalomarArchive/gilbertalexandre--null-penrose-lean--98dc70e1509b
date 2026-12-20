module

public import NullPenrose.Characteristic.GaussianKoszul

/-!
# Full Riemann tensor in the product background

Use the curvature convention R(a,b)c = ∇ₐ∇ᵦc − ∇ᵦ∇ₐc − ∇_[a,b]c.
The lower Christoffel symbols are raised in an orthonormal screen
and a null pair. The tensor uses all second derivatives of the metric,
including the transverse ones.
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

def inner (a b : Event) := a.2.2 ⬝ᵥ b.2.2

lemma inner_symm (a b : Event) : inner a b = inner b a := dotProduct_comm _ _

namespace Raw

variable (M : Raw)

def Q (y a b : Event) := M.g y (horizontal a.2.2) (horizontal b.2.2)

def G (y a b c e : Event) :=
  M.dd y a b c e - inner a b * M.d y (horizontal y.2.2) c e

lemma Q_symm (y a b : Event) : M.Q y a b = M.Q y b a := M.symm ..
lemma G_symm (y a b c e : Event) : M.G y a b c e = M.G y b a c e := by
  rw [G, G, M.dd_comm, inner_symm]
lemma G_symm' (y a b c e : Event) : M.G y a b c e = M.G y a b e c := by
  rw [G, G, M.dd_symm, M.d_symm]
lemma K_symm (y a b c : Event) : M.K y a b c = M.K y b a c := by
  rw [K, K, M.d_symm y c, add_comm]

/-- Inner product of two lower Christoffel symbols with the inverse metric.
The last two arguments of the null tetrad are denoted by u and v. -/
def contraction (y u v a b c e : Event) : ℝ :=
  M.K y a b u * M.K y c e u + M.K y a b v * M.K y c e v -
    M.K y a b ell * M.K y c e other - M.K y a b other * M.K y c e ell

def term (y u v a b c e : Event) : ℝ :=
  (M.G y a b c e + M.contraction y u v a b c e) / 2 - inner a b * M.Q y c e

lemma contraction_flip (y u v a b c e : Event) :
    M.contraction y u v a b c e = M.contraction y u v c e a b := by
  unfold contraction
  ring

lemma term_symm (y u v a b c e : Event) :
    M.term y u v a b c e = M.term y u v b a c e := by
  simp only [term, M.G_symm y a b, inner_symm a b, contraction, M.K_symm y a b]

lemma term_symm' (y u v a b c e : Event) :
    M.term y u v a b c e = M.term y u v a b e c := by
  simp only [term, M.G_symm' y a b c, M.Q_symm y c e, contraction, M.K_symm y c e]

def R (y u v a b c e : Event) : ℝ :=
  M.term y u v a c b e + M.term y u v b e a c -
    M.term y u v a e b c - M.term y u v b c a e

lemma R_skew (y u v a b c e : Event) :
    M.R y u v a b c e = -M.R y u v b a c e := by
  unfold R
  ring

lemma R_skew' (y u v a b c e : Event) :
    M.R y u v a b c e = -M.R y u v a b e c := by
  unfold R
  ring

lemma R_flip (y u v a b c e : Event) :
    M.R y u v a b c e = M.R y u v c e a b := by
  rw [R, R, M.term_symm _ _ _ a c, M.term_symm _ _ _ b e, M.term_symm _ _ _ a e,
    M.term_symm _ _ _ b c, M.term_symm' _ _ _ c a b e, M.term_symm' _ _ _ e b a c,
    M.term_symm' _ _ _ e a b c, M.term_symm' _ _ _ c b a e]
  ring

lemma R_first (y u v a b c : Event) : M.R y u v a a b c = 0 := by
  linarith only [M.R_skew y u v a a b c]

lemma R_last (y u v a b c : Event) : M.R y u v a b c c = 0 := by
  linarith only [M.R_skew' y u v a b c c]

lemma R_formula (y u v a b c e : Event) :
    M.R y u v a b c e =
      (M.G y a c b e + M.G y b e a c - M.G y a e b c - M.G y b c a e) / 2 +
      (inner b c * M.Q y a e - inner a c * M.Q y b e +
        inner a e * M.Q y b c - inner b e * M.Q y a c) +
      M.contraction y u v a c b e - M.contraction y u v b c a e := by
  unfold R term
  rw [M.contraction_flip _ _ _ b e, M.contraction_flip _ _ _ a e]
  ring

/-- Signature (−,+,+,+), with g(ℓ,n) = −1. -/
def ricci (y u v a b : Event) : ℝ :=
  M.R y u v u a b u + M.R y u v v a b v -
    M.R y u v ell a b other - M.R y u v other a b ell

def scalar (y u v : Event) : ℝ :=
  M.ricci y u v u u + M.ricci y u v v v -
    M.ricci y u v ell other - M.ricci y u v other ell

def einstein (ν : ℝ) (y u v a b : Event) : ℝ :=
  M.ricci y u v a b - (M.scalar y u v / 2 + 3 * ν) * M.g y a b

lemma ricci_symm (y u v a b : Event) :
    M.ricci y u v a b = M.ricci y u v b a := by
  have hs (t s : Event) : M.R y u v t a b s = M.R y u v s b a t := by
    rw [M.R_flip, M.R_skew _ _ _ b s, M.R_skew' _ _ _ s b t a, neg_neg]
  rw [ricci, ricci, hs, hs v v, hs ell, hs other]
  ring

lemma R_linear (y u v a b c p e : Event) (r : ℝ) :
    M.R y u v a b (r • c + p) e = r * M.R y u v a b c e + M.R y u v a b p e := by
  have h₂ (s t f : Event) :
      M.term y u v t (r • c + p) s f = r * M.term y u v t c s f + M.term y u v t p s f := by
    have hk (i : Event) : M.K y t (r • c + p) i = r * M.K y t c i + M.K y t p i := by
      simp only [K, d, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    simp only [term, contraction, hk, G, dd, inner, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      add_apply, smul_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have h₃ (s t f : Event) :
      M.term y u v s f t (r • c + p) = r * M.term y u v s f t c + M.term y u v s f t p := by
    have hk (i : Event) : M.K y t (r • c + p) i = r * M.K y t c i + M.K y t p i := by
      simp only [K, d, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      ring
    simp only [term, contraction, hk, G, dd, d, Q, Prod.snd_add, Prod.smul_snd,
      horizontal_add, horizontal_smul, map_add, map_smul, smul_eq_mul]
    ring
  simp only [R, h₂, h₃]
  ring

lemma ricci_linear (y u v a b c : Event) (r : ℝ) :
    M.ricci y u v a (r • b + c) = r * M.ricci y u v a b + M.ricci y u v a c := by
  simp only [ricci, M.R_linear]
  ring

lemma einstein_linear (ν : ℝ) (y u v a b c : Event) (r : ℝ) :
    M.einstein ν y u v a (r • b + c) =
      r * M.einstein ν y u v a b + M.einstein ν y u v a c := by
  simp only [einstein, M.ricci_linear, map_add, map_smul, smul_eq_mul]
  ring

lemma einstein_split (ν : ℝ) (y u v a : Event) :
    M.einstein ν y u v ell a = a.1 * M.einstein ν y u v ell ell +
      a.2.1 * M.einstein ν y u v ell other +
      M.einstein ν y u v ell (horizontal a.2.2) := by
  conv_lhs => rw [decomp a, add_assoc, M.einstein_linear, M.einstein_linear]
  rw [add_assoc]

end Raw

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
