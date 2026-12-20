module

public import NullPenrose.Characteristic.CoordinateTetrad

/-!
# Riemann and Einstein tensor in an arbitrary null tetrad

The normal kernel terms in the ambient Hessian are expressed through
the lower Koszul symbol. Only the inverse metric contraction uses the
choice of null tetrad.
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

open Gaussian.Normal (N)

namespace Raw

structure Split (M : Raw) (y : Event) : Prop where
  hx : y.2.2 ∈ S2
  hl : ∀ a, M.g y ell a = -a.2.1
  hn : ∀ a, M.g y other a = -a.1

variable (M : Raw)

def lowerForm (y a b : Event) : Event →ₗ[ℝ] ℝ where
  toFun := M.K y a b
  map_add' := by
    intro c e
    simp only [K,d,map_add,add_apply]
    ring
  map_smul' := by
    intro r c
    simp only [K,d,map_smul,smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

lemma compatible (y a b c : Event) :
    M.K y a b c + M.K y a c b = M.d y a b c := by
  rw [K,K,M.d_symm _ a c b]
  ring

def naive (y a b c e : Event) :=
  (M.dd y a c b e + M.dd y b e a c - M.dd y a e b c - M.dd y b c a e) / 2

namespace Split

variable {M} {y : Event} (H : M.Split y)
include H

lemma angular (a b : Event) : M.g y (horizontal a.2.2) b = M.Q y a b := by
  conv_lhs => rw [decomp b]
  simp only [Q,map_add,map_smul,smul_eq_mul,M.symm y (horizontal a.2.2) ell,
    M.symm y (horizontal a.2.2) other,H.hl,H.hn]
  simp [horizontal]

lemma lower_normal {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :
    M.K y a b (N y) = - M.Q y a b - M.d y (N y) a b / 2 := by
  rw [K,M.d_symm _ a b,M.d_symm _ b a,N,M.d_normal H.hx ha,M.d_normal H.hx hb,
    H.angular,H.angular,M.Q_symm _ b a]
  ring

end Split

end Raw

namespace Tetrad

variable (T : Tetrad) (M : Raw)

def R (y a b c e : Event) :=
  (M.G y a c b e + M.G y b e a c - M.G y a e b c - M.G y b c a e) / 2 +
  (inner b c * M.Q y a e - inner a c * M.Q y b e +
    inner a e * M.Q y b c - inner b e * M.Q y a c) +
  T.contract (M.K y a c) (M.K y b e) - T.contract (M.K y b c) (M.K y a e)

def ricci (y a b : Event) :=
  T.R M y T.u a b T.u + T.R M y T.v a b T.v -
    T.R M y T.l a b T.n - T.R M y T.n a b T.l

def scalar (y : Event) :=
  T.ricci M y T.u T.u + T.ricci M y T.v T.v -
    T.ricci M y T.l T.n - T.ricci M y T.n T.l

def einstein (ν : ℝ) (y a b : Event) :=
  T.ricci M y a b - (T.scalar M y / 2 + 3 * ν) * M.g y a b

def standard (u v : Event) : Tetrad := ⟨ell,other,u,v⟩

def map (L : Event → Event) : Tetrad := ⟨L T.l,L T.n,L T.u,L T.v⟩

lemma R_standard (y u v a b c e : Event) :
    (standard u v).R M y a b c e = M.R y u v a b c e := (M.R_formula ..).symm

lemma R_normal {y : Event} (hs : M.Split y) {a b c e : Event}
    (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) (hc : Tan y.2.2 c) (he : Tan y.2.2 e) :
    T.R M y a b c e = M.naive y a b c e +
      inner b e * M.K y a c (N y) + inner a c * M.K y b e (N y) -
      inner a e * M.K y b c (N y) - inner b c * M.K y a e (N y) +
      T.contract (M.K y a c) (M.K y b e) - T.contract (M.K y b c) (M.K y a e) := by
  rw [hs.lower_normal ha hc,hs.lower_normal hb he,hs.lower_normal hb hc,hs.lower_normal ha he]
  unfold R Raw.G Raw.naive N
  ring

lemma ricci_standard (y u v a b : Event) :
    (standard u v).ricci M y a b = M.ricci y u v a b := by
  simp only [ricci,R_standard]
  rfl

lemma scalar_standard (y u v : Event) : (standard u v).scalar M y = M.scalar y u v := by
  simp only [scalar,ricci_standard]
  rfl

lemma einstein_standard (ν : ℝ) (y u v a b : Event) :
    (standard u v).einstein M ν y a b = M.einstein ν y u v a b := by
  rw [einstein,ricci_standard,scalar_standard]
  rfl

end Tetrad

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
