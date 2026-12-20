module

public import NullPenrose.Characteristic.MaxwellVolume

/-!
# Hodge dual in every null tetrad

The source assumes duality in a single oriented basis. Double
contraction with the four-volume supplies the six complementary
components in any other null basis, with one common orientation sign.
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

namespace EM

namespace TwoForm

variable (W U : TwoForm)

def DualAt (M : Raw) (y : Event) : Prop :=
  ∃ S : Tetrad, S.Valid M y ∧ ∀ a b, Tan y.2.2 a → Tan y.2.2 b →
    U.F y a b = W.dual S M y a b

structure Complement (T : Tetrad) (y : Event) (σ : ℝ) : Prop where
  unit : σ ^ 2 = 1
  ln : U.F y T.l T.n = σ * W.F y T.u T.v
  uv : U.F y T.u T.v = -σ * W.F y T.l T.n
  lu : U.F y T.l T.u = σ * W.F y T.l T.v
  lv : U.F y T.l T.v = -σ * W.F y T.l T.u
  nu : U.F y T.n T.u = -σ * W.F y T.n T.v
  nv : U.F y T.n T.v = σ * W.F y T.n T.u

variable {W U} {T : Tetrad} {M : Raw} {y : Event}

theorem DualAt.complement (h : W.DualAt U M y) (ht : T.Valid M y) :
    ∃ σ, W.Complement U T y σ := by
  obtain ⟨S,hs,hh⟩ := h
  have hd {a b : Event} (ha : Tan y.2.2 a) (hb : Tan y.2.2 b) :=
    (hh _ _ ha hb).trans (W.minors a b hs ht)
  refine ⟨_,hs.orientation ht,?_,?_,?_,?_,?_,?_⟩
  · rw [hd ht.hl ht.hn]
    simp [S.dup13,S.dup23]
  · rw [hd ht.hu ht.hv]
    simp only [S.dup13,S.dup14,S.dup24,zero_mul]
    rw [S.swap13,S.swap24]
    ring
  · rw [hd ht.hl ht.hu]
    simp only [S.dup13,S.dup23,S.dup24,zero_mul]
    rw [S.swap23]
    ring
  · rw [hd ht.hl ht.hv]
    simp only [S.dup13,S.dup24,zero_mul]
    rw [S.swap23,S.swap34]
    ring
  · rw [hd ht.hn ht.hu]
    simp only [S.dup13,S.dup14,S.dup23,S.dup24,zero_mul]
    rw [S.swap13,S.swap23]
    ring
  · rw [hd ht.hn ht.hv]
    simp only [S.dup13,S.dup14,S.dup24,zero_mul]
    rw [S.swap13,S.swap23,S.swap34]
    ring

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
