module

public import NullPenrose.Characteristic.ImmersionNull

/-!
# Dominant flux and the dual causal cone in an arbitrary chart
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

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- A null frame fixes the orientation of both lightlike normals.
A causal vector can be zero. -/
def Causal (M : Ambient E) (y l n a : E) :=
  M.g y a a ≤ 0 ∧ M.g y l a ≤ 0 ∧ M.g y n a ≤ 0

lemma cone_bound {a b c d u v x y : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0) (hd : d ≤ 0)
    (hu : u^2 + v^2 ≤ 2*a*b) (hv : x^2 + y^2 ≤ 2*c*d) :
    u*x + v*y - a*d - b*c ≤ 0 := by
  have h₁ := mul_le_mul hu hv (by positivity) (by nlinarith)
  have h₂ : (u*x + v*y)^2 ≤ (a*d + b*c)^2 := by
    nlinarith only [h₁,sq_nonneg (u*y-v*x),sq_nonneg (a*d-b*c)]
  have hh := le_of_sq_le_sq h₂ (add_nonneg (mul_nonneg_of_nonpos_of_nonpos ha hd)
    (mul_nonneg_of_nonpos_of_nonpos hb hc))
  linarith

namespace Basis4.Valid
variable [FiniteDimensional ℝ E] {T : Basis4 E} {M : Ambient E} {y : E}

lemma pair_nonpos (H : T.Valid M y) (hd : Module.finrank ℝ E = 4)
    {a b : E} (ha : Causal M y T.l T.n a) (hb : Causal M y T.l T.n b) :
    M.g y a b ≤ 0 := by
  have h (v : E) (hv : Causal M y T.l T.n v) :
      M.g y v T.u ^ 2 + M.g y v T.v ^ 2 ≤ 2 * M.g y v T.l * M.g y v T.n := by
    have hw := hv.1
    rw [← H.contract_pair hd v v,contract] at hw
    linarith
  rw [← H.contract_pair hd a b,contract]
  exact cone_bound ((M.symm ..).trans_le ha.2.1) ((M.symm ..).trans_le ha.2.2)
    ((M.symm ..).trans_le hb.2.1) ((M.symm ..).trans_le hb.2.2) (h a ha) (h b hb)

end Basis4.Valid

namespace Cylinder

variable (S : Cylinder E) (M : Ambient E)
def frame (z : Base) (u v : V3) : Basis4 E :=
  ⟨S.L z,S.n z,S.angular z u,S.angular z v⟩

lemma frame_eq (z : Base) (u v : V3) :
    S.extend.frame (atH z) (horizontal u) (horizontal v) = S.frame z u v := by
  rw [Map4.frame,S.generator,S.transverse,S.screen,S.screen]
  rfl

/-- The original one-generator dominant energy condition. The flux J is
the vector obtained by raising the first contraction and reversing sign. -/
def DominantAt (ν : ℝ) (z : Base) :=
  ∀ u v, u ⬝ᵥ z.2 = 0 → v ⬝ᵥ z.2 = 0 → (S.frame z u v).Valid M (S.e z) →
    ∃ J, Causal M (S.e z) (S.L z) (S.n z) J ∧ ∀ a,
      M.g (S.e z) J a = -(S.frame z u v).einstein M ν (S.e z) (S.L z) a

end Cylinder

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
