module

public import NullPenrose.Characteristic.CoordinateEinstein
public import NullPenrose.Characteristic.CoordinateExpansion

/-!
# Ambient Lorentz metrics and curvature in unrestricted spacetime coordinates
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


/-- Arbitrary ambient coordinates. Signature will be certified by a null
tetrad along the cylinder. No null gauge is demanded of these coordinates. -/
structure Ambient (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  regular : ContDiff ℝ 6 g
  symm : ∀ y a b, g y a b = g y b a

namespace Ambient
variable (M : Ambient E)

def d (y a b c : E) := fderiv ℝ M.g y a b c
def dd (y a b c e : E) := fderiv ℝ (fderiv ℝ M.g) y a b c e

def K (y a b c : E) := (M.d y a b c + M.d y b a c - M.d y c a b) / 2

def naive (y a b c e : E) :=
  (M.dd y a c b e + M.dd y b e a c - M.dd y a e b c - M.dd y b c a e) / 2

lemma smooth : ContDiff ℝ 2 M.g := M.regular.of_le (by norm_num)
lemma smooth_d : ContDiff ℝ 1 (fderiv ℝ M.g) := M.smooth.fderiv_right (by norm_num)

lemma d_symm (y a b c : E) : M.d y a b c = M.d y a c b := by
  have h (v w : E) : HasFDerivAt (fun x => M.g x v w)
      (((fderiv ℝ M.g y).flip v).flip w) y := by
    simpa using (((M.smooth.differentiable (by norm_num) y).hasFDerivAt).clm_apply
      (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)
  have he := (h b c).unique ((h c b).congr_of_eventuallyEq
    (Eventually.of_forall fun x => M.symm x b c))
  exact DFunLike.congr_fun he a

def lowerForm (y a b : E) : E →ₗ[ℝ] ℝ where
  toFun := M.K y a b
  map_add' := by intro c e; simp only [K,d,map_add,add_apply]; ring
  map_smul' := by
    intro r c
    simp only [K,d,map_smul,smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

end Ambient

structure Basis4 (E : Type) where
  l : E
  n : E
  u : E
  v : E

namespace Basis4

structure Valid (T : Basis4 E) (M : Ambient E) (y : E) : Prop where
  ll : M.g y T.l T.l = 0
  ln : M.g y T.l T.n = -1
  lu : M.g y T.l T.u = 0
  lv : M.g y T.l T.v = 0
  nn : M.g y T.n T.n = 0
  nu : M.g y T.n T.u = 0
  nv : M.g y T.n T.v = 0
  uu : M.g y T.u T.u = 1
  uv : M.g y T.u T.v = 0
  vv : M.g y T.v T.v = 1

variable (T : Basis4 E)

def contract (f g : E → ℝ) :=
  f T.u * g T.u + f T.v * g T.v - f T.l * g T.n - f T.n * g T.l

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma contract_symm (f g : E → ℝ) : T.contract f g = T.contract g f := by
  unfold contract
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma contract_add (f g h : E → ℝ) :
    T.contract (fun v => f v + g v) h = T.contract f h + T.contract g h := by
  unfold contract
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma contract_add' (f g h : E → ℝ) :
    T.contract h (fun v => f v + g v) = T.contract h f + T.contract h g := by
  unfold contract
  ring


variable (M : Ambient E)

/-- Four-index curvature in linear coordinates, with the inverse metric
contraction written in a null frame. -/
def R (y a b c e : E) :=
  M.naive y a b c e + T.contract (M.K y a c) (M.K y b e) - T.contract (M.K y b c) (M.K y a e)

def ricci (y a b : E) :=
  T.R M y T.u a b T.u + T.R M y T.v a b T.v -
    T.R M y T.l a b T.n - T.R M y T.n a b T.l

def scalar (y : E) :=
  T.ricci M y T.u T.u + T.ricci M y T.v T.v -
    T.ricci M y T.l T.n - T.ricci M y T.n T.l

def einstein (ν : ℝ) (y a b : E) :=
  T.ricci M y a b - (T.scalar M y / 2 + 3 * ν) * M.g y a b

end Basis4

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
