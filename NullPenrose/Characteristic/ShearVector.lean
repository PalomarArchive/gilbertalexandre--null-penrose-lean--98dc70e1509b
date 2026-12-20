module

public import NullPenrose.Characteristic.ShearVary

/-!
# Tilted momentum in the rescaled polar frame

Differentiation is with respect to the rescaled affine parameter.
The axes of the new sky may differ by any fixed rotation on this ray.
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

open Optics Polar

namespace Tilt

variable {f : ℝ} (hf : 0 < f) (a : ℝ)

def ray (X : ShearRay) : ShearRay := Turn.ray a (Dilation.ray hf X)

lemma matrix (X : ShearRay) (s : ℝ) :
    E (ray hf a X) s = f • Turn.matrix a (E X (s/f)) := by
  rw [ray, turn_E, Dilation.matrix, Turn.matrix_smul]

lemma optical (X : ShearRay) (s : ℝ) :
    expansion (ray hf a X) s = f⁻¹ • Turn.matrix a (expansion X (s/f)) := by
  rw [ray, turn_expansion, Dilation.optical, Turn.matrix_smul]

lemma weight {X : ShearRay} {s : ℝ} (hs : s / f ∈ Icc 0 X.T) (b W : Plane) :
    P (E (ray hf a X) s) (f • Turn.vec a (torsion X b (s / f) W)) =
      f^2 • Turn.vec a (P (E X (s/f)) W + shift X b (s/f)) := by
  rw [matrix, P_scale, P_smul, Turn.vec_P, P_torsion hs, smul_smul, sq]

include hf in
lemma rescale {F : ℝ → Plane} {D : Plane} {s : ℝ}
    (h : HasDerivAt F D (s/f)) :
    HasDerivAt (fun t => f^2 • Turn.vec a (F (t/f))) (f • Turn.vec a D) s := by
  have hR : HasDerivAt (fun t => Turn.vec a (F t)) (Turn.vec a D) (s/f) :=
    hasDerivAt_pi.mpr (Turn.vec_deriv a (hasDerivAt_pi.mp h))
  refine ((hR.scomp s ((hasDerivAt_id' s).div_const f)).const_smul (f^2)).congr_deriv ?_
  rw [smul_smul]
  congr 1
  field_simp

include hf in
lemma rescale_rate (A : M2) (z r : Plane) :
    f • Turn.vec a (A *ᵥ z - r) =
      (f⁻¹ • Turn.matrix a A) *ᵥ (f^2 • Turn.vec a z) - f • Turn.vec a r := by
  rw [Turn.vec_sub, ← Turn.matrix_vec, smul_sub, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, show f⁻¹ * f^2 = f by field_simp]

variable (S : Physical) (ω : ℝ × ℝ) (b : Plane)

lemma form {s : ℝ} (hs : s / f ∈ Icc 0 (S.X ω).T) :
    let w := f • Turn.vec a (torsion (S.X ω) b (s/f) (components S.W ω (s/f)))
    let l := f^2 • Turn.vec a (L (S.d ω (s/f)) + angular (S.X ω) b (s/f))
    l - P (E (ray hf a (S.X ω)) s) w =
        f^2 • Turn.vec a (S.derivativeForm ω (s/f) + minus (S.X ω) b (s/f)) ∧
    l + P (E (ray hf a (S.X ω)) s) w =
        f^2 • Turn.vec a (S.plusForm ω (s/f) + plus (S.X ω) b (s/f)) := by
  dsimp only
  rw [weight hf a hs, ← smul_sub, ← Turn.vec_sub, ← smul_add, ← Turn.vec_add]
  unfold Physical.derivativeForm Physical.plusForm minus plus
  constructor <;> congr 2 <;> abel

theorem transformed {Z W : ℝ → Plane} {J : Plane} {Y : ShearRay}
    (hY : Y = ray hf a (S.X ω))
    (hZ : ∀ t ∈ Ioo 0 Y.T,
      Z t = f^2 • Turn.vec a (L (S.d ω (t/f)) + angular (S.X ω) b (t/f)))
    (hW : ∀ t ∈ Ioo 0 Y.T,
      W t = f • Turn.vec a (torsion (S.X ω) b (t/f) (components S.W ω (t/f))))
    {s : ℝ} (hs : s ∈ Ioo 0 Y.T)
    (hJ : J = Turn.vec a (current (S.X ω) b (s/f) (components S.Jm ω (s/f)))) :
    HasDerivAt (fun t => Z t - P (E Y t) (W t))
      (expansion Y s *ᵥ (Z s + P (E Y s) (W s)) - P (E Y s) J) s := by
  subst Y
  have hi := Dilation.interior hf (T := (S.X ω).T) hs
  have h := rescale hf a (vector_deriv S ω hi b)
  rw [rescale_rate hf a] at h
  rw [hZ s hs, hW s hs, (form hf a S ω b (Ioo_subset_Icc_self hi)).2, hJ, optical,
    matrix, P_scale, Turn.vec_P]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  rw [hZ t ht, hW t ht]
  exact (form hf a S ω b (Ioo_subset_Icc_self
    (Dilation.interior hf (T := (S.X ω).T) ht))).1

end Tilt

end

end NullPenrose.ShearedFit
