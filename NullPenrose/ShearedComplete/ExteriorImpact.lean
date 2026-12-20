module

public import NullPenrose.ShearedComplete.ExteriorNormal
public import NullPenrose.ShearedComplete.ExteriorJet

/-!
# Regularity of the impact vector field in a tilted charged exterior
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


namespace Exterior

variable {θ : Voltage} {Z : Test θ} {S : Complete} {F : V3 → Endo}
  {x : V3} {k : ℕ}

def fieldJet (Z : Test θ) (F : V3 → Endo) (x : V3) : Endo :=
  (jetMap (nrm x) (Z.b (nrm x)) (F (nrm x))
    (c θ Z.a (Z.y (nrm x)))).comp (fderiv ℝ nrm x)

lemma Realized.field_diff (h : Realized S Z)
    (hf : ∀ ω, block (axes ω) (F (sky ω)) = (S.X ω).intercept)
    (hx : x ⬝ᵥ x ≠ 0) :
    HasFDerivAt (Z.b ∘ nrm) (fieldJet Z F x) x := by
  refine ((Z.hb.differentiable (by norm_num) _).hasFDerivAt.comp x
    (regular_nrm hx).hasFDerivAt).congr_fderiv ?_
  ext v i
  exact congrFun (h.jet_tangent hf (nrm_dot_self hx) (nrm_tangent hx v)) i


lemma smooth_nrm {k : ℕ} (hx : x ⬝ᵥ x ≠ 0) : ContDiffAt ℝ k nrm x := by
  simpa using (contDiffAt_nrm (k := k) hx)

lemma smooth_d_nrm {k : ℕ} (hx : x ⬝ᵥ x ≠ 0) : ContDiffAt ℝ k (fderiv ℝ nrm) x :=
  (smooth_nrm (k := k+1) hx).fderiv_right (by simp)

lemma fieldJet_smooth (hx : x ⬝ᵥ x ≠ 0) (hF : ContDiffAt ℝ k F (nrm x))
    (hb : ContDiffAt ℝ k (Z.b ∘ nrm) x) :
    ContDiffAt ℝ k (fieldJet Z F) x := by
  have hn := smooth_nrm (k := k) hx
  have hc : ContDiffAt ℝ k (fun y => c θ Z.a (Z.y (nrm y))) x := by
    have hd := (c_smooth (n := k) (Z.sub_at (nrm_dot_self hx)))
    have hh : ContDiffAt ℝ k (fun y => Z.y (nrm y)) x :=
      (contDiff_dot contDiff_id contDiff_id).contDiffAt.comp x hb
    exact (show ContDiffAt ℝ k (c θ Z.a) (Z.y (nrm x)) by simpa using hd).comp x
      (g := c θ Z.a) (f := fun y => Z.y (nrm y)) hh
  exact (jetMap_smooth.contDiffAt.comp x (hn.prodMk
    (hb.prodMk ((hF.comp x hn).prodMk hc)))).clm_comp (smooth_d_nrm hx)


lemma Realized.impact_local (h : Realized S Z) (hx : x ⬝ᵥ x ≠ 0)
    (hf : ∀ ω, block (axes ω) (F (sky ω)) = (S.X ω).intercept)
    (hF : ContDiffAt ℝ k F (nrm x)) :
    ContDiffAt ℝ (k+1:ℕ) (Z.b ∘ nrm) x := by
  induction k with
  | zero =>
    simpa using (Z.hb.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).contDiffAt.comp x
      (contDiffAt_nrm (k := 1) hx)
  | succ k ih =>
    rw [Nat.cast_succ]
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fieldJet Z F,
      ⟨{y : V3 | y ⬝ᵥ y ≠ 0},nrm_near hx,fun _ hy => h.field_diff hf hy⟩,
      fieldJet_smooth hx hF (ih ?_)⟩
    exact hF.of_le (by simp)


theorem Realized.impact (h : Realized S Z) (ha : AmbientIntercept S k) :
    ContDiff ℝ (k+1:ℕ) (radialExt Z.b) := by
  obtain ⟨F,hF,hf⟩ := ha
  have hs (x : V3) (hx : x ⬝ᵥ x ≠ 0) :
      ContDiffAt ℝ ((k+1 : ℕ) : ℕ∞) (Z.b ∘ nrm) x := by
    have hd : ContDiffAt ℝ k F (nrm x) := by simpa using hF _ (nrm_dot_self hx)
    simpa using h.impact_local hx hf hd
  simpa using radialExt_smooth hs

theorem Realized.impact_smooth (h : Realized S Z) (ha : AmbientIntercept S ⊤) :
    ContDiff ℝ (⊤ : ℕ∞) (radialExt Z.b) := by
  obtain ⟨F,hF,hf⟩ := ha
  refine contDiff_infty.mpr fun k => ?_
  have hs : AmbientIntercept S k := ⟨F,fun x hx => (hF x hx).of_le (by simp),hf⟩
  exact (h.impact hs).of_le (by simp)

end Exterior

end RN


end

end NullPenrose.ShearedFit
