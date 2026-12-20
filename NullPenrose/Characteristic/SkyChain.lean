module

public import NullPenrose.Characteristic.SkyDerivative

/-!
# Differentiating the rescaled coframe along great circles

The pointwise change of frame is used only on the sphere itself.
Differentiating the inverse radial rescaling gives the essential
time-derivative contribution to the new Cartan term.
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

namespace Observer

lemma differentiate_gc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V3 → F} (hg : ContDiff ℝ 1 g) (x d : V3) :
    HasDerivAt (fun t => g (gc x d t)) (fderiv ℝ g x d) 0 :=
  ((hg.differentiable one_ne_zero) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (hasDerivAt_gc_zero x d) (gc_zero _ _).symm

variable (O : Observer) (S : Polar) (s : ℝ) {u d : V3}
    (hu : u ⬝ᵥ u = 1) (hd : d ⬝ᵥ u = 0)
include hu hd

lemma scale_gc :
    HasDerivAt (fun t => O.f (gc u d t)) (O.f u * (O.b u ⬝ᵥ d)) 0 := by
  rw [← O.df hu hd]
  exact differentiate_gc O.f_C1 _ _

lemma time_gc :
    HasDerivAt (fun t => s / O.f (gc u d t)) (-(s / O.f u * (O.b u ⬝ᵥ d))) 0 := by
  have hf := O.fpos u
  refine ((hasDerivAt_const (0:ℝ) s).div (O.scale_gc hu hd) ?_).congr_deriv ?_
  · simpa only [gc_zero] using hf.ne'
  · rw [gc_zero]
    field_simp
    ring

lemma direction_gc :
    HasDerivAt (fun t => O.y (gc u d t)) ((O.f u)⁻¹ • O.U u d) 0 := by
  rw [← O.dy hu hd]
  exact differentiate_gc O.y_C1 _ _

lemma fixed_gc (z w : V3) :
    HasDerivAt (fun t => (O.polar S).C (s,O.y (gc u d t))
      (O.U (gc u d t) z) ⬝ᵥ O.U (gc u d t) w)
      ((fderiv ℝ (O.polar S).C (s,O.y u) (0,(O.f u)⁻¹ • O.U u d) (O.U u z) +
        (O.polar S).C (s,O.y u) (O.dU u d z)) ⬝ᵥ O.U u w +
        (O.polar S).C (s,O.y u) (O.U u z) ⬝ᵥ O.dU u d w) 0 := by
  have h₁ := (hasDerivAt_const (0:ℝ) s).prodMk (O.direction_gc hu hd)
  have h₂ := (((O.polar S).C_C2.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt
    0 h₁
  have h := hasDerivAt_dot (h₂.clm_apply (differentiate_gc (O.applied_C1 z) u d))
    (differentiate_gc (O.applied_C1 w) u d)
  simp only [Function.comp_apply, gc_zero] at h
  exact h

lemma moving_gc (z w : V3) :
    HasDerivAt (fun t => O.f (gc u d t) *
        (S.C (s / O.f (gc u d t),gc u d t) z ⬝ᵥ w))
      (O.f u * (O.b u ⬝ᵥ d) * (S.C (s / O.f u,u) z ⬝ᵥ w) +
        O.f u * (fderiv ℝ S.C (s / O.f u,u) (-(s / O.f u * (O.b u ⬝ᵥ d)),d) z ⬝ᵥ w)) 0 := by
  have h₁ := (O.time_gc s hu hd).prodMk (hasDerivAt_gc_zero u d)
  have h₂ := ((S.C_C2.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt 0 h₁
  have h := (O.scale_gc hu hd).mul
    (hasDerivAt_dot (h₂.clm_apply (hasDerivAt_const (0:ℝ) z)) (hasDerivAt_const (0:ℝ) w))
  simp only [Function.comp_apply, gc_zero, map_zero, dotProduct_zero, add_zero] at h
  exact h

lemma chain (hdd : d ⬝ᵥ d = 1) (z w : V3) :
    (fderiv ℝ (O.polar S).C (s,O.y u) (0,(O.f u)⁻¹ • O.U u d) (O.U u z) +
        (O.polar S).C (s,O.y u) (O.dU u d z)) ⬝ᵥ O.U u w +
        (O.polar S).C (s,O.y u) (O.U u z) ⬝ᵥ O.dU u d w =
    O.f u * (O.b u ⬝ᵥ d) * (S.C (s / O.f u,u) z ⬝ᵥ w) +
        O.f u * (fderiv ℝ S.C (s / O.f u,u) (-(s / O.f u * (O.b u ⬝ᵥ d)),d) z ⬝ᵥ w) := by
  refine (O.fixed_gc S s hu hd z w).unique
    ((O.moving_gc S s hu hd z w).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  exact O.coframe_pair S (gc_unit hu hdd ((dotProduct_comm _ _).trans hd) t) s z w

lemma left_correction {z w : V3} (hz : z ⬝ᵥ u = 0)
    (hn : S.C (s / O.f u,u) u ⬝ᵥ w = 0) :
    (O.polar S).C (s,O.y u) (O.dU u d z) ⬝ᵥ O.U u w =
      O.f u * (S.C (s / O.f u,u) (O.Q u d z) ⬝ᵥ w) := by
  have h := O.coframe_pair S hu s u w
  rw [O.normal hu, hn, mul_zero] at h
  rw [O.derivative_eq hu hd hz, map_add, map_smul, add_dotProduct, smul_dotProduct,
    h, smul_zero, add_zero, O.coframe_pair S hu]

lemma right_correction {z w : V3} (hw : w ⬝ᵥ u = 0)
    (ht : S.C (s / O.f u,u) z ⬝ᵥ u = 0) :
    (O.polar S).C (s,O.y u) (O.U u z) ⬝ᵥ O.dU u d w =
      O.f u * (S.C (s / O.f u,u) z ⬝ᵥ O.Q u d w) := by
  have h := O.coframe_pair S hu s z u
  rw [O.normal hu, ht, mul_zero] at h
  rw [O.derivative_eq hu hd hw, dotProduct_add, dotProduct_smul, h, smul_zero, add_zero,
    O.coframe_pair S hu]

omit hu hd in
lemma derivative_split (A : Base → Endo) (p : Base) (a : ℝ) (d z w : V3) :
    fderiv ℝ A p (-a,d) z ⬝ᵥ w = fderiv ℝ A p (0,d) z ⬝ᵥ w -
      a * (radial A p z ⬝ᵥ w) := by
  have h : ((-a,d) : Base) = ((0,d) : Base) - a • ((1,0) : Base) := by
    ext <;> simp
  rw [h, map_sub, map_smul, sub_apply, smul_apply, sub_dotProduct, smul_dotProduct,
    smul_eq_mul, radial]

omit hu hd in
def rotation (u d : V3) (M : Endo) (z w : V3) : ℝ :=
  (O.b u ⬝ᵥ d) * (M z ⬝ᵥ w) - M (O.Q u d z) ⬝ᵥ w - M z ⬝ᵥ O.Q u d w

/-- Angular derivative of the transformed coframe, evaluated in
transported vectors. -/
theorem derivative_coframe (hdd : d ⬝ᵥ d = 1) {z w : V3}
    (hz : z ⬝ᵥ u = 0) (hw : w ⬝ᵥ u = 0)
    (hn : S.C (s / O.f u,u) u ⬝ᵥ w = 0)
    (ht : S.C (s / O.f u,u) z ⬝ᵥ u = 0) :
    let p := (s / O.f u,u)
    fderiv ℝ (O.polar S).C (s,O.y u) (0,O.U u d) (O.U u z) ⬝ᵥ O.U u w =
      O.f u ^ 2 * (fderiv ℝ S.C p (0,d) z ⬝ᵥ w +
        O.rotation u d (S.C p) z w -
        s / O.f u * ((O.b u ⬝ᵥ d) * (radial S.C p z ⬝ᵥ w))) := by
  have h := O.chain S s hu hd hdd z w
  have he : ((0,(O.f u)⁻¹ • O.U u d) : Base) = (O.f u)⁻¹ • ((0,O.U u d) : Base) := by
    ext <;> simp
  rw [he, map_smul, smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul,
    O.left_correction S s hu hd hz hn, O.right_correction S s hu hd hw ht,
    derivative_split] at h
  have hf := O.fpos u
  dsimp only [rotation]
  field_simp at h ⊢
  linarith

end Observer

end

end NullPenrose.ShearedFit
