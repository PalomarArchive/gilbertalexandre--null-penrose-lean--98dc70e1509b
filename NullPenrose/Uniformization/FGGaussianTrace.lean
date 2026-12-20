module

public import NullPenrose.Uniformization.FGGaussianKoszul

/-!
# Trace in the aligned sphere coordinates

The projected ambient axes form a redundant spanning system. Raising
the coordinate covectors against the physical inverse metric gives the
round trace divided by the square of the radius, for every bilinear form.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set Filter Topology
open scoped ContDiff

noncomputable section
namespace NullPenrose.Uniformization.FG

open NullPenrose.SphereCalculus NullPenrose.Fit NullPenrose.Potential
open NullPenrose.Uniformization.CK
open Matrix NullPenrose.Characteristic NullPenrose.ShearedFit NullPenrose.FiniteInequality
open NullPenrose.Characteristic.Momentum NullPenrose.ShearedComplete
open NullPenrose.SphereGreenOperator

open NullPenrose.GeneralCoframeReduction (ShearRay)
open NullPenrose.NonzeroImpactAndBalance
open FittedMomentumCone

open NullPenrose.AdaptedFrame NullPenrose.Matrix2x2 NullPenrose.Characteristic.RotRay
open NullPenrose.ShearedFit.Tensor Rest AngularFlow
open NullPenrose.ShearedFit.Horizon NullPenrose.ShearedFit.Horizon.Gaussian
open NullPenrose.ShearedFit.Horizon.Gaussian.Affine
open Collar (foot atH ell other horizontal Tan proj)
open Screen (Base)

namespace GaussianEnd


namespace SmoothSky.Coordinates

variable {A : Data} {B : A.Atlas} {z : ℝ} (C : Coordinates B z) (x : Sph)

def basis (i : Fin 3) := C.J x (dir i (cut z x))

def component (u : V3) : V3 := fun i => C.basis x i ⬝ᵥ u

lemma basis_tan (i : Fin 3) : C.basis x i ⬝ᵥ pt (B.angle z x) = 0 :=
  (dotProduct_comm _ _).trans (C.J_tangent x (project_tan x _))

lemma basis_sum {v : V3} (hv : pt x ⬝ᵥ v = 0) : ∑ i, v i • C.basis x i = C.J x v := by
  simp only [basis,← map_smul,← map_sum,dir_sum,show (cut z x).2 = pt x from rfl,project_eq hv]

lemma basis_pair (i j : Fin 3) : A.q (cut z x) i j =
    B.radius z (B.angle z x)^2 * (C.basis x i ⬝ᵥ C.basis x j) := by
  have h (i : Fin 3) : pt x ⬝ᵥ dir i (cut z x) = 0 := project_tan x _
  rw [A.q_dir,show (cut z x).1 = z from rfl,
    ← C.regular.graphMetric x _ _ (h i) (h j),
    C.metric x _ _ (h i) (h j)]
  rfl

lemma q_component {v : V3} (hv : pt x ⬝ᵥ v = 0) :
    A.q (cut z x) *ᵥ v = B.radius z (B.angle z x)^2 • C.component x (C.J x v) := by
  ext i
  rw [Pi.smul_apply,smul_eq_mul,component,← C.basis_sum x hv,dotProduct_sum,Finset.mul_sum]
  change ∑ j, A.q (cut z x) i j * v j = _
  apply Finset.sum_congr rfl
  intro j _
  rw [C.basis_pair,dotProduct_smul,smul_eq_mul]
  ring

include C in
lemma inverse_q : A.qInv (cut z x) * A.q (cut z x) = FG.P (cut z x) := by
  rw [Data.qInv,Data.q,Matrix.smul_mul,Matrix.mul_smul,C.regular.inverse,smul_smul]
  have hl := A.length
  have hz := C.regular.positive
  rw [show (cut z x).1 = z from rfl,
    show (z ^ 2 / A.L^2 * (A.L^2 / z^2)) = 1 by field_simp,one_smul]

lemma raised {u v : V3} (hv : pt (B.angle z x) ⬝ᵥ v = 0) :
    B.radius z (B.angle z x)^2 *
      (C.component x u ⬝ᵥ A.qInv (cut z x) *ᵥ C.component x v) = u ⬝ᵥ v := by
  obtain ⟨w,hw,rfl⟩ := C.J_surj x hv
  rw [← smul_eq_mul,← dotProduct_smul,← Matrix.mulVec_smul,← C.q_component x hw,
    Matrix.mulVec_mulVec,C.inverse_q x,P_mulVec,show (cut z x).2 = pt x from rfl,project_eq hw]
  rw [← C.basis_sum x hw,dotProduct_sum]
  change ∑ i, (C.basis x i ⬝ᵥ u) * w i = _
  exact Finset.sum_congr rfl fun i _ => by
    rw [dotProduct_smul,smul_eq_mul,dotProduct_comm,mul_comm]

def portion (r : ℝ) (u v : V3) : Mat :=
  Matrix.of fun i j => C.component x u i * C.component x v j * r

lemma trace_portion (r : ℝ) {u : V3} (hu : u ⬝ᵥ pt (B.angle z x) = 0) (v : V3) :
    B.radius z (B.angle z x)^2 *
      Matrix.trace (A.qInv (cut z x) * C.portion x r u v) = (v ⬝ᵥ u) * r := by
  rw [← C.raised x ((dotProduct_comm _ _).trans hu),mul_assoc]
  apply congrArg (B.radius z (B.angle z x)^2 * ·)
  rw [Matrix.trace]
  change ∑ i, (A.qInv (cut z x) * C.portion x r u v) i i =
    (∑ i, C.component x v i * (∑ j, A.qInv (cut z x) i j * C.component x u j)) * r
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [portion,Matrix.of_apply]
  ring

lemma trace {a b : V3} (F : Frame a b (pt (B.angle z x))) {D : V3 → V3 → ℝ}
    (hD : ∀ v, IsLinearMap ℝ (fun u => D u v)) (hD' : ∀ u, IsLinearMap ℝ (D u))
    {Y : Mat} (hy : ∀ i j, Y i j = D (C.basis x i) (C.basis x j)) :
    B.radius z (B.angle z x)^2 * Matrix.trace (A.qInv (cut z x) * Y) = D a a + D b b := by
  have he (i : Fin 3) : C.basis x i =
      C.component x a i • a + C.component x b i • b := by
    simpa only [C.basis_tan x i,zero_smul,add_zero,component] using F.decomp (C.basis x i)
  have hm : Y = C.portion x (D a a) a a + C.portion x (D a b) a b +
      C.portion x (D b a) b a + C.portion x (D b b) b b := by
    ext i j
    rw [hy,he i,he j]
    simp only [(hD _).map_add,(hD _).map_smul,(hD' _).map_add,(hD' _).map_smul,
      smul_eq_mul,Matrix.add_apply,portion,Matrix.of_apply]
    ring
  rw [hm,Matrix.mul_add,Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_add,mul_add,mul_add,mul_add,C.trace_portion x _ F.hux,
    C.trace_portion x _ F.hux,C.trace_portion x _ F.hvx,C.trace_portion x _ F.hvx,
    F.hu,F.hv,F.huv,dotProduct_comm b a,F.huv]
  ring

lemma trace_symm {a b : V3} (F : Frame a b (pt (B.angle z x))) {D : V3 → V3 → ℝ}
    (hD : ∀ v, IsLinearMap ℝ (fun u => D u v)) (hD' : ∀ u, IsLinearMap ℝ (D u))
    {Y : Mat} (hy : ∀ i j, Y i j =
      (D (C.basis x i) (C.basis x j) + D (C.basis x j) (C.basis x i)) / 2) :
    B.radius z (B.angle z x)^2 * Matrix.trace (A.qInv (cut z x) * Y) = D a a + D b b := by
  let T := fun u v => (D u v + D v u) / 2
  have ht : ∀ v, IsLinearMap ℝ (fun u => T u v) := by
    intro v
    constructor
    · intro u w
      dsimp only [T]
      rw [(hD v).map_add,(hD' v).map_add]
      ring
    · intro c u
      dsimp only [T]
      rw [(hD v).map_smul,(hD' v).map_smul]
      simp only [smul_eq_mul]
      ring
  have ht' : ∀ u, IsLinearMap ℝ (T u) := by
    intro u
    rw [show T u = (fun v => T v u) from funext fun v => by simp only [T,add_comm]]
    exact ht u
  rw [C.trace x F ht ht' hy]
  dsimp only [T]
  ring

end SmoothSky.Coordinates
end GaussianEnd

end NullPenrose.Uniformization.FG
end
