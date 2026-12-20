module

public import NullPenrose.Characteristic.SkyGauge

/-!
# Boosting the optical data

A new set of polar representatives is constructed, with the affine
coordinate rescaled independently on each generator. The comparison
fit on the new sphere is still free to choose its impact field.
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

variable (O : Observer)

lemma conjugate {A M : Endo} {E : M2} {u : V3} {V W : Fin 2 → V3}
    (hu : u ⬝ᵥ u = 1) (hA : Represents V u A E)
    (hW : ∀ i, W i = O.U u (V i))
    (hM : ∀ z, M (O.U u z) = O.f u • O.U u (A z)) :
    Represents W (O.y u) M (O.f u • E) where
  matrix := by
    rw [Dilation.adj_smul]
    ext i j
    rw [block, Matrix.of_apply, hW j, hW i, hM, smul_dotProduct, O.orthogonal hu,
      hA.entries]
    rfl
  normal i := by
    rw [← O.normal hu, hW i, hM, smul_dotProduct, O.orthogonal hu, hA.normal, smul_zero]
  tangent i := by
    rw [← O.normal hu, hW i, hM, smul_dotProduct, O.orthogonal hu, hA.tangent, smul_zero]

def factor (η : ℝ × ℝ) := O.f (n (O.source η))

lemma pos (η : ℝ × ℝ) : 0 < O.factor η := O.fpos _

variable (S : Polar)

def ray (η : ℝ × ℝ) := Tilt.ray (O.pos η) (O.angle η) (S.X (O.source η))

lemma ray_T (η : ℝ × ℝ) :
    (O.ray S η).T = O.factor η * (S.X (O.source η)).T := rfl

lemma ray_u (η : ℝ × ℝ) :
    (O.ray S η).u = O.factor η * (S.X (O.source η)).u := rfl

lemma ray_r (η : ℝ × ℝ) (s : ℝ) :
    (O.ray S η).r s = O.factor η * (S.X (O.source η)).r (s / O.factor η) := by
  rw [ray, Tilt.ray, Turn.ray_r, Dilation.radius]

lemma segment (η : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (O.ray S η).T) :
    s / O.factor η ∈ Icc 0 (S.X (O.source η)).T := Dilation.segment (O.pos η) hs

lemma interior (η : ℝ × ℝ) {s : ℝ} (hs : s ∈ Ioo 0 (O.ray S η).T) :
    s / O.factor η ∈ Ioo 0 (S.X (O.source η)).T := Dilation.interior (O.pos η) hs

lemma realizes (η : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (O.ray S η).T) :
    Represents (axes η) (n η)
      (innerMap (O.scale S.u) (O.scale S.T) (O.shape S.toShape).D s (n η)) (E (O.ray S η) s) := by
  have h := Turn.represents (O.angle η) (S.realize _ _ (O.segment S η hs))
  rw [ray, Tilt.matrix, ← O.y_eq η]
  exact O.conjugate (n_unit (O.source η)) h (O.axes_eq η) (O.coframe S (n_unit _) s)

def polar (S : Polar) : Polar where
  toShape := O.shape S.toShape
  u := O.scale S.u
  delay := O.scale_C2 S.delay
  X := O.ray S
  hα₂c η := Dilation.α₂_cont (O.pos η) _ (S.hα₂c _)
  hβ₂c η := continuousOn_const.mul (Dilation.β₂_cont (O.pos η) _ (S.hβ₂c _))
  radius η := by
    change (O.ray S η).u = O.scale S.u (n η)
    rw [O.ray_u, S.radius, scale, O.x_eq]
    rfl
  graph η := by
    change (O.ray S η).T = O.scale S.T (n η)
    rw [O.ray_T, S.graph, scale, O.x_eq]
    rfl
  realize η _ hs := O.realizes S η hs

lemma coframe_action {u : V3} (hu : u ⬝ᵥ u = 1) (s : ℝ) (z : V3) :
    (O.polar S).C (s,O.y u) (O.U u z) = O.f u • O.U u (S.C (s / O.f u,u) z) :=
  O.coframe S hu s z

lemma coframe_pair {u : V3} (hu : u ⬝ᵥ u = 1) (s : ℝ) (z w : V3) :
    (O.polar S).C (s,O.y u) (O.U u z) ⬝ᵥ O.U u w =
      O.f u * (S.C (s / O.f u,u) z ⬝ᵥ w) := by
  rw [O.coframe_action S hu, smul_dotProduct, O.orthogonal hu, smul_eq_mul]

end Observer

end

end NullPenrose.ShearedFit
