module

public import NullPenrose.Uniformization.FGObserverStress

/-!
# Pulling the physical data through a finite observer change

Differentiate the inverse sky boost in the transported orthonormal axes.
The two-metric, affine scale, normal data and matter of each unboosted
finite strip then give their counterparts in the fixed observer's sky.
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

namespace Rest


open NullPenrose.GeneralCoframeReduction (ofPM)
open NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open Polar


open AngularFlow NullPenrose.ShearedFit.Tensor Optics

namespace Reboost

variable (O : Observer) (η : ℝ × ℝ)

lemma dx_dy (x : Sph) {v : V3} (hv : v ⬝ᵥ pt x = 0) :
    fderiv ℝ O.x (O.y (pt x)) (fderiv ℝ O.y (pt x) v) = v := by
  have h := congrArg (fun M : End3 => M v) ((celestial O).frame_cancel x)
  dsimp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h
  rw [Diffeo.frame_tangent _ ((dotProduct_comm _ _).trans hv),
    Diffeo.frame_tangent _ ((celestial O).tangent _ _ ((dotProduct_comm _ _).trans hv))] at h
  exact h

lemma dx_axis (i : Fin 2) :
    fderiv ℝ O.x (Observer.n η) (axes η i) =
      O.factor η • Turn.basis (O.angle η) (axes (O.source η)) i := by
  rw [O.axes_eq,← O.y_eq η]
  have ht := Screen.tangent (Turn.basis_frame (O.angle η) (axes_frame (O.source η))) i
  rw [O.action (Observer.n_unit _) ht,map_smul]
  exact congrArg (fun v : V3 => O.factor η • v) (dx_dy O (skyPt (O.source η)) ht)

lemma basis_linear (a : ℝ) (U : Fin 2 → V3) (L : Endo) (i : Fin 2) :
    L (Turn.basis a U i) = Turn.basis a (fun j => L (U j)) i := by
  fin_cases i <;> simp [Turn.basis]

lemma pulledAxes_comp (F : Diffeo) :
    Geometry.pulledAxes (F.comp (celestial O).symm) η =
      O.factor η • Turn.basis (O.angle η) (Geometry.pulledAxes F (O.source η)) := by
  have hd : DifferentiableAt ℝ F.F (O.x (Observer.n η)) := by
    rw [O.x_eq]
    exact F.diff (skyPt (O.source η))
  funext i
  change fderiv ℝ (F.F ∘ O.x) (Observer.n η) (axes η i) = _
  rw [fderiv_comp _ hd (O.x_C2.differentiable (by norm_num) _),
    ContinuousLinearMap.comp_apply,dx_axis,map_smul,basis_linear,O.x_eq]
  rfl

lemma block_scale (r : ℝ) (A : Fin 2 → V3) (Q : Endo) :
    block (r • A) Q = r^2 • block A Q := by
  ext i j
  simp only [block,Matrix.of_apply,Pi.smul_apply,map_smul,smul_dotProduct,dotProduct_smul,
    Matrix.smul_apply,smul_eq_mul]
  ring

lemma pulled_block (F : Diffeo) (Q : Endo) :
    block (Geometry.pulledAxes (F.comp (celestial O).symm) η) Q =
      (O.factor η)^2 • Turn.matrix (O.angle η)
        (block (Geometry.pulledAxes F (O.source η)) Q) := by
  rw [pulledAxes_comp,block_scale,Turn.block_basis]

lemma matric (M : M2) (f a : ℝ) :
    (f • Turn.matrix a M)ᵀ * (f • Turn.matrix a M) =
      f^2 • Turn.matrix a (Mᵀ * M) := by
  rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
    ← Turn.matrix_transpose,← Turn.matrix_mul]

variable (S : Physical)

lemma preserve_metric (F : Diffeo) {s : ℝ} (Q : Endo)
    (he : let E₀ := E (S.X (O.source η)) (s / O.factor η)
          E₀ᵀ * E₀ = block (Geometry.pulledAxes F (O.source η)) Q) :
    let E₁ := E ((O.physical S).X η) s
    E₁ᵀ * E₁ = block (Geometry.pulledAxes (F.comp (celestial O).symm) η) Q := by
  dsimp only at he ⊢
  change (E (Tilt.ray (O.pos η) (O.angle η) (S.X (O.source η))) s)ᵀ *
    E (Tilt.ray (O.pos η) (O.angle η) (S.X (O.source η))) s = _
  rw [Tilt.matrix,matric,he,pulled_block]

lemma sky_back : (celestial O).φ.symm (skyPt η) = skyPt (O.source η) :=
  sph_ext (O.x_eq η)

lemma scale_back (r : V3 → ℝ) :
    O.scale r (pt (skyPt η)) = O.factor η * r (pt (skyPt (O.source η))) := by
  change O.f (O.x (Observer.n η)) * r (O.x (Observer.n η)) = _
  rw [O.x_eq]
  rfl

lemma metric (F : Diffeo) (r : V3 → ℝ) (q : Sph → ℝ → Endo)
    (h : ∀ w, ∀ t ∈ Icc 0 (S.X w).T, let M := E (S.X w) t
      Mᵀ * M = block (Geometry.pulledAxes F w) (q (F.φ (skyPt w)) (t / r (pt (skyPt w)))))
    (s : ℝ) (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    let M := E ((O.physical S).X η) s
    let L := F.comp (celestial O).symm
    Mᵀ * M = block (Geometry.pulledAxes L η)
      (q (L.φ (skyPt η)) (s / O.scale r (pt (skyPt η)))) := by
  dsimp only
  refine preserve_metric O η S F _ ?_
  change _ = block _ (q (F.φ ((celestial O).φ.symm (skyPt η))) _)
  rw [sky_back,scale_back,← div_div]
  exact h _ _ (O.segment S.toPolar η hs)

lemma matter {r : V3 → ℝ} (hr : ContDiff ℝ 1 r) (h : ∀ x : Sph, 0 < r (pt x))
    (F : Diffeo) (e : Sph → ℝ → ℝ)
    (he : ∀ x, ∀ s ∈ Icc 0 (time S x), S.shiftE (backShift r) (s,pt x) =
      e (F.φ x) (s / r (pt x)))
    (x : Sph) (s : ℝ) (hs : s ∈ Icc 0 (time (O.physical S) x)) :
    (O.physical S).shiftE (backShift (O.scale r)) (s,pt x) =
      e ((F.comp (celestial O).symm).φ x) (s / O.scale r (pt x)) := by
  rw [stress_scale O S hr h x hs,Observer.scale,← div_div]
  exact he _ _ (unboost_time O S x hs)

lemma pressure (F : Diffeo) (r : V3 → ℝ) (p : Sph → ℝ)
    (hp : ∀ x, S.p (pt x) = r (pt x) * p (F.φ x)) (x : Sph) :
    (O.physical S).p (pt x) = O.scale r (pt x) * p ((F.comp (celestial O).symm).φ x) := by
  rw [Observer.scale,mul_assoc]
  exact congrArg (fun v : ℝ => O.f (O.x (pt x)) * v) (hp ((celestial O).φ.symm x))

lemma torsion {r : V3 → ℝ} (hr : ContDiff ℝ 1 r) (h : ∀ x : Sph, 0 < r (pt x))
    (F : Diffeo) (w : Sph → V3)
    (hw : ∀ x v, v ⬝ᵥ pt x = 0 → connection S x 0 ⬝ᵥ v =
      w (F.φ x) ⬝ᵥ fderiv ℝ F.F (pt x) v + backShift r (pt x) ⬝ᵥ v)
    (x : Sph) (b : V3) (hb : b ⬝ᵥ pt x = 0) :
    let L := F.comp (celestial O).symm
    connection (O.physical S) x 0 ⬝ᵥ b =
      w (L.φ x) ⬝ᵥ fderiv ℝ L.F (pt x) b + backShift (O.scale r) (pt x) ⬝ᵥ b := by
  dsimp only
  rw [← sub_eq_iff_eq_add,← sub_dotProduct,connection_dot O S hr h x hb,sub_dotProduct,
    hw _ _ (dx_tangent O x hb)]
  change _ + backShift r (O.x (pt x)) ⬝ᵥ _ - _ =
    _ ⬝ᵥ fderiv ℝ (F.F ∘ O.x) _ _
  have hd : DifferentiableAt ℝ F.F (O.x (pt x)) := F.diff ((celestial O).φ.symm x)
  rw [add_sub_cancel_right,fderiv_comp _ hd (O.x_C2.differentiable (by norm_num) _)]
  rfl

end Reboost
end Rest

end NullPenrose.Uniformization.FG
end
