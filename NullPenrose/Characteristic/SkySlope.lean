module

public import NullPenrose.Characteristic.SkyEndpoint

/-!
# Observer dependence of the graph slopes

Angular differentiation of the rescaled arrival time and delay gives
the two slope corrections at the terminal cut.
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

lemma slope_pair {g : V3 → ℝ} (hg : ContDiff ℝ 2 g) {u : V3} (hu : u ⬝ᵥ u = 1)
    {z : V3} (hz : z ⬝ᵥ u = 0) :
    tgrad (O.scale g) (O.y u) ⬝ᵥ O.U u z =
      O.f u ^ 2 * ((tgrad g u + g u • O.b u) ⬝ᵥ z) := by
  have hp := hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hq := (O.scale_C2 hg).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have ht : tgrad (O.scale g ∘ O.y) u = tgrad (fun x => O.f x * g x) u := by
    obtain ⟨ω, _, rfl⟩ := ShearedComplete.exists_skyDomain_nVec hu
    exact tgrad_congr_S2 (hq.comp O.y_C1) (O.f_C1.mul hp)
      (fun _ _ => O.scale_y (nVec_unit _ _) _) _ _
  have hd : fderiv ℝ O.y u z ⬝ᵥ O.y u = 0 := Boost.d_act_tan O.unit O.t hu hz
  rw [O.action hu hz, dotProduct_smul, tgrad_dot_tan hd, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp u (hq.differentiable one_ne_zero _) (O.y_C1.differentiable one_ne_zero _),
    ← tgrad_dot_tan hz, ht, tgrad_mul O.f_C1 hp]
  simp only [O.grad_f hu, smul_eq_mul, add_dotProduct, smul_dotProduct]
  ring

lemma slope {g : V3 → ℝ} (hg : ContDiff ℝ 2 g) {u : V3} (hu : u ⬝ᵥ u = 1)
    (z : V3) :
    tgrad (O.scale g) (O.y u) ⬝ᵥ O.U u z =
      O.f u ^ 2 * ((tgrad g u + g u • O.b u) ⬝ᵥ z) := by
  have h := O.slope_pair hg hu (tproj_tangent hu z)
  simp only [tproj, map_sub, map_smul, O.normal hu, dotProduct_sub,
    dotProduct_smul, tgrad_tan _ _ (O.yp hu), add_dotProduct,
    smul_dotProduct, O.btan hu, tgrad_tan _ _ hu, smul_zero, add_zero, sub_zero] at h
  rw [h, add_dotProduct, smul_dotProduct]

lemma slope_project {g : V3 → ℝ} (hg : ContDiff ℝ 2 g) (η : ℝ × ℝ) :
    let ω := O.source η
    project (axes η) (tgrad (O.scale g) (n η)) = O.factor η ^ 2 • Turn.vec (O.angle η)
      (project (axes ω) (tgrad g (n ω) + g (n ω) • O.b (n ω))) := by
  dsimp only
  rw [← Turn.project_basis, ← O.y_eq η]
  ext i
  rw [project, O.axes_eq, O.slope hg (n_unit _)]
  rfl

lemma slope_tensor (S : Shape) (η : ℝ × ℝ) :
    let ω := O.source η
    let u := n ω
    let D := (O.shape S).D ((O.shape S).T (n η)) (n η)
    project (axes η) (dual D (tgrad (O.scale S.T) (n η))) =
      O.factor η ^ 2 • Turn.vec (O.angle η)
        (project (axes ω) (dual (S.D (S.T u) u) (tgrad S.T u + S.T u • O.b u))) := by
  dsimp only
  rw [← Turn.project_basis, ← O.y_eq η]
  ext i
  let u := n (O.source η)
  have ht : (O.shape S).T (O.y u) = O.f u * S.T u := O.scale_y (n_unit _) _
  rw [project, dual_dot, O.axes_eq, ht, O.shape_D S (n_unit _),
    mul_div_cancel_left₀ _ (O.fpos _).ne', dotProduct_comm, O.slope S.time (n_unit _),
    Pi.smul_apply, smul_eq_mul, project, dual_dot, dotProduct_comm (S.D _ _ _)]
  rfl

end Observer

end

end NullPenrose.ShearedFit
