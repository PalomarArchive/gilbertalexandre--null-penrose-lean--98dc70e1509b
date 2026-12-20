module

public import NullPenrose.Characteristic.SkyTail

/-!
# Transformation of the inner and outer prices

On a finite generator the angular correction comes from a primitive
at the break. The two endpoint terms then combine with the exact
integral on the vacuum end.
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

open Optics

namespace Observer

lemma turn_dot (a : ℝ) (v w : Plane) :
    Turn.vec a v ⬝ᵥ Turn.vec a w = v ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_two, Turn.vec_dot]

lemma scaled_cost {f : ℝ} (hf : 0 < f) (a : ℝ) (X : ShearRay)
    (s : ℝ) (W : Plane) (e : ℝ) :
    Tilt.cost (Tilt.ray hf a X) s (f • Turn.vec a W) e =
      f ^ 2 * Tilt.cost X (s/f) W e := by
  have hr : (Tilt.ray hf a X).ρ s = f^2 * X.ρ (s/f) :=
    by rw [← det_E, Tilt.matrix, Matrix.det_smul, Fintype.card_fin, Turn.matrix,
      det_conj_rot, det_E]
  rw [Tilt.cost, Tilt.cost, Tilt.matrix, hr, P_scale, P_smul, Turn.vec_P, smul_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, turn_dot]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  field_simp

lemma rescale_integral {f : ℝ} (hf : 0 < f) (T : ℝ) (F : ℝ → ℝ) :
    (∫ t in (0:ℝ)..f*T, f^2 * F (t/f)) = f^3 * ∫ t in (0:ℝ)..T, F t := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div F hf.ne',
    smul_eq_mul, zero_div, mul_div_cancel_left₀ _ hf.ne']
  ring

variable (O : Observer) (S : Physical) (η : ℝ × ℝ)

lemma cost_eq {s : ℝ} (hs : s ∈ Icc 0 ((O.physical S).X η).T) :
    let ω := O.source η
    (O.physical S).cost η s =
      O.factor η ^ 2 * Tilt.tiltedCost S ω (O.shift ω) (s / O.factor η) := by
  rw [Tilt.cost_eq _ _ hs.1]
  change Tilt.cost (Tilt.ray (O.pos η) (O.angle η) (S.X (O.source η))) s
    (Polar.components (curry (O.W S)) η s) (O.e S (s,n η)) = _
  rw [O.W_eq S η hs, O.e_eq S η hs, scaled_cost]
  rfl

lemma cost_integral :
    let ω := O.source η
    (∫ s in (0:ℝ)..((O.physical S).X η).T, (O.physical S).cost η s) =
      O.factor η ^ 3 *
      ∫ t in (0:ℝ)..(S.X ω).T, Tilt.tiltedCost S ω (O.shift ω) t := by
  dsimp only
  rw [← rescale_integral (O.pos η)]
  change (∫ s in (0:ℝ)..((O.physical S).X η).T, _) =
    (∫ s in (0:ℝ)..((O.physical S).X η).T, _)
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le ((O.physical S).X η).hT.le]
  exact fun _ hs => O.cost_eq S η hs

lemma inner_cost :
    let ω := O.source η
    let x := n ω
    let b := O.b x
    let T := S.T x
    let u := S.u x
    (∫ s in (0:ℝ)..((O.physical S).X η).T, (O.physical S).cost η s) =
      O.factor η ^ 3 * ((∫ s in (0:ℝ)..(S.X ω).T, S.cost ω s) +
        T * ((tgrad S.u x ⬝ᵥ b) / (T + u) - S.outerTrace x ⬝ᵥ b) +
        T * u / (T + u) * (b ⬝ᵥ b) - S.fitted.bulk x ⬝ᵥ b) := by
  rw [O.cost_integral S η]
  exact congrArg (fun r => O.factor η ^ 3 * r)
    (Tilt.integral_variation S (O.source η) (O.btan (n_unit _))
      (S.shifted_int _ O.b_C1 (O.btan (n_unit _))))

lemma tail_dot (r : ℝ) (W g : Plane) :
    tailEnergy r W g = (r * (W ⬝ᵥ W) - W ⬝ᵥ g + g ⬝ᵥ g / r) / 3 := by
  simp only [tailEnergy, dotProduct, Fin.sum_univ_two, sq]

lemma tail_change {f R : ℝ} (hf : 0 < f) (hr : 0 < R)
    (u : ℝ) (W g B : Plane) :
    tailEnergy (f*R) (f • (W - (u/R) • B)) (f^2 • (g + u • B)) =
      f^3 * (tailEnergy R W g - u * (W ⬝ᵥ B) + u/R * (g ⬝ᵥ B) +
        u^2/R * (B ⬝ᵥ B)) := by
  simp only [tail_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_comm B W, dotProduct_comm B g]
  field_simp
  ring

lemma outer_eq (ω : ℝ × ℝ) :
    S.outerCost ω = tailEnergy (S.T (n ω) + S.u (n ω))
      (project (axes ω) (S.outerTrace (n ω))) (project (axes ω) (tgrad S.u (n ω))) := by
  rw [Physical.outerCost, S.graph, S.radius]
  rfl

lemma outer_cost :
    let ω := O.source η
    let x := n ω
    let b := O.b x
    let u := S.u x
    let R := S.T x + u
    (O.physical S).outerCost η = O.factor η ^ 3 * (S.outerCost ω -
      u * (S.outerTrace x ⬝ᵥ b) + u/R * (tgrad S.u x ⬝ᵥ b) + u^2/R * (b ⬝ᵥ b)) := by
  dsimp only
  rw [outer_eq, outer_eq, O.cut, O.delay, ← mul_add, O.exterior S η]
  change tailEnergy _ _ (project _ (tgrad (O.scale S.u) _)) = _
  rw [O.slope_project S.delay, ← Turn.vec_smul, ← Turn.vec_smul, Turn.tail_energy,
    project_sub, project_smul, project_add, project_smul,
    tail_change (O.pos η) (cap_pos S.toPolar _)]
  have hb := O.btan (n_unit (O.source η))
  have h := axes_frame (O.source η)
  rw [dotProduct_comm _ (O.b _), dotProduct_comm (tgrad _ _) (O.b _),
    Tilt.project_dot h hb, Tilt.project_dot h hb, Tilt.project_dot h hb]
  simp only [dotProduct_comm (project _ (O.b _)) (project _ (S.outerTrace _)),
    dotProduct_comm (project _ (O.b _)) (project _ (tgrad S.u _))]

end Observer

end

end NullPenrose.ShearedFit
