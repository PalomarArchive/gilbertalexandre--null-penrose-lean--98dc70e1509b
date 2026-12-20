module

public import NullPenrose.Characteristic.SkySlope

/-!
# The vacuum-side connection in a new sky

The trace-free jump appears once from the shifted inner torsion and
once from the rescaled graph. They cancel in the exterior connection.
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

lemma cancellation {f T u : ℝ} (hf : 0 < f) (hr : 0 < T+u) (W B K D : Plane) :
    f • (W + T • ((1 / (T+u)) • (B + D)) - B) -
      (1 / (f * (T+u))) • (f^2 • (K + T • D)) =
    f • ((W - (1 / (T+u)) • K) - (u / (T+u)) • B) := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

variable (O : Observer) (S : Physical) (η : ℝ × ℝ)

lemma cut : (O.physical S).T (n η) = O.factor η * S.T (n (O.source η)) := by
  change O.scale S.T (n η) = _
  rw [scale, O.x_eq]
  rfl

lemma delay : (O.physical S).u (n η) = O.factor η * S.u (n (O.source η)) := by
  change O.scale S.u (n η) = _
  rw [scale, O.x_eq]
  rfl

lemma cap : (O.physical S).capRadius (n η) =
    O.factor η * (S.T (n (O.source η)) + S.u (n (O.source η))) := by
  rw [(O.physical S).cap_eq (n_unit _), O.cut S η, O.delay S η, mul_add]

lemma W_graph :
    let x := n (O.source η)
    (O.physical S).W ((O.physical S).T (n η)) (n η) =
      O.factor η • O.U x (S.shiftW O.b (S.T x,x)) := by
  change O.W S ((O.physical S).T (n η),n η) = _
  rw [W, push, O.back_eq, O.cut S η, mul_div_cancel_left₀ _ (O.pos _).ne']
  dsimp only
  rw [O.x_eq]
  rfl

lemma W_jump :
    let x := n η
    let U := axes η
    let R := S.T x + S.u x
    let D := dual (S.D (S.T x) x)
    project U (S.shiftW O.b (S.T x,x)) =
      project U (S.W (S.T x) x) +
        S.T x • ((1/R) • (project U (O.b x) + project U (D (O.b x)))) -
        project U (O.b x) := by
  dsimp only [Physical.shiftW]
  rw [project_sub, project_add, project_smul, S.seam_b η (O.btan (n_unit η))]

lemma cap_pos (S : Polar) (ω : ℝ × ℝ) : 0 < S.T (n ω) + S.u (n ω) := by
  rw [← S.cap_eq (n_unit _)]
  exact S.cap_pos _

theorem exterior :
    let ω := O.source η
    let x := n ω
    project (axes η) ((O.physical S).outerTrace (n η)) =
      O.factor η • Turn.vec (O.angle η)
        (project (axes ω) (S.outerTrace x - (S.u x / (S.T x + S.u x)) • O.b x)) := by
  dsimp only
  rw [Physical.outerTrace, O.W_graph S η, project_sub, project_smul, O.project_eq,
    project_smul, O.cap S η]
  have ht := O.slope_tensor S.toPolar.toShape η
  change _ - _ • project (axes η)
    (dual ((O.shape S.toPolar.toShape).D ((O.shape S.toPolar.toShape).T (n η)) (n η))
      (tgrad (O.scale S.T) (n η))) = _
  rw [ht, O.W_jump, map_add, map_smul, project_add, project_smul,
    Physical.outerTrace, S.cap_eq (n_unit _), project_sub, project_sub, project_smul,
    project_smul, ← Turn.vec_smul, ← Turn.vec_smul, ← Turn.vec_smul, ← Turn.vec_sub,
    ← Turn.vec_smul]
  exact congrArg _ (cancellation (O.pos η) (cap_pos S.toPolar _) _ _ _ _)

end Observer

end

end NullPenrose.ShearedFit
