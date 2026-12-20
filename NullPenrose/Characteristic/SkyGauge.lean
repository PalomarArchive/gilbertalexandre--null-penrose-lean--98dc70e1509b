module

public import NullPenrose.Characteristic.SkyAxes

/-!
# The observer action on a moving break

Time and delay rescale with the same redshift. The coefficient of the
defining function is conjugated by the orthonormal sky lift.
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

open Boost

namespace Observer

variable (O : Observer)

lemma f_C2 : ContDiff ℝ 2 O.f := fac_C2 _ _
lemma b_C2 : ContDiff ℝ 2 O.b := drift_C2 _ _
lemma y_C2 : ContDiff ℝ 2 O.y := act_C2 _ _
lemma x_C2 : ContDiff ℝ 2 O.x := act_C2 _ _
lemma U_C2 : ContDiff ℝ 2 O.U := Lift.U_C2 _ _
lemma b_C1 : ContDiff ℝ 1 O.b := O.b_C2.of_le (by norm_num)
lemma y_C1 : ContDiff ℝ 1 O.y := O.y_C2.of_le (by norm_num)
lemma f_C1 : ContDiff ℝ 1 O.f := O.f_C2.of_le (by norm_num)
lemma U_C1 : ContDiff ℝ 1 O.U := O.U_C2.of_le (by norm_num)

lemma normal {u : V3} (hu : u ⬝ᵥ u = 1) : O.U u u = O.y u := Lift.normal O.unit O.t hu

lemma action {u w : V3} (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ u = 0) :
    O.U u w = O.f u • fderiv ℝ O.y u w := Lift.tangential O.unit O.t hu hw

lemma orthogonal {u : V3} (hu : u ⬝ᵥ u = 1) (a b : V3) :
    O.U u a ⬝ᵥ O.U u b = a ⬝ᵥ b := Lift.orthogonal O.unit O.t hu a b

lemma dual_action {u : V3} (hu : u ⬝ᵥ u = 1) (a : V3) :
    dual (O.U u) (O.U u a) = a := Lift.dual_apply O.unit O.t hu a

lemma project_eq (η : ℝ × ℝ) (w : V3) :
    project (axes η) (O.U (n (O.source η)) w) =
      Turn.vec (O.angle η) (project (axes (O.source η)) w) := by
  rw [← Turn.project_basis]
  ext i
  rw [project, O.axes_eq, O.orthogonal (n_unit _)]
  rfl

def scale (g : V3 → ℝ) (u : V3) : ℝ := O.f (O.x u) * g (O.x u)

def back (z : Base) : Base := (z.1 / O.f (O.x z.2), O.x z.2)

def push (G : Base → V3) (z : Base) : V3 := O.U (O.x z.2) (G (O.back z))

def tensor (A : Base → Endo) (z : Base) : Endo :=
  (O.U (O.x z.2)).comp ((A (O.back z)).comp (dual (O.U (O.x z.2))))

lemma scale_C2 {g : V3 → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (O.scale g) :=
  (O.f_C2.comp O.x_C2).mul (hg.comp O.x_C2)

lemma back_C2 : ContDiff ℝ 2 O.back :=
  (contDiff_fst.div (O.f_C2.comp (O.x_C2.comp contDiff_snd))
    (fun _ => (O.fpos _).ne')).prodMk (O.x_C2.comp contDiff_snd)

lemma push_C1 {G : Base → V3} (hG : ContDiff ℝ 1 G) : ContDiff ℝ 1 (O.push G) :=
  ((O.U_C2.comp (O.x_C2.comp contDiff_snd)).of_le (by norm_num)).clm_apply
    (hG.comp (O.back_C2.of_le (by norm_num)))

lemma tensor_C2 {A : Base → Endo} (hA : ContDiff ℝ 2 A) :
    ContDiff ℝ 2 (O.tensor A) :=
  (O.U_C2.comp (O.x_C2.comp contDiff_snd)).clm_comp
    ((hA.comp O.back_C2).clm_comp (smooth_dual (O.U_C2.comp (O.x_C2.comp contDiff_snd))))

lemma scale_y {u : V3} (hu : u ⬝ᵥ u = 1) (g : V3 → ℝ) :
    O.scale g (O.y u) = O.f u * g u := by rw [scale, O.xy hu]

lemma tensor_y {u : V3} (hu : u ⬝ᵥ u = 1) (A : Base → Endo) (s : ℝ) (z : V3) :
    O.tensor A (s,O.y u) (O.U u z) = O.U u (A (s / O.f u,u) z) := by
  simp only [tensor, back, ContinuousLinearMap.comp_apply, O.xy hu, O.dual_action hu]

def shape (S : Shape) : Shape where
  T := O.scale S.T
  D := curry (O.tensor S.D.uncurry)
  time := O.scale_C2 S.time
  smooth := O.tensor_C2 S.smooth
  positive _ hu := mul_pos (O.fpos _) (S.positive _ (O.xp hu))

lemma shape_D (S : Shape) {u : V3} (hu : u ⬝ᵥ u = 1) (s : ℝ) (z : V3) :
    (O.shape S).D s (O.y u) (O.U u z) = O.U u (S.D (s / O.f u) u z) :=
  O.tensor_y hu S.D.uncurry s z

lemma coframe (S : Polar) {u : V3} (hu : u ⬝ᵥ u = 1) (s : ℝ) (z : V3) :
    innerMap (O.scale S.u) (O.scale S.T) (O.shape S.toShape).D s (O.y u) (O.U u z) =
      O.f u • O.U u (S.C (s / O.f u,u) z) := by
  change _ = O.f u • O.U u (innerMap S.u S.T S.D (s / O.f u) u z)
  simp only [innerMap, O.scale_y hu, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    O.shape_D _ hu, map_add, map_smul, smul_add, smul_smul]
  rw [mul_add, mul_sub, mul_div_cancel₀ _ (O.fpos _).ne']

end Observer

end

end NullPenrose.ShearedFit
