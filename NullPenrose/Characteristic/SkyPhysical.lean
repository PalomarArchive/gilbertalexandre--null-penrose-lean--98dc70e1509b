module

public import NullPenrose.Characteristic.SkyCartan

/-!
# The boosted characteristic cone

The Lorentz observer acts on the primitive finite input before the
comparison parameters are chosen. All optical, momentum and dominant
energy hypotheses are proved in the new frame.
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

open Polar

namespace Observer

variable (O : Observer) (S : Physical)

def W (z : Base) : V3 := O.f (O.x z.2) • O.push (S.shiftW O.b) z

def J (z : Base) : V3 := O.push (S.shiftJ O.b) z

def e (z : Base) : ℝ := S.shiftE O.b (O.back z)

lemma W_C1 : ContDiff ℝ 1 (O.W S) :=
  (O.f_C1.comp ((O.x_C2.of_le (by norm_num)).comp contDiff_snd)).smul
    (O.push_C1 (S.shiftW_C1 O.b_C1))

lemma e_cont : Continuous (O.e S) :=
  (S.shiftE_cont O.b_C1.continuous).comp O.back_C2.continuous

variable (η : ℝ × ℝ) {s : ℝ}

lemma back_eq (s : ℝ) :
    O.back (s,n η) = (s / O.factor η,n (O.source η)) := by
  simp only [back, O.x_eq, factor]

lemma W_eq (hs : s ∈ Icc 0 ((O.polar S.toPolar).X η).T) :
    let ω := O.source η
    let t := s / O.factor η
    components (curry (O.W S)) η s = O.factor η • Turn.vec (O.angle η)
      (Tilt.torsion (S.X ω) (O.shift ω) t (components S.W ω t)) := by
  change project (axes η) (O.f (O.x (n η)) • O.U (O.x (n η))
    (S.shiftW O.b (O.back (s,n η)))) = _
  erw [O.back_eq, O.x_eq, project_smul, O.project_eq,
    S.shiftW_project _ (O.segment S.toPolar _ hs) (O.btan (n_unit _))]
  rfl

lemma J_eq (hs : s ∈ Icc 0 ((O.polar S.toPolar).X η).T) :
    let ω := O.source η
    let t := s / O.factor η
    components (curry (O.J S)) η s = Turn.vec (O.angle η)
      (Tilt.current (S.X ω) (O.shift ω) t (project (axes ω) (S.J (t,n ω)))) := by
  change project (axes η) (O.U (O.x (n η)) (S.shiftJ O.b (O.back (s,n η)))) = _
  erw [O.back_eq, O.x_eq, O.project_eq, S.shiftJ_project _ _ (O.segment S.toPolar _ hs)]
  rfl

lemma e_eq (hs : s ∈ Icc 0 ((O.polar S.toPolar).X η).T) :
    let ω := O.source η
    let t := s / O.factor η
    O.e S (s,n η) = Tilt.energy (S.X ω) (O.shift ω) t
      (project (axes ω) (S.J (t,n ω))) (S.e t (n ω)) := by
  erw [e, O.back_eq, S.shiftE_eq _ _ (O.segment S.toPolar _ hs)]
  rfl

theorem cone : (O.polar S.toPolar).Dominant (curry (O.J S)) (curry (O.e S)) := by
  intro η s hs
  let ω := O.source η
  let t := s / O.factor η
  have hc := O.segment S.toPolar η hs
  have h := S.current_cone ω t hc
  rw [Tilt.gram_sq] at h
  change 0 ≤ O.e S (s,n η) ∧ _ ≤ _ * O.e S (s,n η)
  rw [Tilt.gram_sq, O.J_eq S η hs, O.e_eq S η hs]
  exact Tilt.rescaled_dominant (O.pos η) (O.angle η) s hs.1 (O.shift ω) _ _ h.1 h.2

theorem momentum :
    (O.polar S.toPolar).MomentumEquation (curry (O.W S)) (curry (O.J S)) := by
  refine (O.polar S.toPolar).momentum_of_vector (O.W_C1 S) ?_
  intro η s hs i
  have hJ := O.J_eq S η (Ioo_subset_Icc_self hs)
  dsimp only [n] at hJ
  rw [S.J_eq _ (O.interior S.toPolar η hs)] at hJ
  have h := Tilt.transformed (O.pos η) (O.angle η) S (O.source η) (O.shift (O.source η))
    (Y := (O.polar S.toPolar).X η) (Z := fun t => L ((O.polar S.toPolar).d η t))
    (W := components (curry (O.W S)) η) rfl (fun _ ht => O.L_eq S.toPolar η ht)
    (fun _ ht => O.W_eq S η (Ioo_subset_Icc_self ht)) hs hJ
  exact hasDerivAt_pi.mp h i

def physical : Physical where
  toPolar := O.polar S.toPolar
  W := curry (O.W S)
  Jm := curry (O.J S)
  e := curry (O.e S)
  p := O.scale S.p
  hW := O.W_C1 S
  he := O.e_cont S
  hpc := (O.f_C1.continuous.comp O.x_C2.continuous).mul (S.hpc.comp O.x_C2.continuous)
  hp _ hu := mul_nonneg (O.fpos _).le (S.hp _ (O.xp hu))
  cone := O.cone S
  momentum := O.momentum S

end Observer

end

end NullPenrose.ShearedFit
