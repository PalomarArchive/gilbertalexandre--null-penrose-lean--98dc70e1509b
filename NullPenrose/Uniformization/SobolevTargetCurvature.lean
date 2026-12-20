module

public import NullPenrose.Uniformization.SobolevTransportFrame

/-!
# Curvature on the terminal sky

The commutator of the target connection on the generator sphere
is the sum of the unit round curvature and a skew derivative of the
logarithmic radius gradient. In two dimensions the quadratic skew
commutator vanishes, leaving the round divergence.
-/

@[expose] public section

set_option maxHeartbeats 800000

namespace NullPenrose.Uniformization.Bondi.Luminosity

noncomputable section

open MeasureTheory Filter Topology Set
open NullPenrose.Fit NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky GeometricPullback Ambient
open scoped ContDiff


open AngularFrame

namespace SkyChart

variable {p : Ex} (C : SkyChart p)

open FG (skew skew_apply)

variable {V W Z : Sph → V3}

lemma D_skew (hv : Smooth 1 V) (hw : Smooth 1 W) (hz : Smooth 1 Z) (i : Idx) (x : Sph) :
    D i (fun t => skew (V t) (W t) (Z t)) x =
      skew (D i V x) (W x) (Z x) + skew (V x) (D i W x) (Z x) +
        skew (V x) (W x) (D i Z x) := by
  simp only [skew_apply]
  rw [D_sub i x ((hv.dot hz).smul hw) ((hw.dot hz).smul hv),
    D_smul i x (hv.dot hz) hw, D_smul i x (hw.dot hz) hv,
    D_dot i x hv hz, D_dot i x hw hz, add_smul, add_smul]
  abel

lemma smooth_skew (hv : Smooth 1 V) (hw : Smooth 1 W) (hz : Smooth 1 Z) :
    Smooth 1 (fun t => skew (V t) (W t) (Z t)) :=
  ((hv.dot hz).smul hw).sub ((hw.dot hz).smul hv)

lemma smooth_baseD (hv : Smooth 2 V) (i : Idx) : Smooth 1 (C.baseD i V) := by
  have h := hv.derivative_one i
  exact h.sub ((C.smooth_y1.dot h).smul C.smooth_y1)

lemma D_normal (hv : Smooth 1 V) (ht : ∀ x, C.y x ⬝ᵥ V x = 0) (i : Idx) (x : Sph) :
    C.y x ⬝ᵥ D i V x = -(C.U i x ⬝ᵥ V x) := by
  have h := D_dot i x C.smooth_y1 hv
  rw [show (fun t => C.y t ⬝ᵥ V t) = fun _ => 0 from funext ht,D_const,C.D_y] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

lemma baseD_twice (hv : Smooth 2 V) (ht : ∀ x, C.y x ⬝ᵥ V x = 0) (i j : Idx) (x : Sph) :
    C.baseD i (C.baseD j V) x =
      C.baseD i (D j V) x + (C.U j x ⬝ᵥ V x) • C.U i x := by
  have hh := hv.derivative_one j
  have he : C.baseD j V = fun t => D j V t - (C.y t ⬝ᵥ D j V t) • C.y t := rfl
  rw [he,baseD,D_sub i x hh ((C.smooth_y1.dot hh).smul C.smooth_y1),
    D_smul i x (C.smooth_y1.dot hh) C.smooth_y1,map_sub,map_add,map_smul,map_smul,
    show project (C.y x) (C.y x) = 0 from project_self (C.φ x),smul_zero,zero_add,
    C.D_y,project_eq (C.U_tangent i x), C.D_normal hv.first ht,neg_smul,sub_neg_eq_add]
  rfl

lemma baseD_comm (hv : Smooth 2 V) (ht : ∀ x, C.y x ⬝ᵥ V x = 0) (i j : Idx) (x : Sph) :
    C.baseD i (C.baseD j V) x - C.baseD j (C.baseD i V) x -
      (pt x i • C.baseD j V x - pt x j • C.baseD i V x) =
      skew (C.U j x) (C.U i x) (V x) := by
  have h : C.baseD i (D j V) x - C.baseD j (D i V) x =
      pt x i • C.baseD j V x - pt x j • C.baseD i V x := by
    unfold baseD
    rw [← map_sub,bracket hv,map_sub,map_smul,map_smul]
  rw [C.baseD_twice hv ht,C.baseD_twice hv ht,← h,skew_apply]
  abel

lemma baseD_U (i j : Idx) (x : Sph) :
    C.baseD i (C.U j) x - C.baseD j (C.U i) x =
      pt x i • C.U j x - pt x j • C.U i x := by
  rw [baseD,baseD,← map_sub,D_U,D_U,rhs_bracket,map_sub,map_smul,map_smul,
    project_eq (C.U_tangent j x), project_eq (C.U_tangent i x)]

lemma pull_twice (hv : Smooth 2 V) (i j : Idx) (x : Sph) (ht : C.y x ⬝ᵥ V x = 0) :
    C.pull i (C.pull j V) x =
      C.baseD i (C.baseD j V) x +
        (skew (C.baseD i C.H x) (C.U j x) (V x) +
          skew (C.H x) (C.baseD i (C.U j) x) (V x) +
          skew (C.H x) (C.U j x) (C.baseD i V x)) +
        (skew (C.H x) (C.U i x) (C.baseD j V x) +
          skew (C.H x) (C.U i x) (skew (C.H x) (C.U j x) (V x))) := by
  have h₁ := C.smooth_baseD hv j
  have h₂ := smooth_skew C.smooth_H (C.smooth_U j).first hv.first
  unfold pull
  rw [baseD,D_add i x h₁ h₂,map_add,D_skew C.smooth_H (C.smooth_U j).first hv.first,
    FG.project_skew (C.H_tangent x) (C.U_tangent j x) ht,map_add]
  rfl

lemma skew_bracket (i j : Idx) (x : Sph) (v : V3) :
    skew (C.H x) (C.baseD i (C.U j) x) v - skew (C.H x) (C.baseD j (C.U i) x) v =
      pt x i • skew (C.H x) (C.U j x) v - pt x j • skew (C.H x) (C.U i x) v := by
  rw [sub_eq_iff_eq_add.mp (C.baseD_U i j x)]
  simp only [skew_apply,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  module

def commutator (i j : Idx) (V : Sph → V3) (x : Sph) :=
  C.pull i (C.pull j V) x - C.pull j (C.pull i V) x -
    (pt x i • C.pull j V x - pt x j • C.pull i V x)

def targetCurvature (x : Sph) (a b : V3) :=
  1 - (fderiv ℝ C.M.H (C.y x) a ⬝ᵥ a + fderiv ℝ C.M.H (C.y x) b ⬝ᵥ b)

/-- The target formula before contraction with the metric. -/
theorem target_commutator (hv : Smooth 2 V) (ht : ∀ x, C.y x ⬝ᵥ V x = 0)
    (i j : Idx) {x : Sph} {a b : V3} (F : Frame a b (C.y x)) :
    C.commutator i j V x = C.targetCurvature x a b • skew (C.U j x) (C.U i x) (V x) := by
  have h (l : Idx) :
      C.baseD l C.H x = project (C.y x) (fderiv ℝ C.M.H (C.y x) (C.U l x)) := by
    rw [baseD,D_H]
  have he := FG.skew_trace F (C.U_tangent j x) (C.U_tangent i x) (fderiv ℝ C.M.H (C.y x)) (V x)
  rw [← h,← h] at he
  have hb := C.skew_bracket i j x (V x)
  have hs := C.baseD_comm hv ht i j x
  have hc := FG.skew_comm F (C.H_tangent x) (C.U_tangent i x) (C.U_tangent j x) (V x)
  rw [commutator,C.pull_twice hv _ _ x (ht x),C.pull_twice hv _ _ x (ht x),
    pull,pull,smul_add,smul_add,targetCurvature,sub_smul,one_smul,← he,← hs]
  rw [sub_eq_iff_eq_add.mp hb,hc]
  abel

end SkyChart

end

end NullPenrose.Uniformization.Bondi.Luminosity
