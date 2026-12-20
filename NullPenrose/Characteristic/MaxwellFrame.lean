module

public import NullPenrose.Characteristic.MaxwellSign

/-!
# Area form and orthonormal components in the parallel frame

The positive coframe determinant fixes the magnetic orientation.
The inverse coframe sends a round frame to an oriented orthonormal
pair for the physical metric.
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

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

open NullPenrose.ShearedFit.Horizon.Gaussian.Affine

namespace Chart

variable (C : Chart)

lemma frame_decompose {z : Base} (hz : z ∈ tube C.S.T) {u v : V3}
    (F : Frame u v z.2) {w : V3} (hw : w ⬝ᵥ z.2 = 0) :
    w = (C.E z w ⬝ᵥ u) • C.I z u + (C.E z w ⬝ᵥ v) • C.I z v := by
  have he := congrArg (C.I z) (F.decomp (C.E z w))
  rw [C.inverse_frame hz hw,(C.E_plane hz.1).tangent,zero_smul,add_zero,map_add,
    map_smul,map_smul] at he
  exact he

lemma frame_ext {z : Base} (hz : z ∈ tube C.S.T) {u v : V3}
    (F : Frame u v z.2) {a b : V3} (ha : a ⬝ᵥ z.2 = 0) (hb : b ⬝ᵥ z.2 = 0)
    (hu : a ⬝ᵥ C.I z u = b ⬝ᵥ C.I z u) (hv : a ⬝ᵥ C.I z v = b ⬝ᵥ C.I z v) : a = b := by
  have hh {w : V3} (hw : w ⬝ᵥ z.2 = 0) : a ⬝ᵥ w = b ⬝ᵥ w := by
    rw [C.frame_decompose hz F hw,dotProduct_add,dotProduct_add,dotProduct_smul,
      dotProduct_smul,dotProduct_smul,dotProduct_smul,hu,hv]
  exact tangent_ext F ha hb (hh F.hux) (hh F.hvx)

lemma frame_area (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    (skyBlock C.I ω s).det = (C.S.volume (s,nVec ω.1 ω.2))⁻¹ := by
  have he := congrArg Matrix.det
    (inverse_left (skyBlock C.S.Q ω s) (C.S.Q_positive _ hs).ne')
  rw [Matrix.det_mul,Matrix.det_one,C.S.Q_volume ω hs] at he
  rw [C.I_block]
  exact eq_inv_of_mul_eq_one_left he

lemma oriented (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) (w : V3) :
    let z := (s,nVec ω.1 ω.2)
    triple w (C.I z (axes ω 0)) (C.I z (axes ω 1)) =
      (w ⬝ᵥ z.2) / C.S.volume z := by
  let z := (s,nVec ω.1 ω.2)
  have hp := (C.I_plane (z := z) (nVec_dot_self _ _)).tangent
  dsimp only
  rw [(axes_frame ω).triple_eq,hp,hp,div_eq_mul_inv,← C.frame_area ω hs]
  simp only [skyBlock,block,Matrix.det_fin_two,Matrix.of_apply]
  ring

lemma inv_pair {z : Base} (hz : z ∈ tube C.S.T) (w : V3) {u : V3} (hu : u ⬝ᵥ z.2 = 0) :
    C.E z (invQ C.S z w) ⬝ᵥ u = w ⬝ᵥ C.I z u := by
  have ht := (C.I_plane (z := z) hz.1).tangent u
  have he := invQ_pair hz w ht
  have hf := congrArg (fun A : Endo => A (invQ C.S z w) ⬝ᵥ C.I z u) (C.level hz)
  simp only [tangentPart_apply,tproj_dot_tan ht,Screen.proj_eq
    ((invQ_plane C.S hz.1).tangent _),ContinuousLinearMap.comp_apply,dual_dot,
    C.frame_inverse hz hu] at hf
  rw [dotProduct_comm,← hf,he]

lemma inverse_decompose {z : Base} (hz : z ∈ tube C.S.T) {u v : V3}
    (F : Frame u v z.2) (w : V3) :
    invQ C.S z w = (w ⬝ᵥ C.I z u) • C.I z u + (w ⬝ᵥ C.I z v) • C.I z v := by
  rw [C.frame_decompose hz F ((invQ_plane C.S hz.1).tangent _),
    C.inv_pair hz w F.hux,C.inv_pair hz w F.hvx]

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
