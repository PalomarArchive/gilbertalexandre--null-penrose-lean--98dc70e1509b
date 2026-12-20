module

public import NullPenrose.Characteristic.MaxwellFrame

/-!
# Components of covectors and the angular Hodge operator

The density-weighted inverse metric is used both in Maxwell's
equations and in the graph correction. In the parallel orthonormal
frame its Hodge operator is a quarter-turn.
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

variable (C : Chart) (ω : ℝ × ℝ) {s : ℝ}

lemma frame_value (s : ℝ) (f : V3 → ℝ) (hf : IsLinearMap ℝ f)
    {J : Plane} (h : ∀ i, J i = f (axes ω i)) (i : Fin 2) :
    let z := (s,nVec ω.1 ω.2)
    NullConstraints.evF (skyBlock C.S.Q ω s) J i = f (C.I z (axes ω i)) := by
  let z := (s,nVec ω.1 ω.2)
  have he := (axes_frame ω).decomp (C.I z (axes ω i))
  rw [(C.I_plane (z := z) (nVec_dot_self _ _)).tangent,zero_smul,add_zero] at he
  dsimp only
  rw [NullConstraints.evF,← Parallel.inverse_entry,← Parallel.inverse_entry,← C.I_block,h,h]
  conv_rhs => rw [he]
  simp only [skyBlock,block,Matrix.of_apply,hf.map_add,hf.map_smul,smul_eq_mul,z]
  ring

lemma frame_norm (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) (f : V3 → ℝ)
    (hf : IsLinearMap ℝ f) {J : Plane} (h : ∀ i, J i = f (axes ω i)) :
    let z := (s,nVec ω.1 ω.2)
    (inverse (skyBlock C.S.q ω s) *ᵥ J) ⬝ᵥ J =
      f (C.I z (axes ω 0)) ^ 2 + f (C.I z (axes ω 1)) ^ 2 := by
  dsimp only
  rw [← C.S.Q_metric ω hs,Parallel.norm_sq (C.S.Q_positive _ hs).ne',
    C.frame_value ω s f hf h,C.frame_value ω s f hf h]

lemma raised (W : Base → V3) {z : Base} (hz : z ∈ tube C.S.T) :
    C.S.rawJ W z = C.S.volume z • invQ C.S z (W z) := by
  have he : C.S.rawVolume z = C.S.volume z :=
    congrArg Real.sqrt (C.S.det_rep.choose_spec.2.2.1 hz).symm
  have hv : C.S.determinant z = C.S.volume z ^ 2 := (Real.sq_sqrt (C.S.determinant_pos z).le).symm
  rw [ScreenMetric.rawJ,he,invQ,smul_apply,smul_smul,hv]
  congr 1
  field_simp [(C.S.volume_pos z).ne']

lemma star_components (W : RN.Maxwell.Field) (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    let z := (s,nVec ω.1 ω.2)
    let u := C.I z (axes ω 0)
    let v := C.I z (axes ω 1)
    C.S.starTrace W z ⬝ᵥ u = -(W.t z ⬝ᵥ v) ∧ C.S.starTrace W z ⬝ᵥ v = W.t z ⬝ᵥ u := by
  let z := (s,nVec ω.1 ω.2)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have he : triple z.2 (C.I z (axes ω 0)) (C.I z (axes ω 1)) = 1/C.S.volume z :=
    (C.oriented ω hs z.2).trans (by rw [show z.2 ⬝ᵥ z.2 = 1 from hz.1])
  have hv := C.S.volume_pos z
  change (crossProduct z.2 (C.S.rawJ W.t z)) ⬝ᵥ C.I z (axes ω 0) =
    -(W.t z ⬝ᵥ C.I z (axes ω 1)) ∧ (crossProduct z.2 (C.S.rawJ W.t z)) ⬝ᵥ
    C.I z (axes ω 1) = W.t z ⬝ᵥ C.I z (axes ω 0)
  rw [C.raised W.t hz,C.inverse_decompose hz (axes_frame ω)]
  have hc (a b : V3) : crossProduct z.2 a ⬝ᵥ b = triple z.2 a b :=
    (dotProduct_comm ..).trans (triple_product_permutation ..)
  have hz' (a : V3) : triple z.2 a a = 0 := by simp [triple]
  have hh : triple z.2 (C.I z (axes ω 1)) (C.I z (axes ω 0)) = -(1/C.S.volume z) := by
    rw [triple_swap23,he]
  simp only [hc,triple_smul_mid,triple_add_mid,he,hh,hz']
  constructor <;> field_simp <;> ring

end Chart

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
