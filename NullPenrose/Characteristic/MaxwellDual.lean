module

public import NullPenrose.Characteristic.MaxwellScreen

/-!
# Pullbacks of the Maxwell field and its Hodge dual

Both the density and the radiation one-form of the dual acquire the
same orientation sign. Rotating the latter with the round area form
gives the physical inverse metric density.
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

namespace EM

namespace TwoForm

variable (C : Chart) (W : TwoForm) (ω : ℝ × ℝ) {s : ℝ}
  (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2)))

include hs

lemma frame_magnetic :
    let z := (s,nVec ω.1 ω.2)
    W.F (atH z) (C.B z (axes ω 0)) (C.B z (axes ω 1)) = (W.field C.S).b z := by
  dsimp only [Chart.B]
  rw [W.angular]
  exact C.oriented ω hs _

omit hs in
lemma frame_wave (i : Fin 2) :
    let z := (s,nVec ω.1 ω.2)
    W.F (atH z) ell (C.B z (axes ω i)) =
      W.radiation z ⬝ᵥ C.I z (axes ω i) :=
  (W.radiation_dot (z := (s,nVec ω.1 ω.2))
    ((C.I_plane (z := (s,nVec ω.1 ω.2)) (nVec_dot_self _ _)).tangent _)).symm

end TwoForm

namespace Paired

variable {W U : TwoForm} {C : Chart} (h : Paired W U C.M C.S.T)

include h

theorem trace (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    let z := (s,nVec ω.1 ω.2)
    ∃ σ : ℝ, σ^2 = 1 ∧ U.density z = σ * (C.S.volume z * W.electric z) ∧
      U.radiation z = σ • C.S.starTrace (W.field C.S) z := by
  let z := (s,nVec ω.1 ω.2)
  let T := Tetrad.standard (C.B z (axes ω 0)) (C.B z (axes ω 1))
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  obtain ⟨σ,H⟩ := (h z hz).hodge T (C.valid hz (axes_frame ω))
  have hh : (U.field C.S).b z = -σ * W.electric z :=
    (U.frame_magnetic C ω hs).symm.trans H.uv
  refine ⟨-σ,by rw [neg_sq,H.unit],?_,?_⟩
  · change U.density z = _
    rw [← U.magnetic C.S z,hh]
    ring
  · have ht : C.S.starTrace (W.field C.S) z ⬝ᵥ z.2 = 0 := cross_self_dot _ _
    have hh' := C.star_components ω (W.field C.S) hs
    refine C.frame_ext hz (axes_frame ω) (tproj_tangent hz.1 _) ?_ ?_ ?_
    · rw [smul_dotProduct,ht,smul_zero]
    · change U.radiation z ⬝ᵥ C.I z (axes ω 0) = _
      rw [smul_dotProduct,hh'.1,smul_eq_mul,neg_mul_neg,← U.frame_wave C ω (s := s)]
      exact H.lu.trans (congrArg (fun r => σ*r) (W.frame_wave C ω (s := s) 1))
    · change U.radiation z ⬝ᵥ C.I z (axes ω 1) = _
      rw [smul_dotProduct,hh'.2,← U.frame_wave C ω (s := s)]
      exact H.lv.trans (congrArg (fun r => -σ*r) (W.frame_wave C ω (s := s) 0))

theorem signed (z : Base) (hz : z ∈ tube C.S.T) :
    let R := (U.density z,U.current z)
    let A := (C.S.volume z * W.electric z,C.S.smoothJ W.radiation z)
    R = A ∨ R = - A := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let z := (s,nVec θ φ)
  obtain ⟨σ,hσ,he,ht⟩ := h.trace (θ,φ) hz.2
  have hu : C.S.rawJ W.radiation z ⬝ᵥ z.2 = 0 := by
    rw [ScreenMetric.rawJ,smul_dotProduct,adj_tangent hz.1,smul_zero]
  have hj : U.current z = σ • C.S.smoothJ W.radiation z := by
    change U.radiation z ⨯₃ z.2 = _
    rw [ht,ScreenMetric.starTrace,map_smul,LinearMap.smul_apply,cross_cross_eq_smul_sub_smul,
      show z.2 ⬝ᵥ z.2 = 1 from hz.1,one_smul]
    change σ • (C.S.rawJ W.radiation z - (C.S.rawJ W.radiation z ⬝ᵥ z.2) • z.2) = _
    rw [hu,zero_smul,sub_zero,(C.S.smoothJ_near _ hz).eq_of_nhds]
  rcases sq_eq_one_iff.mp hσ with rfl|rfl
  · left
    exact Prod.ext (he.trans (one_mul _)) (hj.trans (one_smul ℝ _))
  · right
    exact Prod.ext (he.trans (neg_one_mul _)) (hj.trans (neg_one_smul ℝ _))

end Paired

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
