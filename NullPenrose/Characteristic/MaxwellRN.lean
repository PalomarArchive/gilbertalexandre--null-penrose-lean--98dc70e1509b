module

public import NullPenrose.Characteristic.MaxwellOptimal

/-!
# Einstein–Maxwell equations and pressure at equality

The constrained fields saturate all four Einstein equations in
the null direction. The transverse expansion has exactly the
Reissner–Nordström form, including the cosmological term.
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

open EM NullPenrose.ChargedPenrose

namespace Chart.Coulomb

variable {C : Chart} {W : TwoForm} {ν : ℝ} (h : C.Coulomb W ν)
include h

lemma trace_square (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    let z := (s,nVec ω.1 ω.2)
    let Q := C.S.charge (W.field C.S)
    W.electric z ^ 2 + (W.field C.S).b z ^ 2 = (Q / (s+C.S.aC)^2)^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,hp,hb⟩ := h ω s hs
  dsimp only
  rw [hp,hb,div_pow,div_pow,div_pow,← add_div,ScreenMetric.charge,
    Real.sq_sqrt (by positivity)]
  rfl

theorem pressure (ha : ChargedPenrose.ae ν (C.S.charge (W.field C.S)) ≤ C.S.aC)
    (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    let z := (s,nVec ω.1 ω.2)
    let r := s + C.S.aC
    let Q := C.S.charge (W.field C.S)
    C.expansion z (axes ω 0) (axes ω 1) =
      -(1/r) * (1 - 2 * mCharged ν Q C.S.aC / r + Q ^ 2 / r ^ 2 + ν * r ^ 2) := by
  dsimp only
  rw [(h ω s hs).2.2.2.1,mCharged,bStar,max_eq_left ha,phiQ]
  have hu := C.S.aC_pos
  have hr := add_pos_of_nonneg_of_pos hs.1 hu
  field_simp
  ring

lemma residual_frame (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    let z := (s,nVec ω.1 ω.2)
    let R := W.residual C.M (rulingFrame C ω s) ν (atH z) ell
    R ell = 0 ∧ R other = 0 ∧ ∀ i, R (horizontal (axes ω i)) = 0 := by
  let z := (s,nVec ω.1 ω.2)
  let T := rulingFrame C ω s
  have he (a : Event) : W.residual C.M T ν (atH z) ell a =
      C.stress ν z (axes ω 0) (axes ω 1) a - W.stress C.M T (atH z) ell a := by
    dsimp only [T,rulingFrame]
    rw [TwoForm.residual,Tetrad.einstein_standard]
    rfl
  obtain ⟨_,_,_,_,hl,ha,hn,hw,_,_⟩ := h ω s hs
  refine ⟨?_,?_,fun i => ?_⟩
  · rw [he,hl,W.screen_ll C ω hs,hw]
    simp [project]
  · rw [he,hn,W.screen_ln C ω hs,h.trace_square ω hs,sub_self]
  · have hz : C.S.starTrace (W.field C.S) z = 0 := by
      change crossProduct z.2 ((1 / C.S.rawVolume z) • adjugate z.2 (C.S.q z) (W.radiation z)) = 0
      rw [hw,map_zero,smul_zero,map_zero]
    rw [he,ha,W.screen_mixed C ω hs (Screen.tangent (axes_frame ω) i),hz,hw]
    simp

theorem residual {z : Base} (hz : z ∈ tube C.S.T) {T : Tetrad} (ht : T.Valid C.M (atH z))
    {a : Event} (ha : Tan z.2 a) :
    W.residual C.M T ν (atH z) ell a = 0 := by
  rcases z with ⟨s,x⟩
  obtain ⟨θ,φ,rfl⟩ := SphereGreenOperator.exists_nVec_eq hz.1
  let ω := (θ,φ)
  let K := rulingFrame C ω s
  have hk : K.Valid C.M (atH (s,nVec θ φ)) := C.valid hz (axes_frame ω)
  have hf := W.residual_linear C.M K ν (atH (s,nVec θ φ)) ell
  obtain ⟨hl,hn,he⟩ := h.residual_frame ω hz.2
  have hd := (axes_frame ω).decomp a.2.2
  rw [show a.2.2 ⬝ᵥ nVec ω.1 ω.2 = 0 from ha,zero_smul,add_zero] at hd
  rw [W.residual_frame hk ht,decomp a,hf.map_add,hf.map_add,hf.map_smul,hf.map_smul,hl,hn,
    hd,horizontal_add,horizontal_smul,horizontal_smul,hf.map_add,hf.map_smul,hf.map_smul,
    he,he]
  simp

end Chart.Coulomb

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
