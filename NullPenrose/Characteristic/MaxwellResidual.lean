module

public import NullPenrose.Characteristic.MaxwellFlux

/-!
# The directional energy condition for the non-Maxwell stress

Testing the actual remainder on future causal vectors recovers the
two nonnegativity conditions and the mixed inequality in the
inverse metric of the same screen.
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

variable (W : TwoForm) {C : Chart} (h : C.S.NullConvergence) (ν : ℝ)
  (ω : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2)))

local notation "x" => nVec (Prod.fst ω) (Prod.snd ω)
local notation "z" => (s,x)
local notation "T" => rulingFrame C ω s
local notation "D" => W.field C.S
local notation "R" => W.residual C.M (T) ν (atH z) ell

include hs

lemma residual_ll :
    let v := project (axes ω) (W.radiation z)
    (R) ell = 2 * (C.S.j ω s - (inverse (skyBlock C.S.q ω s) *ᵥ v) ⬝ᵥ v) := by
  have he : (T).einstein C.M ν (atH z) ell ell = 2 * C.S.j ω s := by
    rw [rulingFrame,Tetrad.einstein_standard]
    exact C.null_stress ν ω hs
  dsimp only
  rw [residual,he,W.screen_ll C ω hs,mul_sub]

lemma residual_ln :
    (R) other = (C.data h).energy ν z - (W.electric z ^ 2 + (D).b z ^ 2) := by
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have he : (T).einstein C.M ν (atH z) ell other = (C.data h).energy ν z := by
    rw [rulingFrame,Tetrad.einstein_standard]
    change C.stress ν z (axes ω 0) (axes ω 1) other = _
    rw [C.stress_other h hz (axes_frame ω),(C.data h).energy_eq hz (axes_frame ω)]
  rw [residual,he,W.screen_ln C ω hs]

include h in
lemma residual_mixed :
    let I := C.S.Jm C.M.torsion ω s -
      (2:ℝ) • (W.electric z • project (axes ω) (W.radiation z) -
        (D).b z • project (axes ω) (C.S.starTrace (D) z))
    (R) (T).u ^ 2 + (R) (T).v ^ 2 = (inverse (skyBlock C.S.q ω s) *ᵥ I) ⬝ᵥ I := by
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have he (i : Fin 2) :
      (T).einstein C.M ν (atH z) ell (horizontal (axes ω i)) = C.S.Jm C.M.torsion ω s i := by
    rw [rulingFrame,Tetrad.einstein_standard]
    change C.stress ν z (axes ω 0) (axes ω 1) (horizontal (axes ω i)) = _
    rw [C.stress_mixed h hz (axes_frame ω) ν (Screen.tangent (axes_frame ω) i)]
    exact (C.S.collar_ricci h C.M.torsion (C.P h) C.torsion_C2 (C.P_C2 h) ω hs).2 i
  have hl := W.residual_linear C.M (T) ν (atH z) ell
  have hf : IsLinearMap ℝ (fun a => (R) (horizontal a)) :=
    ⟨fun a b => by rw [horizontal_add,hl.map_add],
      fun r a => by rw [horizontal_smul,hl.map_smul]⟩
  dsimp only
  symm
  apply C.frame_norm ω hs _ hf
  intro i
  rw [residual,he,W.screen_mixed C ω hs (Screen.tangent (axes_frame ω) i)]
  rfl

end TwoForm

theorem OnChart.remaining {C : Chart} {ν : ℝ} {W : TwoForm} (h : OnChart W C ν)
    (hc : C.S.NullConvergence) (ω : ℝ × ℝ) (s : ℝ) (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2))) :
    C.S.remaining C.M.torsion ((C.data hc).energy ν) (W.field C.S) ω s := by
  let z := (s,nVec ω.1 ω.2)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  let T := rulingFrame C ω s
  let f := W.residual C.M T ν (atH z) ell
  have ht : T.Valid C.M (atH z) := C.valid hz (axes_frame ω)
  have hh : ∀ a, Affine.Future T C.M (atH z) a → 0 ≤ f a := by
    intro a ha
    exact h z hz _ _ (axes_frame ω) a
      ⟨ha.1,neg_nonpos.mp ((C.null_product hz a).2.symm.trans_le ha.2.2.1),
        neg_nonpos.mp ((C.null_product hz a).1.symm.trans_le ha.2.1),ha.2.2.2⟩
  obtain ⟨hj,hb,hm⟩ := (ht.cone_iff (W.residual_linear C.M T ν (atH z) ell)).mp hh
  change f ell ≥ 0 at hj
  change f other ≥ 0 at hb
  change _ ≤ 2 * f ell * f other at hm
  dsimp only [f,T,z] at hj hb hm
  rw [W.residual_ll ν ω hs] at hj hm
  rw [W.residual_ln hc ν ω hs] at hb hm
  rw [W.residual_mixed hc ν ω hs,← mul_assoc,show (2:ℝ)*2=4 by norm_num] at hm
  exact ⟨nonneg_of_mul_nonneg_right hj (by norm_num),hb,hm⟩

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
