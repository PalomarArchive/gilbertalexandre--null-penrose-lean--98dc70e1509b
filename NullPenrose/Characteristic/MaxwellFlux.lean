module

public import NullPenrose.Characteristic.MaxwellConservation

/-!
# Einstein–Maxwell flux in a general sheared screen

The unconstrained transverse components cancel from the two null
contractions and the angular current. The three formulas use the
same Hodge sign as the pullback of the spacetime dual.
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

def rulingFrame (C : Chart) (ω : ℝ × ℝ) (s : ℝ) :=
  let z := (s,nVec ω.1 ω.2)
  Tetrad.standard (C.B z (axes ω 0)) (C.B z (axes ω 1))

namespace TwoForm

variable (W : TwoForm) (C : Chart) (ω : ℝ × ℝ) {s : ℝ}
  (hs : s ∈ Icc 0 (C.S.T (nVec ω.1 ω.2)))

local notation "x" => nVec (Prod.fst ω) (Prod.snd ω)
local notation "z" => (s,x)
local notation "T" => rulingFrame C ω s
local notation "D" => W.field C.S

include hs

lemma screen_ll :
    let v := project (axes ω) (W.radiation z)
    W.stress C.M (T) (atH z) ell ell =
      2 * ((inverse (skyBlock C.S.q ω s) *ᵥ v) ⬝ᵥ v) := by
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have hh := W.ll (C.valid hz (axes_frame ω))
  dsimp only [Tetrad.standard] at hh
  have h : IsLinearMap ℝ (fun a => W.radiation z ⬝ᵥ a) :=
    ⟨fun _ _ => dotProduct_add ..,fun _ _ => dotProduct_smul ..⟩
  dsimp only
  rw [C.frame_norm ω hs _ h (J := project (axes ω) (W.radiation z)) (fun _ => rfl)]
  rw [W.frame_wave C ω,W.frame_wave C ω] at hh
  exact hh

lemma screen_ln : W.stress C.M (T) (atH z) ell other =
    W.electric z ^ 2 + (D).b z ^ 2 := by
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have hh := W.ln (C.valid hz (axes_frame ω))
  dsimp only [Tetrad.standard] at hh
  rw [W.frame_magnetic C ω hs] at hh
  exact hh

lemma screen_mixed {a : V3} (ha : a ⬝ᵥ x = 0) :
    W.stress C.M (T) (atH z) ell (horizontal a) =
      2 * (W.electric z * (W.radiation z ⬝ᵥ a) - (D).b z * (C.S.starTrace (D) z ⬝ᵥ a)) := by
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,hs⟩
  have hu := W.lu (C.valid hz (axes_frame ω))
  have hv := W.lv (C.valid hz (axes_frame ω))
  dsimp only [Tetrad.standard] at hu hv
  rw [W.frame_wave C ω,W.frame_wave C ω,W.frame_magnetic C ω hs] at hu hv
  let f := W.stress C.M (T) (atH z) ell
  have hl : IsLinearMap ℝ f := W.stress_linear _ _ _ _
  have hh := C.star_components ω (D) hs
  change f (C.B z (axes ω 0)) = 2 * (W.electric z * _ + _) at hu
  change f (C.B z (axes ω 1)) = 2 * (W.electric z * _ - _) at hv
  dsimp only [Chart.B] at hu hv
  change f (horizontal a) = _
  rw [C.frame_decompose hz (axes_frame ω) ha,horizontal_add,horizontal_smul,horizontal_smul,
    hl.map_add,hl.map_smul,hl.map_smul,hu,hv]
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,hh.1,hh.2]
  change _ = 2 * (_ * _ - _ * (_ * -(W.radiation z ⬝ᵥ _) + _ * (W.radiation z ⬝ᵥ _)))
  ring

end TwoForm

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
