module

public import NullPenrose.Characteristic.MaxwellResidual

/-!
# Maxwell flux through a moving terminal cut

The pullback of the two-form on the graph includes both slope terms.
The same calculation applied to the spacetime Hodge dual gives the
electric potential without choosing the angular chart orientation.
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

open Collar (graphPoint cutDir)

namespace TwoForm

variable (W : TwoForm) (T : V3 → ℝ)

def graphFlux (θ φ : ℝ) :=
  let x := nVec θ φ
  W.F (atH (graphPoint T x)) (cutDir T x (eθ θ φ)) (cutDir T x (eφ θ φ))

lemma graphFlux_eq (θ φ : ℝ) :
    let x := nVec θ φ
    let z := (T x,x)
    W.graphFlux T θ φ = W.density z + fderiv ℝ T x (W.current z) := by
  let x := nVec θ φ
  let z := (T x,x)
  have ht : W.current z ⬝ᵥ x = 0 := by
    rw [W.current_dot]
    rw [show z.2 = x from rfl,cross_self,show horizontal 0 = (0:Event) from rfl,map_zero]
  have hd (a : V3) : cutDir T x a = (tgrad T x ⬝ᵥ a) • ell + horizontal a := by
    simp [cutDir,horizontal,ell]
  change W.F (atH z) (cutDir T x (eθ θ φ)) (cutDir T x (eφ θ φ)) =
    W.density z + fderiv ℝ T x (W.current z)
  rw [hd,hd,← tgrad_dot_tan ht,(frameS θ φ).dot_eq (tgrad T x) (W.current z),
    tgrad_tan T x (nVec_dot_self _ _),W.current_dot,W.current_dot,W.density_eq]
  dsimp only [z,x]
  rw [nVec_cross_eθ,nVec_cross_eφ,show horizontal (-eθ θ φ) = -horizontal (eθ θ φ) by
    simp [horizontal]]
  simp only [map_add,map_smul,smul_apply,add_apply,smul_eq_mul,W.self,map_neg,
    W.skew _ (horizontal (eθ θ φ)) ell]
  ring

end TwoForm

theorem Paired.potential {W U : TwoForm} {C : Chart} (h : Paired W U C.M C.S.T)
    (θ φ : ℝ) : C.S.potential (W.field C.S) (nVec θ φ) =
      (U.graphFlux C.S.T θ φ ^ 2 + W.graphFlux C.S.T θ φ ^ 2) / C.S.R (nVec θ φ) := by
  let x := nVec θ φ
  let z := (C.S.T x,x)
  have hz : z ∈ tube C.S.T := ⟨nVec_dot_self _ _,(C.S.hT _ (nVec_dot_self _ _)).le,le_rfl⟩
  have he := h.signed _ hz
  rw [(C.S.smoothJ_near W.radiation hz).eq_of_nhds] at he
  dsimp only [ScreenMetric.potential,ScreenMetric.fieldTrace]
  rw [C.S.rawVolume_eq (θ,φ) hz.2,W.magnetic,W.graphFlux_eq,U.graphFlux_eq]
  change ((C.S.volume z * W.electric z + fderiv ℝ C.S.T x (C.S.rawJ W.radiation z)) ^ 2 +
    (W.density z + fderiv ℝ C.S.T x (W.current z)) ^ 2) / C.S.R x = _
  rcases he with he|he
  · obtain ⟨hf,hg⟩ := Prod.mk.inj he
    rw [hf,hg]
  · have hf := congrArg Prod.fst he
    have hg := congrArg Prod.snd he
    dsimp only [Prod.fst_neg,Prod.snd_neg] at hf hg
    rw [hf,hg,map_neg,← neg_add,neg_sq]

end EM

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
