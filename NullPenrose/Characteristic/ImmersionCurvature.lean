module

public import NullPenrose.Characteristic.ImmersionJets

/-!
# The four-index curvature in a parametrized spacetime patch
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

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Patch
variable (F : Patch E)

def tetrad (u v : Event) : Basis4 E := ⟨F.L ell,F.L other,F.L u,F.L v⟩

variable (M : Ambient E) [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 4)
    {u v : Event} (ht : (F.tetrad u v).Valid M F.y)

include hd ht

lemma contract (a b c e : Event) :
    Coordinates.screen (F.metric M) u v a b c e -
      Coordinates.normals (F.metric M) a b c e =
    (F.tetrad u v).contract (M.K F.y (F.L a) (F.L b)) (M.K F.y (F.L c) (F.L e)) +
      M.K F.y (F.L a) (F.L b) (F.H 0 c e) +
      M.K F.y (F.L c) (F.L e) (F.H 0 a b) +
      M.g F.y (F.H 0 a b) (F.H 0 c e) := by
  let X (a b : Event) := M.K F.y (F.L a) (F.L b)
  let Y (a b : Event) := M.g F.y (F.H 0 a b)
  let T := F.tetrad u v
  have he : Coordinates.screen (F.metric M) u v a b c e -
      Coordinates.normals (F.metric M) a b c e =
      T.contract (fun w => X a b w + Y a b w) (fun w => X c e w + Y c e w) := by
    simp only [Coordinates.screen,Coordinates.normals,F.lower]
    change _ = (X a b (F.L u) + Y a b (F.L u)) * (X c e (F.L u) + Y c e (F.L u)) +
      (X a b (F.L v) + Y a b (F.L v)) * (X c e (F.L v) + Y c e (F.L v)) -
      (X a b (F.L ell) + Y a b (F.L ell)) * (X c e (F.L other) + Y c e (F.L other)) -
      (X a b (F.L other) + Y a b (F.L other)) * (X c e (F.L ell) + Y c e (F.L ell))
    dsimp only [X,Y]
    ring
  have hg (a b c e : Event) : T.contract (X a b) (Y c e) =
      X a b (F.H 0 c e) := ht.contract_metric hd (M.lowerForm F.y _ _) _
  have hp : T.contract (Y a b) (Y c e) = M.g F.y (F.H 0 a b) (F.H 0 c e) :=
    ht.contract_pair hd _ _
  rw [he,T.contract_add,T.contract_add',T.contract_add',T.contract_symm (Y a b) (X c e),
    hg,hg,hp]
  dsimp only [X,T]
  ring

theorem riemann (a b c e : Event) :
    Coordinates.R (F.metric M) u v a b c e =
      (F.tetrad u v).R M F.y (F.L a) (F.L b) (F.L c) (F.L e) := by
  rw [Coordinates.R,F.principal,F.contract M hd ht,F.contract M hd ht,Basis4.R]
  ring

end Patch

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
