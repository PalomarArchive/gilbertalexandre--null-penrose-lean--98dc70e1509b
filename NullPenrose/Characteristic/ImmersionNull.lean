module

public import NullPenrose.Characteristic.ImmersionCylinder
public import NullPenrose.Characteristic.LorentzScreen

/-!
# Null splitting from the ambient first fundamental form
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


namespace Cylinder

/-- Conditions involving only the two null normals and the inclusion of
the level sphere into the original spacetime. -/
structure NullAt (S : Cylinder E) (M : Ambient E) (z : Base) : Prop where
  sphere : z.2 ∈ S2
  ll : M.g (S.e z) (S.L z) (S.L z) = 0
  ln : M.g (S.e z) (S.L z) (S.n z) = -1
  nn : M.g (S.e z) (S.n z) (S.n z) = 0
  left : ∀ v, v ⬝ᵥ z.2 = 0 → M.g (S.e z) (S.L z) (S.angular z v) = 0
  right : ∀ v, v ⬝ᵥ z.2 = 0 → M.g (S.e z) (S.n z) (S.angular z v) = 0
  pos : ∀ v, v ⬝ᵥ z.2 = 0 → v ≠ 0 → 0 < M.g (S.e z) (S.angular z v) (S.angular z v)

variable (S : Cylinder E)

lemma pushed (z : Base) (a : Event) :
    S.extend.push (atH z) a =
      a.1 • S.L z + a.2.1 • S.n z + S.angular z (tproj z.2 a.2.2) := by
  change S.extend.D (atH z) (proj z.2 a) = _
  rw [decomp (proj z.2 a),map_add,map_add,map_smul,map_smul,S.generator,S.transverse,S.screen]
  rfl

namespace NullAt
variable {S} {M : Ambient E} {z : Base} (h : S.NullAt M z)
include h

lemma positive : (S.extend.pullback M).Positive (atH z) := by
  intro v hv hn
  have ht : Tan (atH z).2.2 (horizontal v) := hv
  rw [S.extend.metric M ht ht,S.screen,S.on_sheet]
  exact h.pos v hv hn

lemma split : (S.extend.pullback M).Split (atH z) := by
  refine ⟨h.sphere,?_,?_⟩
  · intro a
    change M.g (S.extend.f (atH z)) (S.extend.push (atH z) ell) (S.extend.push (atH z) a) = _
    rw [S.extend.push_eq (ell_tan _),S.generator,S.pushed,S.on_sheet]
    simp [h.ll,h.ln,h.left _ (tproj_tangent h.sphere _)]
  intro a
  change M.g (S.extend.f (atH z)) (S.extend.push (atH z) other) (S.extend.push (atH z) a) = _
  rw [S.extend.push_eq (other_tan _),S.transverse,S.pushed,S.on_sheet]
  have hn : M.g (S.e z) (S.n z) (S.L z) = -1 := (M.symm ..).trans h.ln
  simp [h.nn,hn,h.right _ (tproj_tangent h.sphere _)]

lemma pair : ∃ u v : V3,
    (Tetrad.standard (horizontal u) (horizontal v)).Valid (S.extend.pullback M) (atH z) := by
  obtain ⟨u,v,hp⟩ := h.positive.pair h.sphere
  exact ⟨u,v,hp.valid h.split⟩

end NullAt
end Cylinder

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
