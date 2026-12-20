module

public import NullPenrose.Characteristic.CoordinateFuture

/-!
# Initial and final null expansions in the old spacetime

Either expansion may be checked in a single screen frame. The complete
null contractions differ from their screen traces by terms independent
of that frame.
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

namespace Affine

lemma screen_trace {M : Raw} {y a b u v : Event}
    (h : (Tetrad.standard a b).Valid M y) (k : (Tetrad.standard u v).Valid M y)
    {B : Event → Event → ℝ} (hB : ∀ w, IsLinearMap ℝ (fun q => B q w))
    (hC : ∀ q, IsLinearMap ℝ (B q)) :
    B u u + B v v = B a a + B b b := by
  have he := h.trace_eq k hB hC
  simp only [Tetrad.trace,Tetrad.standard,sub_left_inj] at he
  exact he

def InitiallyTrapped (M : Raw) : Prop :=
  ∀ x ∈ S2, ∃ u v : Event, (Tetrad.standard u v).Valid M (atH (0,x)) ∧
    0 ≤ M.K (atH (0,x)) u other u + M.K (atH (0,x)) v other v

def FinallyExpanding (M : Raw) (T : V3 → ℝ) : Prop :=
  ∀ x ∈ S2, ∃ u v : Event, (Tetrad.standard u v).Valid M (atH (T x,x)) ∧
    0 < M.K (atH (T x,x)) u ell u + M.K (atH (T x,x)) v ell v

lemma expansion_eq {M : Raw} {y a b u v : Event}
    (h : (Tetrad.standard a b).Valid M y) (k : (Tetrad.standard u v).Valid M y) (c : Event) :
    M.K y u c u + M.K y v c v = M.K y a c a + M.K y b c b :=
  screen_trace h k (B := fun r w => M.K y r c w)
    (fun w => ⟨fun r s => Tetrad.k_add M y r s c w,
      fun l r => Tetrad.k_smul M y l r c w⟩)
    (fun r => (M.lowerForm y r c).isLinear)

theorem InitiallyTrapped.trapped {M : Raw} (h : InitiallyTrapped M) : Trapped M := by
  intro x hx u v k
  obtain ⟨a,b,h₁,h₂⟩ := h x hx
  rw [expansion_eq h₁ k]
  exact h₂

theorem FinallyExpanding.expanding {M : Raw} {T : V3 → ℝ}
    (h : FinallyExpanding M T) (x : V3) (hx : x ∈ S2) (u v : V3)
    (k : (Tetrad.standard (horizontal u) (horizontal v)).Valid M (atH (T x,x))) :
    0 < M.d (atH (T x,x)) ell (horizontal u) (horizontal u) +
      M.d (atH (T x,x)) ell (horizontal v) (horizontal v) := by
  obtain ⟨a,b,h₁,h₂⟩ := h x hx
  rw [← expansion_eq h₁ k] at h₂
  rw [Raw.K,Raw.K,M.d_symm _ (horizontal u) ell,M.d_symm _ (horizontal v) ell] at h₂
  linarith only [h₂]

/-- A finite piece of null hypersurface in null coordinates. -/
structure Segment where
  M : Raw
  T : V3 → ℝ
  smooth : ContDiff ℝ 6 M.g
  cut : ContDiff ℝ 6 T
  frame : M.HorizonFrame T
  spacelike : ∀ z ∈ tube T, ∀ v : V3, v ⬝ᵥ z.2 = 0 → v ≠ 0 →
    0 < M.g (atH z) (horizontal v) (horizontal v)
  expanding : FinallyExpanding M T
  trapped : InitiallyTrapped M

namespace Segment

variable (D : Segment)

def geometry : Geometry where
  M := D.M
  T := D.T
  smooth := D.smooth
  cut := D.cut
  frame := D.frame
  spacelike := D.spacelike
  expanding := D.expanding.expanding

theorem admissible {ν : ℝ} (h : D.geometry.EnergyCondition ν) (S : Sky D.geometry) :
    S.normalized.Admissible ν :=
  S.admissible (D.geometry.dominant h) D.trapped.trapped

end Segment

end Affine

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
