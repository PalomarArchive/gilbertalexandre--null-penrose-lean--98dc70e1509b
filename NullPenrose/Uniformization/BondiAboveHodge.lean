module

public import NullPenrose.Uniformization.BondiAboveCharge
public import NullPenrose.Uniformization.BondiAboveSpacetime

/-!
# Spacetime Maxwell equations on the physical part of a luminosity sheet

The Hodge pair and the residual energy inequalities below are pointwise
conditions only from the initial cut outwards. No regularity of the
Maxwell representatives at the conformal boundary is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential
open CK Sky

open NullPenrose.ShearedFit NullPenrose.Characteristic
open Real

namespace Rest

namespace Affine
namespace Transport

open NullPenrose.ShearedFit

open Matrix NullPenrose.Matrix2x2 NullPenrose.AdaptedFrame
open NullPenrose.Characteristic.Momentum NullPenrose.Characteristic.RotRay
open Tensor Horizon Horizon.Gaussian RN

open Luminosity NullPenrose.Potential.Schauder NullPenrose.NonzeroImpactAndBalance
open Collar (ell Tan)
namespace Light

open SachsGraph

variable {M : Sachs.Metric} {X : Luminosity.Fields} {C : Cut} {a : ℝ}
  {W U : EM.TwoForm} {p : Ex}

structure PhysicalAbove (M : Sachs.Metric) (X : Luminosity.Fields) (C : Cut)
    (W U : EM.TwoForm) : Prop where
  field : ∀ r (x : Sph), C.radius (pt x) ≤ r → W.ClosedAt (Sachs.point r x)
  companion : ∀ r (x : Sph), C.radius (pt x) ≤ r → U.ClosedAt (Sachs.point r x)
  hodge : ∀ r (x : Sph), C.radius (pt x) ≤ r →
    ∀ (m : M.Valid (Sachs.point r x)) (u v : V3),
      Dyad x (SachsGraph.metric X r (pt x)) u v → crossProduct u v = pt x →
        ∀ c d, Tan (pt x) c → Tan (pt x) d →
          U.F (Sachs.point r x) c d =
            -W.dual (dyadFrame M r x u v) (freeze m) (Sachs.point r x) c d
  causal : ∀ r (x : Sph), C.radius (pt x) ≤ r → ∀ u v,
      Dyad x (SachsGraph.metric X r (pt x)) u v → crossProduct u v = pt x →
        ∀ b, future M (Sachs.point r x) b →
          contracted M W (dyadFrame M r x u v) (Sachs.point r x) b ≤
            -M.g (Sachs.point r x) (M.current r x) b

variable (H : M.RestrictionAbove X C a)
  (ha : ∀ x : Sph, a < C.radius (pt x))
  (h : PhysicalAbove M X C W U)
include H ha h

theorem PhysicalAbove.dominant : M.DominantAbove C := by
  obtain ⟨b,_,hb,Y,hY⟩ :=
    Sachs.Metric.Canonical.below_graph H.regular C.smooth.continuous ha
  have hs : X.g = Y.g := H.metric.trans hY.metric.symm
  have he (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
      M.g (Sachs.point r x) (M.current r x) (M.current r x) ≤ 0 ∧
      M.g (Sachs.point r x) (M.current r x) (ell + M.n (Sachs.point r x)) ≤ 0 := by
    have ht := (hb x).trans_le hr
    obtain ⟨u,v,F,ho⟩ := oriented_dyad (riemannian hY ht x)
    have hf : Dyad x (SachsGraph.metric X r (pt x)) u v := by
      unfold SachsGraph.metric Smooth.deviation
      rw [hs]
      exact F
    exact dominant_value (hY.regular.cut ht x) (valid hY ht F) rfl rfl
      (current_tan hY.regular ht x) (h.causal r x hr u v hf ho)
  exact ⟨fun r x hr => (he r x hr).1,fun r x hr => (he r x hr).2⟩

section Residual
variable {r : ℝ} {x : Sph} {u v : V3}
  (G : M.Restriction X a) (hr : a < r)
  (F : Dyad x (SachsGraph.metric X r (pt x)) u v) (ho : crossProduct u v = pt x)
  (hd : W.Complement U (dyadFrame M r x u v) (Sachs.point r x) (-1))

local notation "T" => dyadFrame M r x u v
local notation "y" => Sachs.point r x
local notation "z" => (r,pt x)
local notation "p₀" => density U (r,pt x)
local notation "b₀" => density W (r,pt x)
local notation "B" => reciprocal (Smooth.deviation X (r,pt x))
local notation "K" => momentum (p₀) (b₀) (U.radiation z) (W.radiation z)
local notation "I" => Matter.covector X x r - (K)

omit H ha h
include G hr F hd ho

private lemma row_residual (htan : Matter.covector X x r ⬝ᵥ pt x = 0)
    (hB : Riemannian x (Smooth.deviation X (r,pt x)))
    (he : energy M W r x (T)) :
    Matter.Cone (B) r (X.j.atPoint r x - focus (B) r (U.radiation z))
      (X.e.atPoint r x - ((p₀)^2 + (b₀)^2)) (I) := by
  have hv (V : EM.TwoForm) : V.radiation z ⬝ᵥ pt x = 0 :=
    tproj_tangent (pt_dot_self _) _
  have ht : (I) ⬝ᵥ pt x = 0 := by
    simp only [momentum,sub_dotProduct,smul_dotProduct,htan,
      hv,smul_zero,sub_zero]
  have hp := G.regular.start.trans hr
  have hh := he.cone
  dsimp only at hh
  rw [row_l G hr F hd hB,row_n G hr ho hd,row_u G hr F ho hd,row_v G hr F ho hd] at hh
  refine ⟨nonneg_of_mul_nonneg_right hh.1 (by norm_num),hh.2.1,?_⟩
  rw [norm_dyad F hB rfl _ ht]
  have hm := hh.2.2
  field_simp at hm
  linarith only [hm]

end Residual

theorem PhysicalAbove.source (Y : Smooth.Orders X) (s : X.SolvesAbove p C a) :
    SourceAbove C (Y.expansion s.solves) (Radiation.fromFields X) W U := by
  obtain ⟨b,_,hb,F,G⟩ :=
    Sachs.Metric.Canonical.below_graph H.regular C.smooth.continuous ha
  have hs : X.g = F.g := H.metric.trans G.metric.symm
  have he (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
      ∃ u v, Dyad x (SachsGraph.metric F r (pt x)) u v ∧ crossProduct u v = pt x ∧
        W.Complement U (dyadFrame M r x u v) (Sachs.point r x) (-1) ∧
        energy M W r x (dyadFrame M r x u v) := by
    have ht := (hb x).trans_le hr
    obtain ⟨u,v,hF,ho⟩ := oriented_dyad (riemannian G ht x)
    have hf : Dyad x (SachsGraph.metric X r (pt x)) u v := by
      unfold SachsGraph.metric Smooth.deviation
      rw [hs]
      exact hF
    have hv := valid G ht hF
    refine ⟨u,v,hF,ho,hodge_eq hv (h.hodge r x hr _ u v hf ho),?_⟩
    intro α β i j h₁ h₂ h₃
    exact sub_nonneg.mpr
      (h.causal r x hr u v hf ho _ (future_test hv rfl rfl h₁ h₂ h₃))
  refine ⟨h.field,h.companion,?_,?_⟩
  · intro r x hr
    obtain ⟨u,v,hF,ho,hd,_⟩ := he r x hr
    have hx := hodge_screen (G.regular.start.trans ((hb x).trans_le hr))
      hF ho hd (riemannian G ((hb x).trans_le hr) x) rfl
    change Dual (reciprocal (Smooth.deviation X (r,pt x))) _ _ _
    unfold Smooth.deviation
    rw [hs]
    exact hx
  intro r x hr
  obtain ⟨u,v,hF,ho,hd,hf⟩ := he r x hr
  have ht := (hb x).trans_le hr
  have hj : X.j.atPoint r x = F.j.atPoint r x :=
    mul_left_cancel₀ two_ne_zero ((H.outgoing r x hr).trans (G.outgoing r ht x).symm)
  have hi := (H.incoming r x hr).trans (G.incoming r ht x).symm
  have hJ : Matter.covector X x r = Matter.covector F x r :=
    funext fun i => (H.mixed r x hr i).trans (G.mixed r ht x i).symm
  have htan := (s.matter x hr).2
  rw [hJ] at htan
  let B := reciprocal (Smooth.deviation X (r,pt x))
  let z := (r,pt x)
  change Matter.Cone B r (X.j.atPoint r x - focus B r (U.radiation z))
    (X.e.atPoint r x - (density U z ^ 2 + density W z ^ 2))
    (Matter.covector X x r - momentum (density U z) (density W z) (U.radiation z) (W.radiation z))
  rw [hj,hi,hJ]
  unfold B Smooth.deviation
  rw [hs]
  exact row_residual G ht hF ho hd htan (riemannian G ht x) hf

end Light

end Transport

end Affine

end Rest

end NullPenrose.Uniformization.Bondi
