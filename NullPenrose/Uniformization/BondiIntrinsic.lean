module

public import NullPenrose.Uniformization.BondiAboveLimits

/-!
# Intrinsic luminosity fields on a graph domain

The angular gauge conditions are tested only where the sheet is
present. Agreement of two profiles uses the six physical traces.
No ambient transverse derivative of the initial graph is prescribed.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace NullPenrose.Uniformization.Bondi

open MeasureTheory Set Filter Topology
open NullPenrose.SphereCalculus NullPenrose.SphereGreenOperator
open NullPenrose.Fit NullPenrose.Potential NullPenrose.Potential.Schauder
open CK Sky Luminosity Ambient Rest Affine
open scoped ContDiff

namespace Luminosity.Fields

def InGauge (X : Fields) (r : ℝ) (x : Sph) : Prop :=
  (∀ i j, (X.g i j).atPoint r x = (X.g j i).atPoint r x) ∧
  (∀ j, ∑ i, pt x i * (X.g i j).atPoint r x = 0) ∧
  det2 (X.g.atRadius r) (pt x) = 2 ∧
  ∑ i, pt x i * (X.w i).atPoint r x = 0 ∧ ∑ i, pt x i * (X.J i).atPoint r x = 0

def LuminosityAbove (X : Fields) (C : Cut) : Prop :=
  ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.InGauge r x

def IdenticalAbove (X Y : Fields) (C : Cut) : Prop :=
  ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → X.Same Y (r,pt x)

variable {X Y : Fields} {C : Cut}

lemma MatchesAbove.agreement (h : X.MatchesAbove Y C) : X.IdenticalAbove Y C := h.agree

lemma matches_far (h : ∃ b : ℝ, ∀ z : Base3, b ≤ z.1 → X.Same Y z) :
    ∃ B : Cut, X.MatchesAbove Y B := by
  obtain ⟨b,hb⟩ := h
  let B : Cut := ⟨fun _ => max b 0 + 1,fun _ => by positivity,contDiff_const⟩
  have ht (x : Sph) : b < B.radius (pt x) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  refine ⟨B,fun r x hr => hb _ ((ht x).le.trans hr),?_,b,hb⟩
  intro r x hr i j
  have hv : b < (r,pt x).1 := (ht x).trans_le hr
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (lt_mem_nhds hv)] with z hz
  exact (hb z (le_of_lt hz)).metric i j

namespace IdenticalAbove

variable (h : X.IdenticalAbove Y C)
include h

lemma symm : Y.IdenticalAbove X C := by
  intro t x ht
  have he := h t x ht
  exact ⟨fun i j => (he.metric i j).symm,fun i => (he.connection i).symm,
    he.pressure.symm,he.outgoing.symm,he.incoming.symm,fun i => (he.mixed i).symm⟩

lemma metric (i j : Idx) : (X.g i j).Agrees (Y.g i j) C :=
  fun r x hr => (h r x hr.le).metric i j

lemma metric_dot (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) (i j : Idx) :
    (X.g.dot i j).atPoint r x = (Y.g.dot i j).atPoint r x :=
  (h.metric i j).radial.value hr

lemma kappa (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
    X.kappa r (pt x) = Y.kappa r (pt x) := by
  have he (i j : Idx) : X.g.atRadius r i j (pt x) = Y.g.atRadius r i j (pt x) :=
    (h r x hr).metric i j
  have hd (i j : Idx) : X.g.dot.atRadius r i j (pt x) = Y.g.dot.atRadius r i j (pt x) :=
    h.metric_dot r x hr i j
  have hj : X.j.atRadius r (pt x) = Y.j.atRadius r (pt x) := (h r x hr).outgoing
  simp only [Fields.kappa,traceSq,Ambient.raise,Ambient.inverse,adj,Pi.sub_apply,he,hd,hj]

lemma screen (r : ℝ) (x : Sph) (hr : C.radius (pt x) ≤ r) :
    Smooth.deviation X (r,pt x) = Smooth.deviation Y (r,pt x) :=
  congrArg Smooth.matrix (funext fun i => funext fun j =>
    congrArg (· - _) ((h r x hr).metric i j))

end IdenticalAbove

end Luminosity.Fields

end NullPenrose.Uniformization.Bondi
end
