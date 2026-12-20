module

public import NullPenrose.Uniformization.BondiAboveSpacetime

/-!
# A luminosity collar with a variable lower boundary

The metric has Bondi–Sachs signature and gauge in an open neighborhood
of each point on or above the initial cut. No signature condition is
imposed on the rest of its smooth representative.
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

namespace Luminosity.Sachs.Metric

open GeometricPullback

variable (M N : Metric)

structure RegularAbove (C : Cut) : Prop where
  collar : ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r →
    ∀ᶠ z in 𝓝 (point r x), z.2.2 ⬝ᵥ z.2.2 = 1 → M.Valid z

structure Same (z : Event) : Prop where
  angular : ∀ i j, (M.h i j).val z = (N.h i j).val z
  lapse : M.Q.val z = N.Q.val z
  shift : ∀ i, (M.U i).val z = (N.U i).val z
  mass : M.V.val z = N.V.val z

def Coincide (y : Event) : Prop := ∀ᶠ z in 𝓝 y, M.Same N z

def Agrees (C : Cut) : Prop := ∀ (r : ℝ) (x : Sph), C.radius (pt x) ≤ r → M.Coincide N (point r x)

variable {M N} {C : Cut} {y : Event} {r : ℝ} {x : Sph}

lemma RegularAbove.cut (h : M.RegularAbove C) (x : Sph) (hr : C.radius (pt x) ≤ r) :
    M.Valid (point r x) := (h.collar r x hr).self_of_nhds (pt_dot_self x)

namespace Same

variable (h : M.Same N y)
include h

lemma symm : N.Same M y :=
  ⟨fun i j => (h.angular i j).symm,h.lapse.symm,fun i => (h.shift i).symm,h.mass.symm⟩

lemma shift_eq : M.shift y = N.shift y := funext h.shift

lemma valid : M.Valid y ↔ N.Valid y := by
  constructor
  · intro m
    refine ⟨m.radius,h.lapse ▸ m.lapse,h.shift_eq ▸ m.tangent,?_,?_,?_,?_⟩
    · simpa only [←h.angular] using m.symmetric
    · simpa only [←h.angular] using m.normal
    · simpa only [←h.angular] using m.area
    · simpa only [hForm,←h.angular] using m.positive
  intro m
  refine ⟨m.radius,h.lapse.symm ▸ m.lapse,h.shift_eq.symm ▸ m.tangent,?_,?_,?_,?_⟩
  · simpa only [h.angular] using m.symmetric
  · simpa only [h.angular] using m.normal
  · simpa only [h.angular] using m.area
  · simpa only [hForm,h.angular] using m.positive

lemma g (a b : Event) : M.g y a b = N.g y a b := by
  simp only [Metric.g,h.lapse,h.mass,screenPart,h.shift_eq,hForm,h.angular]

lemma n : M.n y = N.n y := by rw [Metric.n,Metric.n,Metric.N,Metric.N,h.mass,h.lapse,h.shift_eq]

lemma frame (A : Label) : M.frame A y = N.frame A y := by
  cases A with
  | out => rfl
  | inward => exact h.n
  | axis i => rfl

lemma qFull (i j : Idx) : M.qFull y i j = N.qFull y i j := by
  simp only [Metric.qFull,h.angular]

end Same

namespace Coincide

variable (h : M.Coincide N y)
include h

lemma atPoint : M.Same N y := Filter.Eventually.self_of_nhds h

lemma symm : N.Coincide M y := Filter.Eventually.mono h fun _ hz => hz.symm

lemma nearby : ∀ᶠ z in 𝓝 y, M.Coincide N z := eventually_eventually_nhds.mpr h

lemma dg (a b c : Event) : M.dg y a b c = N.dg y a b c := by
  have he : (fun z => M.g z b c) =ᶠ[𝓝 y] fun z => N.g z b c :=
    Filter.Eventually.mono h fun _ hz => hz.g b c
  rw [Metric.dg,Metric.dg,he.fderiv_eq]

lemma K (a b c : Event) : M.K y a b c = N.K y a b c := by
  simp only [Metric.K,h.dg]

lemma lowered (v : Event) (A B : Label) : M.lowered y v A B = N.lowered y v A B := by
  have he : M.frame A =ᶠ[𝓝 y] N.frame A := Filter.Eventually.mono h fun _ hz => hz.frame A
  simp only [Metric.lowered,lowerD,h.K,h.atPoint.g,h.atPoint.frame,he.fderiv_eq]

lemma ambientMove (A : Dir) (B : Label) : M.ambientMove A B y = N.ambientMove A B y := by
  simp only [Metric.ambientMove,h.lowered,h.atPoint.frame,h.atPoint.qFull]

end Coincide

namespace Agrees

variable (h : M.Agrees N C)
include h

lemma symm : N.Agrees M C := fun t v ht => (h t v ht).symm

lemma valid (hr : C.radius (pt x) ≤ r) : M.Valid (point r x) ↔ N.Valid (point r x) :=
  (h r x hr).atPoint.valid

lemma g (hr : C.radius (pt x) ≤ r) (a b : Event) :
    M.g (point r x) a b = N.g (point r x) a b := (h r x hr).atPoint.g a b

lemma n (hr : C.radius (pt x) ≤ r) : M.n (point r x) = N.n (point r x) :=
  (h r x hr).atPoint.n

lemma slice (hr : C.radius (pt x) ≤ r) (i j : Idx) :
    (M.slice i j).atPoint r x = (N.slice i j).atPoint r x := (h r x hr).atPoint.angular i j

lemma screen {X Y : Fields} (hX : X.g = M.slice) (hY : Y.g = N.slice)
    (hr : C.radius (pt x) ≤ r) :
    Smooth.deviation X (r,pt x) = Smooth.deviation Y (r,pt x) := by
  rw [Smooth.deviation,Smooth.deviation,hX,hY]
  exact congrArg Smooth.matrix (funext fun i => funext fun j =>
    congrArg (· - _) (h.slice hr i j))

end Agrees

end Luminosity.Sachs.Metric

end NullPenrose.Uniformization.Bondi
end
