module

public import NullPenrose.Restart.CornerFace
public import NullPenrose.Restart.CornerLegTarget

/-!
# Compatibility of the first transverse jets and the mixed corner derivative
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat

noncomputable section

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

namespace Chart

open Transverse Reduction Quasilinear Quasilinear.Wave

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix

namespace Einstein

open scoped Matrix.Norms.Operator

open Hierarchy (Correction corrected defect)
open Leg (Parameters generator)
open GaugeData.Leg (NullBlock)

structure Repaired (s : Face) (f g : Slice → Value) (Y : Parameters → Value)
    (x : Plane) : Prop where
  trace : g ∘ s.includeLeg = f ∘ s.includeLeg
  derivative : ∀ t, first g (s.includeLeg (t,x)) s.n =
    first f (s.includeLeg (t,x)) s.n + Y (t,x)

variable {s : Face} {f g : Slice → Value} {Y Z : Parameters → Value} {T : Plane → Value}
    {B : GaugeData} {ν : ℝ} {K : Set Parameters} {x : Plane} {z : Parameters}

theorem repaired (s : Face) (hf : ContDiff ℝ ∞ f)
    (hy : ContDiff ℝ ∞ Y) (hz : ContDiff ℝ ∞ Z) (ht : ContDiff ℝ ∞ T)
    (h₀ : ∀ x, Z (0,x) = 0) (he : generator Z (0,x) = T x) :
    Repaired s f (s.combine f Y Z T) Y x :=
  ⟨s.combine_restrict f Y h₀ T,fun t => s.combine_normal hf hy hz ht (t,x) he⟩

theorem Repaired.value (h : Repaired s f g Y z.2) :
    g (s.includeLeg z) = f (s.includeLeg z) := congrFun h.trace z

theorem Repaired.first (h : Repaired s f g Y z.2) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : Chart.first g (s.includeLeg z) =
      corrected s.n (Chart.first f (s.includeLeg z)) (Y z) := by
  funext i
  by_cases hi : i = s.n
  · rw [hi,Hierarchy.corrected_self]
    exact h.derivative z.1
  rw [Hierarchy.corrected_other hi]
  exact s.first_restrict hg hf h.trace z hi

theorem Repaired.op (h : Repaired s f g Y z.2) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hy : ContDiff ℝ ∞ Y)
    (hz : generator Y z = defect s.n B ν f (s.includeLeg z) (Y z)) (hc : Canonical (symbol (s.includeLeg z,f (s.includeLeg z)))) :
    (formula B ν).op g (s.includeLeg z) = 0 := by
  rw [Formula.op,h.value,h.first hf hg]
  change contract (symbol (s.includeLeg z,f (s.includeLeg z))) _ - source B ν _ = 0
  rw [s.principal_change hg hf hy hc z h.trace h.derivative,
    hz,defect,smul_smul]
  norm_num

theorem join {L : Face → Set Parameters} {U : Face → Parameters → Value}
    (hf : ContDiff ℝ ∞ f) (h : ∀ s : Face, Correction s.n s.t B ν f s.includeLeg (U s) (L s)) :
    ∃ g, ContDiff ℝ ∞ g ∧ (∀ s : Face, g ∘ s.includeLeg = f ∘ s.includeLeg) ∧
      ∀ x, (∀ s, (0,x) ∈ L s) → ∀ s, Repaired s f g (U s) x := by
  let D := fun x => generator (U .u) (0,x)
  have ht : ContDiff ℝ ∞ D :=
    (Leg.generator_smooth (h .u).smooth).comp (contDiff_const.prodMk contDiff_id)
  let g := Face.u.combine f (U .u) (U .v) D
  have hu : g = Face.v.combine f (U .v) (U .u) D := Face.u.flip _ _ _ _
  refine ⟨g,Face.u.combine_smooth hf (h .u).smooth (h .v).smooth ht,?_,?_⟩
  · intro s
    cases s
    · exact Face.u.combine_restrict f _ (h .v).corner _
    rw [hu]
    exact Face.v.combine_restrict f _ (h .u).corner _
  intro x hx s
  cases s
  · apply repaired _ hf (h .u).smooth (h .v).smooth ht (h .v).corner
    unfold D
    rw [(h .v).equation _ (hx .v),(h .u).equation _ (hx .u),(h .v).corner,
      (h .u).corner,Hierarchy.defect_zero,Hierarchy.defect_zero]
    rfl
  rw [hu]
  exact repaired _ hf (h .v).smooth (h .u).smooth ht (h .u).corner rfl

/-- The component values, tangential jets and the negative and zero
weight transverse jets retained by the construction. -/
structure Fixed (s : Face) (f g : Slice → Value) (p : Slice) : Prop where
  metric : Einstein.metric g (toChart p) = Einstein.metric f (toChart p)
  potential : Einstein.potential g (toChart p) = Einstein.potential f (toChart p)
  tangent : ∀ i, i ≠ s.n →
    pdM (Einstein.metric g) (toChart p) i = pdM (Einstein.metric f) (toChart p) i
  form : ∀ i, i ≠ s.n → ∀ j,
    pdA (Einstein.potential g) (toChart p) i j = pdA (Einstein.potential f) (toChart p) i j
  shift : ∀ i, i ≠ s.n →
    pdM (Einstein.metric g) (toChart p) s.n s.t i =
      pdM (Einstein.metric f) (toChart p) s.n s.t i
  electric : pdA (Einstein.potential g) (toChart p) s.n s.t =
    pdA (Einstein.potential f) (toChart p) s.n s.t

theorem Repaired.fixed (h : Repaired s f g Y z.2) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hy : Hierarchy.Through s.n s.t 0 (Y z) 0) :
    Fixed s f g (s.includeLeg z) := by
  constructor
  · rw [metric,metric,from_to,h.value]
  · rw [potential,potential,from_to,h.value]
  · intro i hi
    rw [metric_first hg,metric_first hf,h.first hf hg,dg,dg,Hierarchy.corrected_other hi]
  · intro i hi j
    rw [potential_first hg,potential_first hf,h.first hf hg]
    simp only [da,of_apply,Hierarchy.corrected_other hi]
  · intro i hi
    rw [metric_first hg,metric_first hf,h.first hf hg,dg,dg,Hierarchy.corrected_self]
    change entry s.t i (Chart.first f (s.includeLeg z) s.n + Y z) =
      entry s.t i (Chart.first f (s.includeLeg z) s.n)
    rw [map_add,hy.shift s.distinct hi,add_zero]
  rw [potential_first hg,potential_first hf,h.first hf hg]
  simp only [da,Matrix.of_apply,Hierarchy.corrected_self]
  change oneForm s.t (Chart.first f (s.includeLeg z) s.n + Y z) =
    oneForm s.t (Chart.first f (s.includeLeg z) s.n)
  rw [map_add,hy.electric s.distinct,add_zero]

theorem single_repaired (s : Face) (hf : ContDiff ℝ ∞ f)
    (hy : ContDiff ℝ ∞ Y) (x : Plane) : Repaired s f (f + s.attach Y) Y x := by
  constructor
  · funext z
    simp [Face.attach,s.coordinate_include]
  intro t
  rw [Face.first_add hf (s.attach_smooth hy)]
  simp only [first]
  rw [s.D_attach hy,s.coordinate_include,s.coordinate_normal,s.forget_include]
  simp

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
