module

public import NullPenrose.Restart.CornerLegSource

/-!
# From the optical constraints to the first transverse jets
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

namespace Hierarchy

open GaugeData (axisWeight LinearAlong SourceWeight)
open Leg (Parameters generator)

variable {u v i j : Index} {k : ℤ} {x y : Value}

open GaugeData.Leg (Prescription Constraints)

structure Target (u v : Index) (B : GaugeData) (ν : ℝ) (f : Slice → Value) (Ω : Set Coord) :
    Prop where
  through : ∀ q ∈ Ω, GaugeData.Leg.Through u Ω q
  prescription : ∀ q ∈ Ω, Prescription u v B (metric f) (potential f) q
  constraints : ∀ q ∈ Ω, Constraints u v (metric f) (potential f) ν q
  potential : ∀ q ∈ Ω, potential f q v = 0

variable {B : GaugeData} {ν : ℝ} {f : Slice → Value} {Ω : Set Coord}

theorem Target.restricted (h : Target u v B ν f Ω) (hf : ContDiff ℝ ∞ f)
    {p : Slice} (hp : toChart p ∈ Ω) :
    Restricted u v B p (f p) (first f p) := by
  have ha := h.prescription _ hp
  have ht := GaugeData.Leg.blockJet (metric_smooth hf) (fun _ => metric_symm _)
    (fun q hq => (h.prescription q hq).block) hp (h.through _ hp)
  have hm : metric f (toChart p) = metricL (f p) := by rw [metric,from_to]
  rw [hm,metric_first hf] at ht
  refine ⟨ht,ha.product,?_,?_⟩
  · rw [← metric_first hf]
    exact ha.affine
  intro i hi
  rw [← potential_first hf]
  exact (h.through _ hp).constant hi
    (GaugeData.Directional.of_smooth (contDiff_pi.mp (potential_smooth hf) v) i)
    h.potential hp

theorem low_slot (h : weightG u v i j ≤ 0) :
    (i = v ∧ j ≠ u) ∨ (j = v ∧ i ≠ u) := by
  have hi := GaugeData.axisWeight_lo u v i
  have hj := GaugeData.axisWeight_lo u v j
  have hu : axisWeight u v u = 1 := by simp [axisWeight]
  unfold weightG at h
  by_cases hh : axisWeight u v i < 0
  · exact .inl ⟨GaugeData.axisWeight_neg hh,fun he => by subst j;omega⟩
  exact .inr ⟨GaugeData.axisWeight_neg (u := u) (by omega),fun he => by subst i;omega⟩

theorem Target.metric_low (h : Target u v B ν f Ω) (hf : ContDiff ℝ ∞ f)
    {p : Slice} (hp : toChart p ∈ Ω) {i : Index} (hi : i ≠ u) :
    entry v i ((formula B ν).op f p) = 0 := by
  have he := GaugeData.Leg.target_metric (metric_smooth hf) (fun _ => metric_symm _)
    h.prescription h.through hp (h.constraints _ hp) i hi
  have ha := component_wave hf (entry v i) p (metric f)
  rw [symbol_eq] at ha
  have hb := congrFun (congrFun (source_eq B ν hf p).1 v) i
  rw [Formula.op,map_sub,sub_eq_zero]
  exact ha.symm.trans (he.trans hb.symm)

theorem Target.potential_low (h : Target u v B ν f Ω) (hf : ContDiff ℝ ∞ f)
    {p : Slice} (hp : toChart p ∈ Ω) : oneForm v ((formula B ν).op f p) = 0 := by
  have he := GaugeData.Leg.target_potential (metric_smooth hf) (fun _ => metric_symm _)
    h.prescription h.through hp (potential_smooth hf) (h.constraints _ hp)
  have ha := component_wave hf (oneForm v) p (metric f)
  rw [symbol_eq] at ha
  have hb := congrFun (source_eq B ν hf p).2 v
  rw [Formula.op,map_sub,sub_eq_zero]
  exact ha.symm.trans (he.trans hb.symm)

theorem Target.low (h : Target u v B ν f Ω) (hf : ContDiff ℝ ∞ f)
    {p : Slice} (hp : toChart p ∈ Ω) : Through u v 0 0 ((formula B ν).op f p) := by
  constructor
  · intro i j hi
    rw [map_zero]
    rcases low_slot hi with ⟨rfl,hh⟩|⟨rfl,hh⟩
    · exact (h.metric_low hf hp hh).symm
    exact ((h.metric_low hf hp hh).symm.trans
      (congrArg ((formula B ν).op f p).1 Sym2.eq_swap))
  intro i hi
  have hh : i = v := GaugeData.axisWeight_neg (u := u) (by unfold weightA at hi;omega)
  rw [map_zero,hh,h.potential_low hf hp]

structure Correction (u v : Index) (B : GaugeData) (ν : ℝ) (f : Slice → Value)
    (I : Parameters →L[ℝ] Slice) (Y : Parameters → Value) (K : Set Parameters) : Prop where
  smooth : ContDiff ℝ ∞ Y
  corner : ∀ x, Y (0,x) = 0
  low : ∀ z, Through u v 0 (Y z) 0
  equation : ∀ z ∈ K, generator Y z = defect u B ν f (I z) (Y z)

theorem Target.solve (h : Target u v B ν f Ω) (hf : ContDiff ℝ ∞ f)
    {I : Parameters →L[ℝ] Slice} {K : Set Parameters} (hc : IsCompact K)
    (hi : ∀ z ∈ K, toChart (I z) ∈ Ω) :
    ∃ Y, Correction u v B ν f I Y K := by
  obtain ⟨Y,hy,h₀,hl,he⟩ := solve_leg hf hc
    (fun z hz => h.restricted hf (hi z hz)) (fun z hz => h.low hf (hi z hz))
  exact ⟨Y,hy,h₀,hl,he⟩

theorem Through.affine (h : Through u v 0 x 0) (hne : u ≠ v) : entry v v x = 0 := by
  rw [h.metric v v (by simp [weightG,axisWeight,hne.symm]),map_zero]

theorem Through.shift (h : Through u v 0 x 0) (hne : u ≠ v) (hi : i ≠ u) :
    entry v i x = 0 := by
  rw [h.metric v i (by simp [weightG,axisWeight,hne.symm,hi];split_ifs <;> norm_num),map_zero]

theorem Through.electric (h : Through u v 0 x 0) (hne : u ≠ v) : oneForm v x = 0 := by
  rw [h.potential v (by simp [weightA,axisWeight,hne.symm]),map_zero]

end Hierarchy

end Einstein

end Chart

end

end NullPenrose.Characteristic.Goursat
