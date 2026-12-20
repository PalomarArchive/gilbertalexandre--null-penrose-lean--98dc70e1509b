module

public import NullPenrose.Restart.CornerSeedNatural
public import NullPenrose.Restart.ExtensionInitialSolve

/-!
# Uniform positive transverse interval and corner jet preservation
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

namespace Stereo

open Einstein

variable {u v : Index} {i j : Bool} {q : Slice}
    {O P : Set ℝ} {D : Set Plane} {G H : MetricFamily} {A T : PotentialFamily}
    {Z : Set Slice} {ν U V V' : ℝ}

namespace Seed

open NullPenrose.Curvature (jacMat pullMetric)
open GaugeData.Leg
open Continuation (angularPart)
open scoped Matrix.Norms.Operator

variable {K : MetricFamily} {E : PotentialFamily} {p : Spacetime} {r s : Index}
    {g : Spacetime → Mat} {a : Spacetime → Spacetime}

open Continuation (atPoint t_smooth point_eq)

theorem common_window (h : Long ν O G A) (k : Free G K E) :
    ∃ I D, Continuation.Window I D ∧
      ∀ i, ∀ p ∈ LegStrip 0 1 I D, IsUnit (metricSeed G K i p) ∧
        AngularPositive (metricSeed G K i p) := by
  have w : Continuation.Window O univ :=
    ⟨h.patch.opened,h.zero,h.patch.window,h.patch.covers⟩
  obtain ⟨D,hd,_,hc⟩ := w.compact
  let U : Set (ℝ × Plane) := ⋂ i : Bool,
    {z | IsUnit (metricSeed G K i (atPoint z.2 z.1)) ∧
      AngularPositive (metricSeed G K i (atPoint z.2 z.1))}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    (Continuation.Adjust.regular_open (metric_smooth h k i)).preimage t_smooth.continuous
  have hs : ({0} : Set ℝ) ×ˢ D ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    have hp : atPoint x 0 ∈ LegStrip 1 0 O univ := ⟨rfl,h.zero,mem_univ _⟩
    refine mem_iInter.mpr fun i => ?_
    change IsUnit (metricSeed G K i (atPoint x 0)) ∧ AngularPositive (metricSeed G K i (atPoint x 0))
    rw [metric_eq G K i rfl rfl]
    exact ⟨(h.patch.block i _ hp).unit,h.positive i _ hp⟩
  obtain ⟨I,V,hi,_,h₀,hv,hu⟩ := generalized_tube_lemma isCompact_singleton hd ho hs
  refine ⟨I,interior D,⟨hi,h₀ (mem_singleton _),isOpen_interior,hc⟩,?_⟩
  intro i q hq
  have hh : (q 1,Continuation.angular q) ∈ U := hu ⟨hq.2.1,hv (interior_subset hq.2.2)⟩
  simpa only [mem_ofPred_eq,point_eq hq.1] using (mem_iInter.mp hh i)

theorem metric_block (h : Long ν O G A) (k : Free G K E) (i : Bool)
    (hi : IsUnit (metricSeed G K i p)) : NullBlock 0 1 (metricSeed G K i p) := by
  have hb := h.patch.block i (corner p) ⟨rfl,h.zero,mem_univ _⟩
  refine ⟨by decide,hi,metric_seed_symmetric h k i p,fun r => ?_,fun r => ?_⟩
  · simp only [metricSeed,Matrix.add_apply,Matrix.smul_apply,shearRow,smul_eq_mul,
      angular_row_zero _ _ (Or.inl rfl),mul_zero,add_zero,hb.generator]
  simp only [metricSeed,Matrix.add_apply,Matrix.smul_apply,shearRow,smul_eq_mul,
    angular_row_zero _ _ (Or.inr rfl),mul_zero,add_zero,hb.transverse]

theorem tangent (h : Long ν O G A) (k : Free G K E) (i : Bool) (hp : p 0 = 0) :
    potentialSeed A E i p 1 = 0 := by
  simp [potentialSeed,radiationRow,hp,h.normal i (corner p) rfl rfl,
    (k.tangential i (corner p) rfl rfl).2]

theorem initial (h : Long ν O G A) (k : Free G K E) :
    ∃ P D, Continuation.Initial ν P D (metricSeed G K) (potentialSeed A E) := by
  obtain ⟨P,D,w,hw⟩ := common_window h k
  refine ⟨P,D,w.zero,
    ⟨h.patch.axes.flip,w.opened,w.window,w.covers,metric_smooth h k,
      metric_seed_symmetric h k,potential_smooth h k,fun i p hp =>
        metric_block h k i (hw i p hp).1,?_⟩,
    natural h k P,fun i p hp => (hw i p hp).2,fun i _ hp => tangent h k i hp.1⟩
  intro i p _
  rw [metric_pd_zero,angular_row_zero _ _ (Or.inr rfl)]

/-- The short axis fixes the freely prescribed part of the transverse
metric and potential jets at the lower corner. -/
structure Matched (D : Set Plane) (G H K : MetricFamily) (A T E : PotentialFamily) : Prop where
  corner : Compatible D G H A T
  shear : ∀ i (p : Spacetime), p 0 = 0 → p 1 = 0 → (fromChart p).2.2 ∈ D →
    ∀ r ∈ screen 1 0, ∀ s ∈ screen 1 0,
      pdM (H i) p 1 r s = 2 * K i p r s + expansion 1 0 (G i p) (pdM (G i) p) 1 * G i p r s
  radiation : ∀ i (p : Spacetime), p 0 = 0 → p 1 = 0 → (fromChart p).2.2 ∈ D →
    ∀ r ∈ screen 1 0, pdA (T i) p 1 r = E i p r

theorem matched (h : Long ν O G A) (k : Free G K E) (D : Set Plane) :
    Matched D G (metricSeed G K) K A (potentialSeed A E) E := by
  refine ⟨compatible h k D,?_,?_⟩
  · intro i p hp hq _ r hr s hs
    rw [metric_pd_one,corner_eq hp hq,shearRow,angular_row _ hr hs]
    rfl
  intro i p hp hq _ r hr
  rw [potential_pd_one,corner_eq hp hq,radiationRow,Pi.add_apply,
    Pi.single_eq_of_ne (mem_screen.mp hr).2,add_zero]

theorem Matched.congr (h : Matched D G H K A T E) {H' : MetricFamily} {T' : PotentialFamily}
    (hd : IsOpen D) (hh : Continuation.FixedJets D H T H' T') :
    Matched D G H' K A T' E := by
  constructor
  · intro i p hp hq hx
    have he := h.corner i p hp hq hx
    obtain ⟨hg,hm,_,ha⟩ := hh i p ⟨hp,hq,hx⟩
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · filter_upwards [he.section_eq,
        fromChart.continuous.snd.snd.continuousAt.eventually (hd.eventually_mem hx)]
        with z hz hD hu hv
      obtain ⟨hg,_,ha,_⟩ := hh i z ⟨hv,hu,hD⟩
      exact ⟨(hz hu hv).1.trans hg,(hz hu hv).2.trans ha⟩
    · rw [← hg,← hm]; exact he.transverse
    · rw [← hg,← hm]; exact he.generator
    · rw [← hm]; exact he.torsion
    · rw [← ha]; exact he.opposite
    rw [← ha]; exact he.corner_field
  · intro i p hp hq hx
    rw [← (hh i p ⟨hp,hq,hx⟩).2.1]
    exact h.shear i p hp hq hx
  intro i p hp hq hx
  rw [← (hh i p ⟨hp,hq,hx⟩).2.2.2]
  exact h.radiation i p hp hq hx

/-- Produce the second leg from the prescribed long-leg constraints,
the trace-free transverse second form and the radiative one-form. -/
theorem companion (h : Long ν O G A) (k : Free G K E) :
    ∃ P D H T, Continuation.Strip ν P D H T ∧ DataEquations 0 1 ν P D H T ∧
      Matched D G H K A T E := by
  obtain ⟨_,_,h₀⟩ := initial h k
  obtain ⟨P,D,H,T,_,_,hs,he,hm⟩ := h₀.solve
  exact ⟨P,D,H,T,hs,he,(matched h k D).congr hs.patch.window hm⟩

theorem companion_zero (h : Long ν O G 0) (k : Free G K 0) :
    ∃ P D H, Continuation.Strip ν P D H 0 ∧ DataEquations 0 1 ν P D H 0 ∧
      Matched D G H K 0 0 0 := by
  obtain ⟨_,_,h₀⟩ := initial h k
  rw [potential_zero] at h₀
  obtain ⟨P,D,H,_,_,hs,he,hm⟩ := h₀.solve_zero
  have hk := matched h k D
  rw [potential_zero] at hk
  exact ⟨P,D,H,hs,he,hk.congr hs.patch.window hm⟩

end Seed

end Stereo

end Chart

end

end NullPenrose.Characteristic.Goursat
