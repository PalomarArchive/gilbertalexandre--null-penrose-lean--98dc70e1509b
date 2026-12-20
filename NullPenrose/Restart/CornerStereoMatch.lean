module

public import NullPenrose.Restart.CornerStereoPrescription

/-!
# The two gauge prescriptions agree at the corner

Agreement of the fields on the section determines their angular jets.
The expansion matches give the two null components of the wave source.
The two electric sign conditions imply the scalar matching identity.
-/

@[expose] public section

noncomputable section

namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Filter Topology Set Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix

variable {i j k : Bool} {p : Spacetime}

open Pulse.Development
open RadialChart (Mat Index Event)


open GaugeData.Leg
open Finset

variable {u v : Index} {g g' : Spacetime → Mat} {a a' : Spacetime → Spacetime}

def pinned (z : Spacetime × ℝ) : GaugeData where
  D := bare.D
  h := fun _ => z.1
  ψ := fun _ => z.2
  hD := bare.hD
  hh := contDiff_const
  hψ := contDiff_const

theorem assigned_prescription (hx : Axes u v) (hL : BlockJet u v (g p) (pdM g p))
    (hf : pdM g p u v v = 0) (a : Spacetime → Spacetime) :
    Prescription u v (pinned (assigned g a p)) g a p :=
  (hx.prescription rfl hL hf).mpr rfl

theorem screen_swap (u v : Index) : screen v u = screen u v := by
  ext i
  simp [mem_screen,and_comm]

theorem trace_swap (u v : Index) (G : Mat) (F : Index → Index → ℝ) :
    angularTrace v u G F = angularTrace u v G F := by
  rw [angularTrace,angularTrace,screen_swap]

/-- The component equations on the common angular section. -/
structure CornerMatch (u v : Index) (g g' : Spacetime → Mat)
    (a a' : Spacetime → Spacetime) (p : Spacetime) : Prop where
  metric : g p = g' p
  potential : a p = a' p
  metric_angles : ∀ r ∈ screen u v, pdM g p r = pdM g' p r
  potential_angles : ∀ r ∈ screen u v, ∀ s, pdA a p r s = pdA a' p r s
  transverse : expansion u v (g p) (pdM g p) u = expansion v u (g' p) (pdM g' p) u
  generator : expansion u v (g p) (pdM g p) v = expansion v u (g' p) (pdM g' p) v
  mixed : ∀ r ∈ screen u v, pdM g p u v r = pdM g' p v u r
  opposite : electric u v (pdA a p) = -electric v u (pdA a' p)
  corner_field : pdA a p v u - pdA a' p u v = electric u v (pdA a p)

namespace CornerMatch

variable (m : CornerMatch u v g g' a a' p)
include m

theorem angular {B B' : GaugeData} (he : B.D p = B'.D p)
    {r : Index} (hr : r ∈ screen u v) :
    angularGauge u v B p (g p) (pdM g p) r =
      angularGauge v u B' p (g' p) (pdM g' p) r := by
  rw [angularGauge,angularGauge,m.metric,trace_swap u v]
  apply trace_congr
  intro s hs t _
  simp only [GaugeData.Dg,he,m.metric_angles s hs,m.metric_angles r hr]

theorem divergence {B B' : GaugeData} (he : B.D p = B'.D p) :
    angularDivergence u v B p (g p) (a p) (pdA a p) =
      angularDivergence v u B' p (g' p) (a' p) (pdA a' p) := by
  rw [angularDivergence,angularDivergence,m.metric,m.potential,trace_swap u v]
  apply trace_congr
  intro s hs t _
  simp only [GaugeData.Da,he,m.potential_angles s hs]

theorem equal {B B' : GaugeData} (he : B.D p = B'.D p)
    (l : Prescription u v B g a p) (r : Prescription v u B' g' a' p) :
    (B.h p,B.ψ p) = (B'.h p,B'.ψ p) := by
  refine Prod.ext ?_ ?_
  · change B.h p = B'.h p
    funext k
    by_cases hk : k = u
    · rw [hk,l.gauge.transverse,r.gauge.generator,m.transverse]
    by_cases hl : k = v
    · rw [hl,l.gauge.generator,r.gauge.transverse,m.generator]
    have h₁ := mem_screen.mpr ⟨hk,hl⟩
    have h₂ := mem_screen.mpr ⟨hl,hk⟩
    rw [l.gauge.angular k h₁,r.gauge.angular k h₂,m.angular he h₁,m.mixed k h₁]
  · change B.ψ p = B'.ψ p
    rw [l.gauge.scalar,r.gauge.scalar,m.divergence he]
    linarith only [m.opposite,m.corner_field]

theorem assigned_eq (hx : Axes u v)
    (hL : BlockJet u v (g p) (pdM g p)) (hL' : BlockJet v u (g' p) (pdM g' p))
    (hf : pdM g p u v v = 0) (hf' : pdM g' p v u u = 0) :
    assigned g a p = assigned g' a' p :=
  m.equal (B := pinned (assigned g a p)) (B' := pinned (assigned g' a' p)) rfl (assigned_prescription hx hL hf a)
    (assigned_prescription hx.flip hL' hf' a')

end CornerMatch

/-- Compatibility at the corner, using only values of the fields on the
common section, the two expansion matches, vanishing mixed targets, and
the two electric sign conditions. -/
structure CornerData (u v : Index) (g g' : Spacetime → Mat)
    (a a' : Spacetime → Spacetime) (p : Spacetime) : Prop where
  section_eq : ∀ᶠ q in 𝓝 p, q u = 0 → q v = 0 → g q = g' q ∧ a q = a' q
  transverse : expansion u v (g p) (pdM g p) u = expansion v u (g' p) (pdM g' p) u
  generator : expansion u v (g p) (pdM g p) v = expansion v u (g' p) (pdM g' p) v
  torsion : ∀ r ∈ screen u v, pdM g p u v r = 0 ∧ pdM g' p v u r = 0
  opposite : electric u v (pdA a p) = -electric v u (pdA a' p)
  corner_field : pdA a p v u - pdA a' p u v = electric u v (pdA a p)

theorem CornerData.toMatch (h : CornerData u v g g' a a' p)
    (hu : p u = 0) (hv : p v = 0) : CornerMatch u v g g' a a' p := by
  have he := h.section_eq.self_of_nhds hu hv
  have ht (r : Index) (hr : r ∈ screen u v) :
      ∀ᶠ t in 𝓝 (p r), g (Function.update p r t) = g' (Function.update p r t) ∧
        a (Function.update p r t) = a' (Function.update p r t) := by
    have hc := (hasDerivAt_update p r (p r)).continuousAt.tendsto
    rw [Function.update_eq_self] at hc
    filter_upwards [hc.eventually h.section_eq] with t hh
    apply hh
    · rw [Function.update_of_ne (mem_screen.mp hr).1.symm,hu]
    · rw [Function.update_of_ne (mem_screen.mp hr).2.symm,hv]
  refine ⟨he.1,he.2,?_,?_,h.transverse,h.generator,?_,h.opposite,h.corner_field⟩
  · intro r hr
    ext i j
    exact Filter.EventuallyEq.deriv_eq ((ht r hr).mono fun _ hm =>
      congrArg (fun M : Mat => M i j) hm.1)
  · intro r hr s
    exact Filter.EventuallyEq.deriv_eq ((ht r hr).mono fun _ hm => congrFun hm.2 s)
  · intro r hr
    exact (h.torsion r hr).1.trans (h.torsion r hr).2.symm

end NullPenrose.Characteristic.Goursat.Chart.Stereo
