module

public import NullPenrose.Characteristic.LegResidual

/-!
# Propagation of every characteristic gauge component from the target constraints
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v : Index} {g g₀ : Coord → Mat} {p : Coord} {Ω : Set Coord}
  {a a₀ : Coord → Coord} {B : GaugeData} {ν : ℝ}

lemma incoming_pd (hg : matrixSmooth g) (L : BlockJet u v (g p) (pdM g p)) :
    Directional p v (incoming u v g) (pd v (incoming u v g) p) := by
  have h := incoming_derivative hg L
  rw [h.pd_eq]; exact h

/-- The angular Einstein trace gives the scalar transport law
`2 ∂ᵥ Cᵤ + θ Cᵤ = 0`. By prescription the smooth source `hᵥ` equals `-θ`. -/
theorem Joined.transverse_ode (J : Joined u v g g₀ Ω)
    (hP : ∀ z ∈ Ω, Prescription u v B g₀ a₀ z) (hp : p ∈ Ω)
    (ha : ContDiff ℝ ∞ a) (ha₀ : ContDiff ℝ ∞ a₀)
    (hA : EqOn a a₀ Ω) (he : pdA a p u v = pdA a₀ p u v)
    (hC : Constraints u v g₀ a₀ ν p)
    (hr : ReducedAt g (exterior a) ν (B.C g) (B.Υ g a) p) :
    Directional p v (fun z => B.C g z u) (B.h p v / 2 * B.C g p u) := by
  have M := J.matching p hp
  have hx := J.residual_diff (ν := ν) hP hp ha ha₀ hA he
  rw [J.ricci_trace hp, hC.cross, J.reduced_trace hP hp hr] at hx
  have hy := wave_directional B J.smooth M.left.unit v u
  have hd := (incoming_pd J.reference (J.reference_jet hp)).sub (incoming_pd J.smooth M.left)
  have hpd := (J.through p hp).equal M.left.distinct.symm hy hd
    (fun z hz => by rw [J.transverse_eq hP hz, neg_sub]) hp
  have hh := (hP p hp).gauge.generator
  rw [← J.same hp, ← M.theta_eq] at hh
  have ht : pd v (fun z => B.C g z u) p = B.h p v / 2 * B.C g p u := by
    rw [hpd, hh, J.transverse_eq hP hp]
    linarith only [hx]
  rwa [← ht]

/-- Integrating factor on either side of the corner. -/
theorem scalar_transport {f r : ℝ → ℝ} {s : ℝ}
    (hr : Continuous r) (hd : ∀ t ∈ uIcc 0 s, HasDerivAt f (r t * f t) t) (h₀ : f 0 = 0) :
    f s = 0 := by
  let w (t : ℝ) := Real.exp (-(∫ y in (0:ℝ)..t, r y))
  have hw (t : ℝ) : HasDerivAt w (w t * -r t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable 0 t)
      (hr.stronglyMeasurableAtFilter _ _) hr.continuousAt).neg.exp
  have hz (t : ℝ) (ht : t ∈ uIcc 0 s) : HasDerivAt (fun x => w x * f x) 0 t := by
    convert (hw t).fun_mul (hd t ht) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0:ℝ))
    hz intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, h₀, mul_zero, sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Real.exp_ne_zero _)

/-- E4 on an arbitrary generator interval. Tangential matching follows
from equality of the fields on the leg, including at one-sided endpoints.
Only jets through weight zero are fixed in the transverse direction. -/
theorem propagate (hg : matrixSmooth g) (hg₀ : matrixSmooth g₀)
    (hs : ∀ z, (g z).IsSymm) (hs₀ : ∀ z, (g₀ z).IsSymm)
    (ha : ContDiff ℝ ∞ a) (ha₀ : ContDiff ℝ ∞ a₀)
    (hT : ∀ z ∈ Ω, Through u Ω z)
    (hS : ∀ z ∈ Ω, ∀ t ∈ Set.uIcc 0 (z v), update z v t ∈ Ω)
    (hP : ∀ z ∈ Ω, Prescription u v B g₀ a₀ z)
    (hC : ∀ z ∈ Ω, Constraints u v g₀ a₀ ν z)
    (hG : EqOn g g₀ Ω) (hA : EqOn a a₀ Ω)
    (hm : ∀ z ∈ Ω, ∀ i, i ≠ u → pdM g z u v i = pdM g₀ z u v i)
    (he : ∀ z ∈ Ω, pdA a z u v = pdA a₀ z u v)
    (hr : ∀ z ∈ Ω, ReducedAt g (exterior a) ν (B.C g) (B.Υ g a) z)
    (hc : ∀ z ∈ Ω, z v = 0 → B.C g z u = 0) :
    ∀ z ∈ Ω, B.C g z = 0 ∧ B.Υ g a z = 0 := by
  have J := joined_of_prescribed hg hg₀ hs hs₀ hT hP hG hm
  intro z hz
  refine ⟨?_, (J.electric_and_stress hP hz ha ha₀ hA (he z hz)).1⟩
  funext i
  change B.C g z i = 0
  by_cases hi : i = u
  · subst i
    have hf : Continuous (fun t => B.h (update z v t) v / 2) :=
      ((contDiff_pi.mp B.hh v).continuous.comp
        ((continuous_update v).comp (continuous_const.prodMk continuous_id))).div_const _
    have hd (t : ℝ) (ht : t ∈ uIcc 0 (z v)) :
        HasDerivAt (fun y => B.C g (update z v y) u)
          (B.h (update z v t) v / 2 * B.C g (update z v t) u) t := by
      have h := hS z hz t ht
      simpa only [Directional, update_idem, update_self] using
        J.transverse_ode hP h ha ha₀ hA (he _ h) (hC _ h) (hr _ h)
    simpa only [update_eq_self] using scalar_transport hf hd
      (hc _ (hS z hz 0 left_mem_uIcc) (update_self _ _ _))
  · exact J.tangent_zero hP hz hi

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
