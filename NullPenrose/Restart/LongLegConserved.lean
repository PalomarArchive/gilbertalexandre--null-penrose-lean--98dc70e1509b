module

public import NullPenrose.Restart.LongLegOptics
public import NullPenrose.Restart.LongLegCurrent

/-!
# Radial uniqueness for the incoming screen and radiation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

open GaugeData (Directional)

/-- Conservation along an affine generator on a closed interval. -/
lemma conserved {Ω : Set Coord} {p : Coord} {f : Coord → ℝ} (hp : 0 ≤ p 0)
    (hv : ∀ t ∈ Icc 0 (p 0), update p 0 t ∈ Ω)
    (hd : ∀ q ∈ Ω, Directional q 0 f 0) :
    f p = f (update p 0 0) := by
  rcases hp.eq_or_lt with h|h
  · have he : update p 0 0 = p := by
      simpa only [h.symm] using update_eq_self (0:Index) p
    rw [he]
  have H (t) (ht : t ∈ Icc 0 (p 0)) :
      HasDerivAt (fun s => f (update p 0 s)) 0 t := by
    simpa only [Directional,update_idem,update_self] using hd _ (hv t ht)
  have he : f (update p 0 (p 0)) = f (update p 0 0) := by
    refine (convex_Icc 0 (p 0)).is_const_of_fderivWithin_eq_zero
      (fun t ht => (H t ht).differentiableAt.differentiableWithinAt) ?_
      (right_mem_Icc.mpr h.le) (left_mem_Icc.mpr h.le)
    intro t ht
    rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc h t ht) (H t ht).differentiableAt,
      (H t ht).hasFDerivAt.fderiv]
    ext
    simp
  rwa [update_eq_self] at he

namespace Data

theorem along_radius (D : Data) {p : Coord} (hv : p 0 ∈ D.interval) :
    Directional p 0 (fun z => D.r (z 0)) 1 := by
  simpa only [Directional,update_self] using D.r_deriv hv

namespace Realized

variable {D : Data} {i : Bool} {g : Coord → Mat} {a : Coord → Coord} {Ω : Set Coord}
  {p : Coord} {k l : Index} (H : D.Realized i g a Ω)

include H

theorem incoming_deriv (hp : p ∈ Ω) :
    Directional p 0 (fun z => incoming 1 0 g z - incoming 1 0 (D.metric i) z)
      (-(2 / D.r (p 0)) * (incoming 1 0 g p - incoming 1 0 (D.metric i) p)) := by
  have h := incoming_derivative H.metric (H.joined.matching p hp).left
  have h₀ := incoming_derivative (D.metric_smooth i) (H.joined.reference_jet hp)
  rw [← H.incoming_ode hp,h.pd_eq,h₀.pd_eq]
  exact h.sub h₀

theorem expansion_conserved (hp : p ∈ Ω) :
    Directional p 0 (fun z => (D.r (z 0) * D.r (z 0)) *
      (incoming 1 0 g z - incoming 1 0 (D.metric i) z)) 0 := by
  have hr := D.along_radius (H.radial p hp)
  have hv := D.r_pos (p 0)
  have hd := (hr.mul hr).mul (H.incoming_deriv hp)
  convert hd using 1
  field_simp
  ring

theorem form_conserved (hp : p ∈ Ω)
    (he : incoming 1 0 g p = incoming 1 0 (D.metric i) p)
    (hk : k ∈ screen 1 0) (hl : l ∈ screen 1 0) :
    Directional p 0 (fun z => (pdM g z 1 k l - pdM (D.metric i) z 1 k l) /
      D.r (z 0)) 0 := by
  have hr := D.r_deriv (H.radial p hp)
  have hv := D.r_pos (p 0)
  have hd := ((pd_spec (pdM_smooth H.metric 1 k l) p 0).fun_sub
    (pd_spec (pdM_smooth (D.metric_smooth i) 1 k l) p 0)).fun_div hr hv.ne'
  rw [H.form_ode hp he hk hl] at hd
  simpa only [Directional,update_self,update_eq_self,div_mul_cancel₀ _ hv.ne',mul_one,
    sub_self,zero_div] using hd

theorem radiation_conserved (hp : p ∈ Ω) (hk : k ∈ screen 1 0) :
    Directional p 0 (fun z => exterior a z 1 k - D.η i z k) 0 := by
  have hd := (Directional.of_smooth (H.exterior_smooth 1 k) 0 (p := p)).sub
    (Directional.of_smooth (D.eta_smooth i k) 0)
  rwa [H.eta_transport hp hk,sub_self] at hd

end Realized
end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
