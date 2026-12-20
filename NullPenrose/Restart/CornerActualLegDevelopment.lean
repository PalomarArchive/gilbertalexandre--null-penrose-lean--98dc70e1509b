module

public import NullPenrose.Restart.CornerActualLegVacuum
public import NullPenrose.Restart.CornerProposition

/-!
# A signed affine cylinder from the normalized optical data
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein

open Stereo Quasilinear.Wave

variable {ν s₀ s₁ s₂ sTop sMax : ℝ} {l u : Sphere → ℝ}
    {O : Set ℝ} {G K : MetricFamily} {A η : PotentialFamily}

/-- The two scales control only the two common leg lengths. Smoothness
and the field equations hold on both sides of the physical null sheet,
including its end sections. -/
theorem development (h : Seed.Long ν O G A) (k : Seed.Free G K η)
    (hl : Factor l) (hu : Factor u) (ha : s₀ < sTop) (h₁₂ : s₁ ≤ s₂) (hs₂ : s₂ < sTop)
    (h₁ : (sTop - s₀) * oscillation l < sMax - s₀)
    (h₂ : (sTop - s₁) * oscillation u < sTop - s₀)
    (hO : Ico 0 ((sMax - s₀) / upper l) ⊆ O) (hr : PrescribedReadings G (sTop - s₀) l u) :
    ∃ U H w ε W z, (sTop - s₀) / lower l < H ∧ Icc 0 H ⊆ O ∧
      Seed.FirstSlab ν U H G K A η w ∧ Recovered ν s₀ s₁ s₂ l w ε W z ∧
      (A = 0 → η = 0 → (∀ i q, (w i q).2 = 0) ∧ Bare ν ε W z) := by
  obtain ⟨U,H,H',V,V',w,y,b,e,hm,_,hf,_,he,hv⟩ :=
    normalized h k hl hu (sub_pos.mpr ha) (sub_pos.mpr (h₁₂.trans_lt hs₂)) h₁ h₂ hO hr
  obtain ⟨ε,W,z,hz,hb⟩ := recover_extension hl hu he hm hs₂
  exact ⟨U,H,w,ε,W,z,hm.old,
    fun _ ht => hO ⟨ht.1,ht.2.trans_lt (hm.old_extra.trans hm.lower_slab)⟩,
    hf,hz,fun hA hη => ⟨(hv hA hη).1,hb (hv hA hη).2⟩⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
