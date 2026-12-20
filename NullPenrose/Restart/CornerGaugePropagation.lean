module

public import NullPenrose.Restart.CornerGaugeRecovery
public import NullPenrose.Characteristic.QuasilinearLocalWave

/-!
# Gauge propagation over an arbitrary finite affine interval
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

namespace GaugeWave

open Metric

variable {g H : Coord → Mat} {C : Coord → Coord} {Υ : Coord → ℝ}
    {ν ε V V' r : ℝ} {x : Plane}

/-- The reduced Einstein–Maxwell equations, the Bianchi identities and
zero gauge values on both legs suffice. The gauge errors and the full
physical equations hold on a uniform smaller closed slab. -/
theorem propagate (hε : 0 < ε) (hr : 0 < r) (hV : 0 < V') (hV' : V' < V)
    (h : ∀ p ∈ slab ε V (closedBall x r), ReducedField g H ν C Υ p) :
    ∃ d ∈ Ioo 0 ε, ∀ p ∈ slab d V' (closedBall x (r/2)),
      C (toChart p) = 0 ∧ Υ (toChart p) = 0 ∧ EinsteinMaxwellAt g H ν (toChart p) := by
  have hh := patches (slab_closedInterior hε (hV.trans hV') hr) h
  obtain ⟨δ,hδ,hδ'⟩ := Subsidiary.shrink hε hr hh
  obtain ⟨d,hd,hd'⟩ := hδ'.unique hV hV'
  have hdε := hd.2.trans_le hδ.2
  have hz : ∀ p ∈ slab d V' (closedBall x (r/2)), state C Υ (toChart p) = 0 := by
    intro p hp
    simpa only [Function.comp_apply,decode_encode one_pos] using hd' p hp
  have hi : slab d V' (closedBall x (r/2)) ⊆ slab ε V (closedBall x r) :=
    fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans hdε.le⟩,
      ⟨hp.2.1.1,hp.2.1.2.trans hV'.le⟩,closedBall_subset_closedBall (by linarith) hp.2.2⟩
  have he := recover (slab_closedInterior hd.1 hV (half_pos hr)) (fun p hp => h p (hi hp)) hz
  exact ⟨d,⟨hd.1,hdε⟩,fun p hp =>
    ⟨congrArg Prod.fst (hz p hp),congrArg Prod.snd (hz p hp),he p hp⟩⟩

end GaugeWave

end Chart

end

end NullPenrose.Characteristic.Goursat
