module

public import NullPenrose.Characteristic.ImmersionCausal

/-!
# Dominant energy after the transverse extension
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.Potential NullPenrose.Matrix2x2 NullPenrose.NonzeroImpactAndBalance
open Matrix NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.Characteristic.RotRay
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open Tensor
open Screen (Base)

namespace Horizon

open Collar (foot atH ell other horizontal Tan proj)
open Collar.Fields (flat)

namespace Gaussian

namespace Immersion

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


namespace Cylinder

variable {S : Cylinder E} {M : Ambient E} {z : Base} (h : S.NullAt M z)

lemma NullAt.valid {u v : V3}
    (ht : (Tetrad.standard (horizontal u) (horizontal v)).Valid (S.extend.pullback M) (atH z)) :
    (S.frame z u v).Valid M (S.e z) := by
  have he := S.extend.valid M ht
  rwa [S.frame_eq,S.on_sheet] at he

include h

lemma NullAt.causal {a : Event} (ha : Tan z.2 a) (hl : 0 ≤ a.1) (hn : 0 ≤ a.2.1)
    (hg : (S.extend.pullback M).g (atH z) a a ≤ 0) :
    Causal M (S.e z) (S.L z) (S.n z) (S.extend.D (atH z) a) := by
  have h₁ := (h.split.hl a).trans_le (neg_nonpos.mpr hn)
  have h₂ := (h.split.hn a).trans_le (neg_nonpos.mpr hl)
  have ht : Tan (atH z).2.2 a := ha
  rw [S.extend.metric M ht ht,S.on_sheet] at hg
  rw [S.extend.metric M (ell_tan _) ht,S.generator,S.on_sheet] at h₁
  rw [S.extend.metric M (other_tan _) ht,S.transverse,S.on_sheet] at h₂
  exact ⟨hg,h₁,h₂⟩

variable [FiniteDimensional ℝ E]

theorem NullAt.transfer (hd : Module.finrank ℝ E = 4) {ν : ℝ} (hdc : S.DominantAt M ν z)
    {u v : V3}
    (ht : (Tetrad.standard (horizontal u) (horizontal v)).Valid (S.extend.pullback M) (atH z))
    {a : Event} (ha : Tan z.2 a) (hl : 0 ≤ a.1) (hn : 0 ≤ a.2.1)
    (hg : (S.extend.pullback M).g (atH z) a a ≤ 0) :
    0 ≤ (S.extend.pullback M).einstein ν (atH z) (horizontal u) (horizontal v) ell a := by
  have hv := NullAt.valid ht
  obtain ⟨J,hj,hf⟩ := hdc u v ht.hu ht.hv hv
  have h₁ := hv.pair_nonpos hd hj (h.causal ha hl hn hg)
  rw [hf] at h₁
  rw [S.extend.einstein_map M hd h.split ht ν (ell_tan _) ha,S.frame_eq,
    S.on_sheet,S.generator]
  exact neg_nonpos.mp h₁

end Cylinder

end Immersion
end Gaussian
end Horizon
end
end NullPenrose.ShearedFit
