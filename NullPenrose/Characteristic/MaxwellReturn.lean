module

public import NullPenrose.Characteristic.MaxwellRN

/-!
# Returning the equality equations to the original metric

The angular labeling and affine clock cover the entire segment.
The derivative of the gauge map is onto the physical tangent
space because it sends one null basis to another.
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

theorem Tetrad.Valid.onto {M N : Raw} {y z : Event} {T : Tetrad}
    (h : T.Valid M y) {L : Event →L[ℝ] Event} (k : (T.map L).Valid N z)
    {a : Event} (ha : Tan z.2.2 a) : ∃ b, Tan y.2.2 b ∧ L b = a := by
  let U := T.map L
  refine ⟨-(N.g z a U.n) • T.l + -(N.g z a U.l) • T.n +
    N.g z a U.u • T.u + N.g z a U.v • T.v,?_,?_⟩
  · have hl := h.hl
    have hn := h.hn
    have hu := h.hu
    have hv := h.hv
    unfold Tan at *
    simp only [Prod.snd_add,Prod.smul_snd,add_dotProduct,smul_dotProduct,hl,hn,hu,hv,
      smul_zero,zero_add]
  · have he := k.reconstruct a
    unfold Tan at ha
    rw [ha,zero_smul,sub_zero] at he
    simp only [map_add,map_smul]
    exact he

namespace Affine.Input

variable (I : Input)

theorem onto (hI : SurjOn I.φ S2 S2) {z : Base} (hz : z ∈ tube I.endTime) :
    ∃ w ∈ tube I.chart.S.T, I.oldBase w = z := by
  rcases z with ⟨s,y⟩
  obtain ⟨x,hx,he⟩ := hI hz.1
  refine ⟨(I.A.clock.lapse.time (s,x),x),⟨hx,I.A.clock.lapse.old_mem.mp ?_⟩,?_⟩
  · rw [I.A.clock.lapse.old_time]
    change s ∈ Icc 0 (I.A.T x)
    rw [I.cut x hx,he]
    exact hz.2
  · rw [oldBase,τ,I.A.clock.lapse.old_time,he]

open EM

lemma residual_pull (W : TwoForm) (ν : ℝ) {z : Base} (hz : z ∈ tube I.chart.S.T)
    {u v : V3} (F : Frame u v z.2) {a : Event} (ha : Tan z.2 a) :
    (W.pull I.map).residual I.chart.M (Tetrad.standard (I.chart.B z u) (I.chart.B z v))
      ν (atH z) ell a =
      I.α z * W.residual I.M (I.frameAt z u v) ν (I.center z) ell (I.map.D (atH z) a) := by
  let K := Tetrad.standard (I.chart.B z u) (I.chart.B z v)
  have he : (W.pull I.map).stress I.chart.M K (atH z) ell a =
      W.stress I.M (I.frameAt z u v) (I.center z) (I.frameAt z u v).l (I.map.D (atH z) a) := by
    refine (W.pull_stress I.map I.M K (y := atH z) (b := a) (ell_tan _) ha).trans ?_
    rw [I.map_center]
    rfl
  rw [TwoForm.residual,he,Tetrad.einstein_standard,TwoForm.residual]
  change I.chart.stress ν z u v a - _ = _
  rw [I.stress hz F ν ha,← I.derivative_eq,I.frame_l,
    ((I.frameAt z u v).einstein_first I.M (I.center z) ν _).map_smul,
    (W.stress_linear' I.M (I.frameAt z u v) (I.center z) _).map_smul,
    ← smul_sub,smul_eq_mul]

theorem residual_zero (hI : SurjOn I.φ S2 S2) {W : TwoForm} {ν : ℝ}
    (h : I.chart.Coulomb (W.pull I.map) ν) {z : Base} (hz : z ∈ tube I.endTime)
    {T : Tetrad} (ht : T.Valid I.M (atH z)) {a : Event} (ha : Tan z.2 a) :
    W.residual I.M T ν (atH z) ell a = 0 := by
  obtain ⟨w,hw,rfl⟩ := I.onto hI hz
  obtain ⟨u,v,F⟩ := NullPenrose.Uniformization.CK.frame_at hw.1
  have hk := I.chart.valid hw F
  have hm : (I.frameAt w u v).Valid I.M (I.center w) := I.valid hw F
  obtain ⟨b,hb,he⟩ := hk.onto (L := I.map.D (atH w)) hm (a := a) ha
  have hh := h.residual hw hk hb
  rw [I.residual_pull W ν hw F hb,he] at hh
  change W.residual I.M T ν (I.center w) ell a = 0
  rw [W.residual_frame hm ht]
  exact (mul_eq_zero.mp hh).resolve_left (I.α_pos w).ne'

end Affine.Input

open EM NullPenrose.ChargedPenrose

theorem Affine.Segment.charged_equality {A : Affine.Segment} {S : Affine.Sky A.geometry}
    {W U : TwoForm} {ν τ : ℝ} (hs : SourceFree W U A.geometry.M A.geometry.T)
    (hm : W.ResidualEnergy A.geometry ν) (hν : 0 ≤ ν) (hτ : 1/3 ≤ τ)
    (he : SkyMomentum.energy (S.chargedAt W U τ ν) =
      Real.sqrt (‖SkyMomentum.dipole (S.chargedAt W U τ ν)‖ ^ 2 +
        mCharged ν (initialCharge A.geometry.M W) A.geometry.aC ^ 2))
    {z : Base} (hz : z ∈ tube A.geometry.T)
    {T : Tetrad} (ht : T.Valid A.geometry.M (atH z)) {a : Event} (ha : Tan z.2 a) :
    T.einstein A.geometry.M ν (atH z) ell a = W.stress A.geometry.M T (atH z) ell a := by
  obtain ⟨_,B,hb⟩ := (A.charged_rigidity S hs hm hν hτ).mp he
  exact sub_eq_zero.mp (B.input.residual_zero B.bij.surjOn hb hz ht ha)

end Gaussian

end Horizon

end

end NullPenrose.ShearedFit
