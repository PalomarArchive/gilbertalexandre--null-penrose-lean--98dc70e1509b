module

public import NullPenrose.ShearedComplete.D3Directions
public import NullPenrose.ShearedComplete.D3Fatou

/-!
# Intrinsic expression for the cost and its continuity away from a break
-/

@[expose] public section

namespace NullPenrose.ShearedFit

noncomputable section

open Real Set Filter Topology MeasureTheory Function
open NullPenrose.SphereCalculus NullPenrose.Schwarzschild NullPenrose.Fit
open NullPenrose.NonzeroImpactWitness NullPenrose.RayFamily
open NullPenrose.Potential NullPenrose.Potential.Unconditional


open Matrix
open NullPenrose.Characteristic NullPenrose.Characteristic.Momentum
open NullPenrose.AdaptedFrame NullPenrose.NonzeroImpactAndBalance NullPenrose.Matrix2x2
open NullPenrose.GeneralCoframeReduction (ShearRay ofPM)
open NullPenrose.Characteristic.RotRay
open Tensor
open Screen (Base)
open Polar FiniteInequality


namespace RN


namespace Layered

variable (S : Layered) {ω : Angle} {w : ℕ → Angle} {s : ℝ}

def RegularField {E : Type*} [TopologicalSpace E] (F : Base → E) :=
  ∀ ω s, 0 < s → s ∉ (S.X ω).cuts →
    ContinuousWithinAt F (Ioi (0:ℝ) ×ˢ S2) (s,sky ω)

lemma area_value (ω : Angle) (hs : 0 ≤ s) :
    (S.X ω).ρ s = Screen.det (sky ω) (S.atlas.C S.u s (sky ω)) := by
  rw [← (S.X ω).M_det]
  exact (Screen.det_eq (axes_frame ω) (S.realize ω s hs)).symm

lemma tendsto_area (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω))) (hs : 0 ≤ s) :
    Tendsto (fun n => (S.X (w n)).ρ s) atTop (𝓝 ((S.X ω).ρ s)) := by
  simp only [S.area_value _ hs]
  have H := (det_continuous.tendsto _).comp
    (hw.prodMk_nhds (((S.atlas.C_fixed S.delay s).tendsto _).comp hw))
  simpa only [Function.comp_def] using H

def tangentLen (x v : V3) := v ⬝ᵥ v - (v ⬝ᵥ x)^2

lemma length_value (ω : Angle) (hs : 0 ≤ s) :
    sq (S.toComplete.connection ω s) = tangentLen (sky ω)
      (Screen.trans (S.atlas.C S.u s (sky ω)) (S.W (s,sky ω))) := by
  have hf := axes_frame ω
  have he := S.realize ω s hs
  rw [tangentLen,hf.dot_eq]
  simp only [sq,Complete.connection,Complete.w,he.P_apply hf,Screen.trans_dot,sky]
  ring


lemma tendsto_field {E : Type*} [TopologicalSpace E] {F : Base → E}
    (hF : S.RegularField F) (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)))
    (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    Tendsto (fun n => F (s,sky (w n))) atTop (𝓝 (F (s,sky ω))) :=
  (hF ω s hs hn).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_nhds.prodMk_nhds hw,Eventually.of_forall fun _ =>
      ⟨hs,nVec_dot_self _ _⟩⟩)

lemma tendsto_price (hW : S.RegularField S.W) (he : S.RegularField S.e)
    (hw : Tendsto (fun n => sky (w n)) atTop (𝓝 (sky ω)))
    (hs : 0 < s) (hn : s ∉ (S.X ω).cuts) :
    Tendsto (fun n => S.toComplete.price (w n) s) atTop
      (𝓝 (S.toComplete.price ω s)) := by
  have hc : Continuous (fun p : Endo × V3 => Screen.trans p.1 p.2) :=
    (Screen.trans_smooth (k := 2) contDiff_fst contDiff_snd).continuous
  have hL : Continuous (fun p : V3 × V3 => tangentLen p.1 p.2) :=
    (continuous_snd.dotProduct continuous_snd).sub
      ((continuous_snd.dotProduct continuous_fst).pow 2)
  have hC := ((S.atlas.C_fixed S.delay s).tendsto _).comp hw
  have hT := (hc.tendsto _).comp (hC.prodMk_nhds (S.tendsto_field hW hw hs hn))
  have hq := S.tendsto_area hw hs.le
  simp only [Complete.price,S.length_value _ hs.le]
  exact (((hL.tendsto _).comp (hw.prodMk_nhds hT)).div hq
    ((S.X ω).ρ_pos hs.le).ne').add (hq.mul (S.tendsto_field he hw hs hn))

end Layered

end RN


end

end NullPenrose.ShearedFit
