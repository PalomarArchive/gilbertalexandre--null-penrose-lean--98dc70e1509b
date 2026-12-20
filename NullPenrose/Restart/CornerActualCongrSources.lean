module

public import NullPenrose.Restart.CornerEinsteinSlab

/-!
# First-order changes of the prescribed gauge sources

With the background connection fixed, the errors change by subtracting
the source increments. The reduced equations only see their first jets.
-/

@[expose] public section

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Einstein

open Real Set Filter Topology Function
open scoped ContDiff

set_option autoImplicit false

open Transverse Reduction Quasilinear Quasilinear.Wave
open NullPenrose.ShearedFit.RN
open NullPenrose.ShearedFit.RN.Pulse.Development
open RadialChart (Index Mat)
open Matrix
open scoped Matrix.Norms.Operator

variable {B B' : GaugeData} {ν : ℝ} {u : Slice → Value} {p : Slice}

namespace Actual

lemma wave_change {g : Coord → Mat} (hD : B'.D = B.D) :
    B'.C g = fun z => B.C g z + (B.h z - B'.h z) := by
  ext z i
  simp only [GaugeData.C,GaugeData.waveGauge,GaugeData.Dg,hD,Pi.add_apply,Pi.sub_apply]
  abel

lemma lorenz_change {g : Coord → Mat} {a : Coord → Coord} (hD : B'.D = B.D) :
    B'.Υ g a = fun z => B.Υ g a z + (B.ψ z - B'.ψ z) := by
  funext z
  simp only [GaugeData.Υ,GaugeData.lorenzGauge,GaugeData.Da,hD]
  abel

lemma derivative_change {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g h : Coord → F} {x : Coord}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hd : fderiv ℝ h x = fderiv ℝ g x) :
    fderiv ℝ (fun z => f z + (g z - h z)) x = fderiv ℝ f x := by
  have H := (hf.differentiableAt (by simp)).hasFDerivAt.fun_add
    (((hg.differentiable (by simp) x).hasFDerivAt).fun_sub
      (hh.differentiable (by simp) x).hasFDerivAt)
  simpa only [hd,sub_self,add_zero] using H.fderiv

lemma pd_component {f g : Coord → Coord} {x : Coord}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hd : fderiv ℝ f x = fderiv ℝ g x) (i j : Index) :
    RadialChart.pd i (fun z => f z j) x = RadialChart.pd i (fun z => g z j) x := by
  have h₁ := hf.differentiableAt (by simp)
  have h₂ := hg.differentiableAt (by simp)
  rw [Gauge.pd_identify ((differentiableAt_pi.mp h₁) j),
    Gauge.pd_identify ((differentiableAt_pi.mp h₂) j),
    NullPenrose.Curvature.pd,NullPenrose.Curvature.pd,fderiv_apply h₁,fderiv_apply h₂,hd]

/-- The physical metric and Maxwell field stay fixed. Equality of the first
jets of the two sources preserves the subsidiary gauges at this point. -/
theorem sources_congr (hu : Actual B ν u p) (hD : B'.D = B.D)
    (hh : B'.h (toChart p) = B.h (toChart p))
    (he : B'.ψ (toChart p) = B.ψ (toChart p))
    (hd : fderiv ℝ B'.h (toChart p) = fderiv ℝ B.h (toChart p))
    (hψ : fderiv ℝ B'.ψ (toChart p) = fderiv ℝ B.ψ (toChart p)) : Actual B' ν u p := by
  have hw : B'.C (metric u) (toChart p) = B.C (metric u) (toChart p) := by
    simp only [wave_change hD,hh,sub_self,add_zero]
  have hl : B'.Υ (metric u) (potential u) (toChart p) = 0 := by
    simp only [lorenz_change hD,he,sub_self,add_zero,hu.lorenz]
  have hc : ContDiffAt ℝ ∞ (B'.C (metric u)) (toChart p) := by
    rw [wave_change hD]
    exact hu.covector.add (B.hh.sub B'.hh).contDiffAt
  have hs : ContDiffAt ℝ ∞ (B'.Υ (metric u) (potential u)) (toChart p) := by
    rw [lorenz_change hD]
    exact hu.scalar.add (B.hψ.sub B'.hψ).contDiffAt
  have hC : fderiv ℝ (B'.C (metric u)) (toChart p) = fderiv ℝ (B.C (metric u)) (toChart p) := by
    rw [wave_change hD]
    exact derivative_change hu.covector B.hh B'.hh hd
  have hL : fderiv ℝ (B'.Υ (metric u) (potential u)) (toChart p) =
      fderiv ℝ (B.Υ (metric u) (potential u)) (toChart p) := by
    rw [lorenz_change hD]
    exact derivative_change hu.scalar B.hψ B'.hψ hψ
  refine ⟨⟨hu.metric,hu.form,hc,hs,hu.nonsingular,hu.symmetric,hu.skew,hu.closed,
    ⟨?_,?_⟩,fun hx => ⟨(hu.axes hx).1,hw.trans hu.wave,hl⟩⟩,
    hu.signature,hu.temporal,hw.trans hu.wave,hl,hu.physical⟩
  · intro i j
    rw [hu.reduced.einstein,covDeriv,covDeriv,covDeriv,covDeriv,
      pd_component hc hu.covector hC,pd_component hc hu.covector hC,hw]
  intro i
  rw [hu.reduced.maxwell,Gauge.pd_identify (hs.differentiableAt (by simp)),
    Gauge.pd_identify (hu.scalar.differentiableAt (by simp)),NullPenrose.Curvature.pd,
    NullPenrose.Curvature.pd,hL]

end Actual

end NullPenrose.Characteristic.Goursat.Chart.Einstein
