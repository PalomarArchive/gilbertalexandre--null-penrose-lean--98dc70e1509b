module

public import NullPenrose.Characteristic.QuasilinearCrossSources
public import NullPenrose.Restart.CornerEinsteinOperator

/-!
# Preservation of the reduced Einstein–Maxwell operator on the incoming side
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Chart.Stereo

open Real Set Filter Topology Metric
open scoped ContDiff

open NullPenrose.ShearedFit.RN NullPenrose.Curvature Matrix
open Pulse.Development Einstein
open RadialChart (Index Mat)

variable {i : Bool} {p : Spacetime} {B C : GaugeData}

theorem rhs_congr (hD : B.D = C.D) (hh : B.h p = C.h p)
    (hd : fderiv ℝ B.h p = fderiv ℝ C.h p)
    (he : fderiv ℝ B.ψ p = fderiv ℝ C.ψ p)
    (ν : ℝ) (G I : Mat) (a : Coord) (dG : Index → Mat) (da : Mat) :
    B.rhsG ν p G I a dG da = C.rhsG ν p G I a dG da ∧
      B.rhsA p G I a dG da = C.rhsA p G I a dG da := by
  have h₁ (x j : Index) :
      RadialChart.pd x (fun z => B.h z j) p = RadialChart.pd x (fun z => C.h z j) p := by
    have hb := B.hh.differentiable (by simp) p
    have hc := C.hh.differentiable (by simp) p
    rw [Gauge.pd_identify ((differentiableAt_pi.mp hb) j),
      Gauge.pd_identify ((differentiableAt_pi.mp hc) j),pd,pd,fderiv_apply hb,
      fderiv_apply hc,hd]
  have h₂ (x : Index) : RadialChart.pd x B.ψ p = RadialChart.pd x C.ψ p := by
    rw [Gauge.pd_identify (B.hψ.differentiable (by simp) p),
      Gauge.pd_identify (C.hψ.differentiable (by simp) p),pd,pd,he]
  constructor
  · ext x y
    simp only [GaugeData.rhsG,GaugeData.covFirst,GaugeData.waveGauge,GaugeData.waveFirst,
      GaugeData.Dg,GaugeData.connectionG,hD,hh,h₁]
  ext x
  simp only [GaugeData.rhsA,GaugeData.lorenzFirst,GaugeData.Da,GaugeData.connectionA,hD,h₂]

theorem op_congr {q : Slice} (hD : B.D = C.D) (hh : B.h (toChart q) = C.h (toChart q))
    (hd : fderiv ℝ B.h (toChart q) = fderiv ℝ C.h (toChart q))
    (he : fderiv ℝ B.ψ (toChart q) = fderiv ℝ C.ψ (toChart q))
    (ν : ℝ) (u : Slice → Value) :
    (formula B ν).op u q = (formula C ν).op u q := by
  have hs (s : Argument) (h : s.1 = q) :
      source B ν s = source C ν s := by
    obtain ⟨hm,ha⟩ := rhs_congr hD hh hd he ν (metricL s.2.1) (metricL s.2.1)⁻¹
      (potentialL s.2.1) (dg s.2.2) (da s.2.2)
    have hm' : rhsMetric B ν s = rhsMetric C ν s := by unfold rhsMetric; rwa [h]
    have ha' : rhsPotential B s = rhsPotential C s := by unfold rhsPotential; rwa [h]
    simp only [source,hm',ha']
  exact congrArg (_ - ·) (hs (q,u q,first u q) rfl)

theorem Sources.revised_first (S : Sources) (R : LegSources 0) (hp : p 1 ≤ 0)
    (hm : ∀ᶠ q in 𝓝 p, q 1 < 0 →
      S.h i (short q) = R.h i (short q) ∧ S.ψ i (short q) = R.ψ i (short q)) :
    ((S.revise_short R).data i).h p = (S.data i).h p ∧
    ((S.revise_short R).data i).ψ p = (S.data i).ψ p ∧
    fderiv ℝ ((S.revise_short R).data i).h p = fderiv ℝ (S.data i).h p ∧
    fderiv ℝ ((S.revise_short R).data i).ψ p = fderiv ℝ (S.data i).ψ p := by
  obtain ⟨h₀,h₁⟩ := S.revised_jets R hp hm 0
  obtain ⟨h₂,h₃⟩ := S.revised_jets R hp hm 1
  refine ⟨?_,?_,ContinuousLinearMap.ext fun v => ?_,ContinuousLinearMap.ext fun v => ?_⟩
  · simpa only [iteratedFDeriv_zero_apply] using DFunLike.congr_fun h₀ (fun _ => 0)
  · simpa only [iteratedFDeriv_zero_apply] using DFunLike.congr_fun h₁ (fun _ => 0)
  · simpa only [iteratedFDeriv_one_apply] using DFunLike.congr_fun h₂ (fun _ => v)
  · simpa only [iteratedFDeriv_one_apply] using DFunLike.congr_fun h₃ (fun _ => v)

theorem Sources.revised_op (S : Sources) (R : LegSources 0) {q : Slice} (hq : q.1 ≤ 0)
    (hm : ∀ᶠ p in 𝓝 (toChart q), p 1 < 0 →
      S.h i (short p) = R.h i (short p) ∧ S.ψ i (short p) = R.ψ i (short p))
    (ν : ℝ) (u : Slice → Value) :
    (formula ((S.revise_short R).data i) ν).op u q =
      (formula (S.data i) ν).op u q := by
  obtain ⟨hh,_,hd,he⟩ := S.revised_first R (p := toChart q) hq hm
  exact op_congr (B := (S.revise_short R).data i) (C := S.data i) (q := q) rfl hh hd he ν u

end NullPenrose.Characteristic.Goursat.Chart.Stereo
