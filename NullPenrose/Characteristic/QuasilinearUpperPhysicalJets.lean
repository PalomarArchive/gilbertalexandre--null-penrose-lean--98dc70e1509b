module

public import NullPenrose.Characteristic.QuasilinearUpperPhysicalData
public import NullPenrose.Restart.CornerCollar

/-!
# Agreement of every physical jet at the reversed horizon
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NullPenrose.Characteristic.Goursat.Crossing.Upper

open Real Set Filter Topology Metric
open scoped ContDiff

open Transverse Chart Chart.Einstein Chart.Stereo Matrix
open NullPenrose.ShearedFit.RN NullPenrose.Curvature
open Pulse.Development
open RadialChart (Index Mat)
open scoped Matrix.Norms.Operator

variable {ν a b d V : ℝ} {O J : Set ℝ} {D : Set Plane}
  {G : MetricFamily} {A : PotentialFamily} {χ : Bool → Spacetime → Spacetime}
  {w y : Bool → Slice → Value} {L : Bool → LegJet Spacetime}
  {i : Bool} {p : Spacetime}

namespace Normalized

theorem smooth_matrix {m : Spacetime → Mat} (hm : ∀ i j, ContDiffAt ℝ ∞
    (fun z => m z i j) p) : ContDiffAt ℝ ∞ m p := by
  let f : (Index → Spacetime) →ₗ[ℝ] Mat := {
    toFun := fun a => Matrix.of a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hd : ContDiffAt ℝ ∞ (fun z i j => m z i j) p :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hm i)
  exact f.toContinuousLinearMap.contDiff.contDiffAt.comp p hd

theorem pd_smooth_at {F : Spacetime → ℝ} (h : ContDiffAt ℝ ∞ F p) (k : Index) :
    ContDiffAt ℝ ∞ (RadialChart.pd k F) p := by
  have hd : ContDiffAt ℝ ∞ (fun z => fderiv ℝ F z (Pi.single k 1)) p :=
    (h.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [(h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with z hz
  have he := ((hz.differentiableAt one_ne_zero).hasFDerivAt)
  have hu := hasDerivAt_update z k (z k)
  have hh : DifferentiableAt ℝ F (Function.update z k (z k)) := by
    rw [Function.update_eq_self]; exact he.differentiableAt
  simpa only [RadialChart.pd,Function.comp_def,Function.update_eq_self] using
    (hh.hasFDerivAt.comp_hasDerivAt _ hu).deriv

theorem smooth_exterior {B : Spacetime → Spacetime} (hB : ContDiffAt ℝ ∞ B p) :
    ContDiffAt ℝ ∞ (exterior B) p :=
  smooth_matrix fun i j => (pd_smooth_at (contDiffAt_pi.mp hB j) i).sub
    (pd_smooth_at (contDiffAt_pi.mp hB i) j)

theorem exterior_germ {F B : Spacetime → Spacetime} (h : F =ᶠ[𝓝 p] B) :
    exterior F =ᶠ[𝓝 p] exterior B := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  have hd (i j : Index) :
      RadialChart.pd i (fun t => F t j) z = RadialChart.pd i (fun t => B t j) z := by
    have ht := (hasDerivAt_update z i (z i)).continuousAt.tendsto
    rw [Function.update_eq_self] at ht
    exact Filter.EventuallyEq.deriv_eq
      (show (fun t => F (Function.update z i t) j) =ᶠ[𝓝 (z i)]
        fun t => B (Function.update z i t) j from
          (ht.eventually hz).mono fun _ ha => congrFun ha j)
  ext i j
  simp only [exterior,Matrix.of_apply,hd]

theorem jets_from_past {F B : Spacetime → Mat}
    (hF : ContDiffAt ℝ ∞ F p) (hB : ContDiffAt ℝ ∞ B p) (hp : p 1 = 0)
    (he : ∀ᶠ z in 𝓝 p, z 1 < 0 → F =ᶠ[𝓝 z] B) (n : ℕ) :
    iteratedFDeriv ℝ n F p = iteratedFDeriv ℝ n B p := by
  have ht : Tendsto (Function.update p 1) (𝓝[<] (0:ℝ)) (𝓝 p) := by
    have hh := (hasDerivAt_update p 1 (p 1)).continuousAt.tendsto
    rw [Function.update_eq_self,hp] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq
    ((hF.continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp ht)
    ((hB.continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp ht)
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with t hh ht
  have hh' := hh (by rwa [Function.update_self])
  exact (hh'.iteratedFDeriv ℝ n).eq_of_nhds

variable (h : Normalized w L ν a O J D G A χ)
  (hc : Collared h.long ν b d V y)
include h hc

theorem agrees_past (i : Bool) (hp : p 1 ∈ Ioo b 0)
    (hx : (fromChart p).2.2 ∈ D) (hv : p 0 ∈ Ioo 0 V) :
    Einstein.metric (y i) =ᶠ[𝓝 p] G i ∧ exterior (potential (y i)) =ᶠ[𝓝 p] exterior (A i) := by
  have hp' : fromChart p ∈ collar b 0 V D := ⟨hp,hv,hx⟩
  have hm := fromChart.continuous.continuousAt.eventually
    ((collar_open h.long.window).eventually_mem hp')
  have hh : y i ∘ fromChart =ᶠ[𝓝 p] h.long.fields i ∘ fromChart :=
    hm.mono fun _ hz => hc.agrees i hz
  have he : Einstein.metric (y i) =ᶠ[𝓝 p] Einstein.metric (h.long.fields i) :=
    hh.mono fun _ hz => congrArg metricL hz
  have ha : potential (y i) =ᶠ[𝓝 p] potential (h.long.fields i) :=
    hh.mono fun _ hz => congrArg potentialL hz
  rw [LegPatch.fields,metric_encode] at he
  rw [LegPatch.fields,potential_encode] at ha
  exact ⟨he,exterior_germ ha⟩

theorem physical_past_at (i : Bool) (hp : p 1 ∈ Ioo b 0)
    (hx : (fromChart p).2.2 ∈ D) (hv : p 0 ∈ Ioo 0 V)
    (hm : G i =ᶠ[𝓝 p] pullMetric (χ i) (Einstein.metric (w i)))
    (hF : exterior (A i) =ᶠ[𝓝 p] pullMetric (χ i) (exterior (potential (w i)))) :
    Einstein.metric (y i) =ᶠ[𝓝 p] pullMetric (χ i) (Einstein.metric (w i)) ∧
    exterior (potential (y i)) =ᶠ[𝓝 p] pullMetric (χ i) (exterior (potential (w i))) := by
  have ⟨h₁,h₂⟩ := h.agrees_past hc i hp hx hv
  exact ⟨h₁.trans hm,h₂.trans hF⟩

/-- On a one-sided neighborhood of each point of the horizon, both
physical tensor fields agree as germs with the initial development. -/
theorem physical_past (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V) :
    ∀ᶠ z in 𝓝 p, z 1 < 0 →
      Einstein.metric (y i) =ᶠ[𝓝 z] pullMetric (χ i) (Einstein.metric (w i)) ∧
      exterior (potential (y i)) =ᶠ[𝓝 z] pullMetric (χ i) (exterior (potential (w i))) := by
  have hb : b < p 1 := by rw [hp.1];exact hc.negative
  filter_upwards [(continuous_apply 1).continuousAt.eventually (lt_mem_nhds hb),
    fromChart.continuous.snd.snd.continuousAt.eventually (h.long.window.eventually_mem hp.2.2),
    (continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem hv),
    (h.metric i p hp).eventuallyEq_nhds,(h.maxwell i p hp).eventuallyEq_nhds]
    with z h₁ h₂ h₃ h₄ h₅
  exact fun hz => h.physical_past_at hc i ⟨h₁,hz⟩ h₂ h₃ h₄ h₅

theorem physical_jets (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V) (n : ℕ) :
    iteratedFDeriv ℝ n (Einstein.metric (y i)) p =
      iteratedFDeriv ℝ n (pullMetric (χ i) (Einstein.metric (w i))) p ∧
    iteratedFDeriv ℝ n (exterior (potential (y i))) p =
      iteratedFDeriv ℝ n (pullMetric (χ i) (exterior (potential (w i)))) p := by
  have hu : p 1 ∈ Ioo b d := by rw [hp.1];exact ⟨hc.negative,hc.positive⟩
  have hs := hc.smooth i (fromChart p) ⟨hu,hv,mem_univ _⟩
  have hz : ContDiffAt ℝ ∞ (y i ∘ fromChart) p :=
    hs.comp _ fromChart.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ (Einstein.metric (y i)) p :=
    metricL.contDiff.contDiffAt.comp p hz
  have ha : ContDiffAt ℝ ∞ (potential (y i)) p :=
    potentialL.contDiff.contDiffAt.comp p hz
  have hG : ContDiffAt ℝ ∞ (G i) p :=
    smooth_matrix fun k l => (h.long.metric i k l).contDiffAt
  have hA : ContDiffAt ℝ ∞ (exterior (A i)) p :=
    smooth_exterior (h.long.potential i).contDiffAt
  have hh := h.physical_past hc i hp hv
  exact ⟨jets_from_past hg (hG.congr_of_eventuallyEq (h.metric i p hp).symm)
      hp.1 (hh.mono fun _ hz h₁ => (hz h₁).1) n,
    jets_from_past (smooth_exterior ha) (hA.congr_of_eventuallyEq (h.maxwell i p hp).symm)
      hp.1 (hh.mono fun _ hz h₁ => (hz h₁).2) n⟩

end Normalized

end NullPenrose.Characteristic.Goursat.Crossing.Upper
