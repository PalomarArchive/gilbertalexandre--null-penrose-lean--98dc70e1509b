module

public import NullPenrose.Characteristic.QuasilinearUpperPhysicalPast
public import NullPenrose.Characteristic.QuasilinearUpperPull

/-!
# Transfer of the matching jets to any regular return chart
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

variable {P Q R : Spacetime → Spacetime} {F B : Spacetime → Mat}

theorem jacobian_contDiff (h : ContDiffAt ℝ ∞ P p) : ContDiffAt ℝ ∞ (jacMat P) p :=
  smooth_matrix fun i j => contDiffAt_jacMat h (by simp) i j

theorem pull_smooth (h : ContDiffAt ℝ ∞ P p) (hf : ContDiffAt ℝ ∞ F (P p)) :
    ContDiffAt ℝ ∞ (pullMetric P F) p := by
  have ht : ContDiffAt ℝ ∞ (fun z => (jacMat P z)ᵀ) p :=
    smooth_matrix fun i j => contDiffAt_jacMat h (by simp) j i
  exact (ht.mul (hf.comp p h)).mul (jacobian_contDiff h)

theorem pull_comp (h : ContDiffAt ℝ ∞ P p) (hh : ContDiffAt ℝ ∞ Q (P p))
    (F : Spacetime → Mat) : pullMetric P (pullMetric Q F) =ᶠ[𝓝 p] pullMetric (Q ∘ P) F := by
  filter_upwards [(h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
    h.continuousAt.eventually ((hh.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))]
    with z hz hz'
  have hd := hz.differentiableAt one_ne_zero
  have hd' := hz'.differentiableAt one_ne_zero
  have hj : jacMat (Q ∘ P) z = jacMat Q (P z) * jacMat P z := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,jacobian hd,jacobian hd',jacobian (hd'.comp z hd),fderiv_comp _ hd' hd]
    rfl
  rw [pullMetric,pullMetric,pullMetric,hj,Matrix.transpose_mul]
  simp only [Function.comp_apply,Matrix.mul_assoc]

theorem pulled_jets (h : ContDiffAt ℝ ∞ P p) (hQ : ContinuousAt Q (P p)) (hp : P p 1 = 0)
    (hq : Q (P p) = p) (he : P ∘ Q =ᶠ[𝓝 (P p)] id)
    (hf : ContDiffAt ℝ ∞ F (P p)) (hb : ContDiffAt ℝ ∞ B (P p))
    (ha : ∀ᶠ z in 𝓝 (P p), z 1 < 0 → F =ᶠ[𝓝 z] B) (n : ℕ) :
    iteratedFDeriv ℝ n (pullMetric P F) p = iteratedFDeriv ℝ n (pullMetric P B) p := by
  have ht : Tendsto (Function.update (P p) 1) (𝓝[<] (0:ℝ)) (𝓝 (P p)) := by
    have hh := (hasDerivAt_update (P p) 1 (P p 1)).continuousAt.tendsto
    rw [Function.update_eq_self,hp] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hv := hQ.tendsto.comp ht
  rw [hq] at hv
  apply tendsto_nhds_unique_of_eventuallyEq
    (((pull_smooth h hf).continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp hv)
    (((pull_smooth h hb).continuousAt_iteratedFDeriv (k := n) (by simp)).tendsto.comp hv)
  filter_upwards [ht.eventually he,ht.eventually ha,self_mem_nhdsWithin,
    hv.eventually ((h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))]
    with t h₁ h₂ h₃ h₄
  let z := Q (Function.update (P p) 1 t)
  have hz : P z = Function.update (P p) 1 t := h₁
  have hh : F =ᶠ[𝓝 (P z)] B := by
    rw [hz]
    exact h₂ (by rwa [Function.update_self])
  have h₅ : ContinuousAt P z := h₄.continuousAt
  have h₆ : pullMetric P F =ᶠ[𝓝 z] pullMetric P B := by
    filter_upwards [h₅.eventually hh] with r hr
    rw [pullMetric,pullMetric,hr]
  exact (h₆.iteratedFDeriv ℝ n).eq_of_nhds


variable (h : Normalized w L ν a O J D G A χ)
  (hc : Collared h.long ν b d V y)
include h hc

/-- The choice of the extension away from the characteristic surface
does not enter the metric or electromagnetic jets in the returned
coordinates. The transition to the old solution is the map R. -/
theorem return_jets (i : Bool) (hp : P p ∈ LegStrip 1 0 O D)
    (hv : P p 0 ∈ Ioo 0 V) (hP : ContDiffAt ℝ ∞ P p) (hQ : ContinuousAt Q (P p))
    (hq : Q (P p) = p) (he : P ∘ Q =ᶠ[𝓝 (P p)] id) (hr : χ i ∘ P =ᶠ[𝓝 p] R)
    (n : ℕ) :
    iteratedFDeriv ℝ n (pullMetric P (Einstein.metric (y i))) p =
      iteratedFDeriv ℝ n (pullMetric R (Einstein.metric (w i))) p ∧
    iteratedFDeriv ℝ n (pullMetric P (exterior (potential (y i)))) p =
      iteratedFDeriv ℝ n (pullMetric R (exterior (potential (w i)))) p := by
  have hu : P p 1 ∈ Ioo b d := by rw [hp.1];exact ⟨hc.negative,hc.positive⟩
  have hs := hc.smooth i (fromChart (P p)) ⟨hu,hv,mem_univ _⟩
  have hz : ContDiffAt ℝ ∞ (y i ∘ fromChart) (P p) :=
    hs.comp _ fromChart.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ (Einstein.metric (y i)) (P p) :=
    metricL.contDiff.contDiffAt.comp _ hz
  have ha : ContDiffAt ℝ ∞ (potential (y i)) (P p) :=
    potentialL.contDiff.contDiffAt.comp _ hz
  have hG : ContDiffAt ℝ ∞ (G i) (P p) :=
    smooth_matrix fun k l => (h.long.metric i k l).contDiffAt
  have hA : ContDiffAt ℝ ∞ (exterior (A i)) (P p) :=
    smooth_exterior (h.long.potential i).contDiffAt
  have hh := h.physical_past hc i hp hv
  have hh' (F : Spacetime → Mat) : iteratedFDeriv ℝ n (pullMetric P (pullMetric (χ i) F)) p =
      iteratedFDeriv ℝ n (pullMetric R F) p :=
    (((pull_comp hP (h.smooth i _ hp) F).trans (pull_germ hr F)).iteratedFDeriv ℝ n).eq_of_nhds
  exact ⟨(pulled_jets hP hQ hp.1 hq he hg
      (hG.congr_of_eventuallyEq (h.metric i _ hp).symm)
      (hh.mono fun _ hz ht => (hz ht).1) n).trans (hh' _),
    (pulled_jets hP hQ hp.1 hq he (smooth_exterior ha)
      (hA.congr_of_eventuallyEq (h.maxwell i _ hp).symm)
      (hh.mono fun _ hz ht => (hz ht).2) n).trans (hh' _)⟩

end Normalized

end NullPenrose.Characteristic.Goursat.Crossing.Upper
