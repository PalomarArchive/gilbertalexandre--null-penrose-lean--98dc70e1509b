module

public import NullPenrose.Characteristic.QuasilinearUpperPhysicalJets
public import NullPenrose.Characteristic.QuasilinearUpperOverlap

/-!
# Uniform physical agreement below compact parts of the horizon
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

variable {ρ : Bool → Spacetime → Spacetime} {K : Set ℝ} {X : Bool → Set Plane}

theorem pull_germ {f g : Spacetime → Spacetime} (he : f =ᶠ[𝓝 p] g) (m : Spacetime → Mat) :
    pullMetric f m =ᶠ[𝓝 p] pullMetric g m := by
  filter_upwards [he.eventuallyEq_nhds] with z hz
  have hh : jacMat f z = jacMat g z := by
    ext i j
    have hi : (fun q => f q i) =ᶠ[𝓝 z] fun q => g q i :=
      hz.mono fun _ ht => congrFun ht i
    simp only [jacMat,Matrix.of_apply,NullPenrose.Curvature.pd,hi.fderiv_eq]
  rw [pullMetric,pullMetric,hh,hz.eq_of_nhds]

def PhysicalPull (ρ : Bool → Spacetime → Spacetime) (w y : Bool → Slice → Value)
    (i : Bool) (p : Spacetime) : Prop :=
  Einstein.metric (y i) =ᶠ[𝓝 p] pullMetric (ρ i) (Einstein.metric (w i)) ∧
  exterior (potential (y i)) =ᶠ[𝓝 p] pullMetric (ρ i) (exterior (potential (w i)))

variable (h : Normalized w L ν a O J D G A χ)
  (hc : Collared h.long ν b d V y)
include h hc

theorem transition_past (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V)
    (he : ρ i =ᶠ[𝓝 p] χ i) :
    ∀ᶠ z in 𝓝 p, z 1 < 0 → PhysicalPull ρ w y i z := by
  filter_upwards [h.physical_past hc i hp hv,he.eventuallyEq_nhds] with z hz hρ
  exact fun hs => ⟨(hz hs).1.trans (pull_germ hρ.symm _),(hz hs).2.trans (pull_germ hρ.symm _)⟩

theorem transition_jets (i : Bool) (hp : p ∈ LegStrip 1 0 O D) (hv : p 0 ∈ Ioo 0 V)
    (he : ρ i =ᶠ[𝓝 p] χ i) (n : ℕ) :
    iteratedFDeriv ℝ n (Einstein.metric (y i)) p =
      iteratedFDeriv ℝ n (pullMetric (ρ i) (Einstein.metric (w i))) p ∧
    iteratedFDeriv ℝ n (exterior (potential (y i))) p =
      iteratedFDeriv ℝ n (pullMetric (ρ i) (exterior (potential (w i)))) p := by
  have hh := h.physical_jets hc i hp hv n
  exact ⟨hh.1.trans ((pull_germ he.symm _).iteratedFDeriv ℝ n).eq_of_nhds,
    hh.2.trans ((pull_germ he.symm _).iteratedFDeriv ℝ n).eq_of_nhds⟩

omit h hc in
theorem uniform_horizon {P : Bool → Spacetime → Prop} (hK : IsCompact K)
    (hX : ∀ i, IsCompact (X i))
    (hP : ∀ i, ∀ z ∈ LegStrip 1 0 K (X i), ∀ᶠ r in 𝓝 z, P i r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ z : Spacetime,
      z 1 ∈ Ioo (-δ) δ → z 0 ∈ K → (fromChart z).2.2 ∈ X i → P i z := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, ∀ u ∈ K ×ˢ X i, P i (toChart (t,u)) := by
    rw [Filter.eventually_all]
    intro i
    refine uniform (hK.prod (hX i)) ?_
    intro u hu
    have hp : toChart (0,u) ∈ LegStrip 1 0 K (X i) :=
      ⟨rfl,hu.1,by rw [from_to];exact hu.2⟩
    exact toChart.continuous.continuousAt.eventually (hP i _ hp)
  obtain ⟨δ,hδ,ht⟩ := shrink he
  refine ⟨δ,hδ,?_⟩
  intro i z hz hv hx
  have hm := ht (fromChart z).1 hz i (fromChart z).2 ⟨hv,hx⟩
  rwa [Prod.mk.eta,to_from] at hm

theorem transition_uniform (hK : IsCompact K) (ho : K ⊆ O) (hv : K ⊆ Ioo 0 V)
    (hX : ∀ i, IsCompact (X i)) (hx : ∀ i, X i ⊆ D)
    (he : ∀ i, ∀ p ∈ LegStrip 1 0 K (X i), ρ i =ᶠ[𝓝 p] χ i) :
    ∃ δ : ℝ, 0 < δ ∧ b < -δ ∧ ∀ i, ∀ p : Spacetime,
      p 1 ∈ Ioo (-δ) 0 → p 0 ∈ K → (fromChart p).2.2 ∈ X i → PhysicalPull ρ w y i p := by
  obtain ⟨ε,hε,hu⟩ := uniform_horizon
    (P := fun i p => p 1 < 0 → PhysicalPull ρ w y i p) hK hX
    (fun i p hp => h.transition_past hc _ (strip_mono _ _ ho (hx i) hp)
      (hv hp.2.1) (he i p hp))
  obtain ⟨δ,hδ,hh⟩ := exists_between (lt_min hε (neg_pos.mpr hc.negative))
  obtain ⟨hd,hb⟩ := lt_min_iff.mp hh
  refine ⟨δ,hδ,by linarith,?_⟩
  intro i p hp hv hx
  exact hu i p ⟨(neg_lt_neg hd).trans hp.1,hp.2.trans hε⟩ hv hx hp.2

theorem physical_past_uniform (hK : IsCompact K) (ho : K ⊆ O) (hv : K ⊆ Ioo 0 V) :
    ∃ δ : ℝ, 0 < δ ∧ b < -δ ∧ ∀ i, ∀ p : Spacetime,
      p 1 ∈ Ioo (-δ) 0 → p 0 ∈ K → (fromChart p).2.2 ∈ closure (cover.angle i).target →
      PhysicalPull χ w y i p :=
  h.transition_uniform hc hK ho hv target_compact h.long.covers
    (fun _ _ _ => Filter.EventuallyEq.rfl)

end Normalized

end NullPenrose.Characteristic.Goursat.Crossing.Upper
