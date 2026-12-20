module

public import NullPenrose.Restart.ExtensionStrip

/-!
# One-sided agreement of all component derivatives at the cut
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open NullPenrose.Characteristic.Goursat.Chart
open Stereo
open NullPenrose.Curvature (jacMat)
open GaugeData.Leg
open TransverseFamily

namespace Continuation

variable {O I : Set ℝ} {D K : Set Plane} {ν : ℝ}
variable {G H J : MetricFamily} {A T W : PotentialFamily}
variable {p : Coord} {i j : Bool}


def Past (O : Set ℝ) (D : Set Plane) : Set Coord :=
  {p | p 1 ∈ O ∧ p 1 < 0 ∧ angular p ∈ D}

lemma Window.past_open (w : Window O D) : IsOpen (Past O D) :=
  (w.opened.preimage (continuous_apply _)).inter
    ((isOpen_lt (continuous_apply _) continuous_const).inter
      (w.window.preimage angular_smooth.continuous))

lemma Window.past_closure (w : Window O D) (hp : p ∈ strip (O ∩ Iic 0) D) :
    p ∈ closure (Past O D) := by
  have h : Tendsto (update p (1:Index)) (𝓝[<] (p 1)) (𝓝 p) := by
    have h := (hasDerivAt_update p 1 (p 1)).continuousAt.continuousWithinAt (s := Iio (p 1))
    unfold ContinuousWithinAt at h
    rw [update_eq_self] at h
    exact h
  apply mem_closure_of_tendsto h
  filter_upwards [self_mem_nhdsWithin, h.eventually ((w.opened.preimage
    (continuous_apply (1:Index))).eventually_mem hp.2.1.1),
    h.eventually ((w.window.preimage angular_smooth.continuous).eventually_mem hp.2.2)]
    with t ht ho hd
  exact ⟨ho,by rw [update_self]; exact lt_of_lt_of_le ht hp.2.1.2,hd⟩

lemma Window.deriv (w : Window O D) {f g : Coord → ℝ} (h : EqOn f g (Past O D))
    (k : Index) : EqOn (pd k f) (pd k g) (Past O D) := by
  intro z hz
  have ht := (hasDerivAt_update z k (z k)).continuousAt.tendsto
  rw [update_eq_self] at ht
  exact Filter.EventuallyEq.deriv_eq
    ((ht.eventually (w.past_open.eventually_mem hz)).mono fun _ h₁ => h h₁)

lemma Window.extend (w : Window O D) {f g : Coord → ℝ} (h : EqOn f g (Past O D))
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hp : p ∈ strip (O ∩ Iic 0) D) :
    f p = g p := h.closure hf.continuous hg.continuous (w.past_closure hp)

namespace Agrees
variable (h : Agrees O D G A H T)
include h

lemma restrict (hi : I ⊆ O) (hk : K ⊆ D) : Agrees I K G A H T :=
  fun i p ht hv ha => h i p (hi ht) hv (hk ha)

lemma trans (k : Agrees O D H T J W) : Agrees O D G A J W :=
  fun i p ht hv ha => ⟨(h i p ht hv ha).1.trans (k i p ht hv ha).1,
    (h i p ht hv ha).2.trans (k i p ht hv ha).2⟩

lemma metric (i : Bool) : EqOn (G i) (H i) (Past O D) :=
  fun p hp => (h i p hp.1 hp.2.1 hp.2.2).1

lemma potential (i : Bool) : EqOn (A i) (T i) (Past O D) :=
  fun p hp => (h i p hp.1 hp.2.1 hp.2.2).2

end Agrees

end Continuation
end NullPenrose.ShearedFit.RN.Pulse.Development
