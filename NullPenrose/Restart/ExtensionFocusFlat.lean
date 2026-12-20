module

public import NullPenrose.Restart.ExtensionFocusResidual
public import NullPenrose.Restart.ExtensionJets

/-!
# Preservation of the complete smooth jet on the incoming side

The known open side includes all transverse coordinates. A correction
constant in the transverse coordinate that vanishes along the known leg
leaves every ambient derivative intact, including at the common cut.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData GaugeData.Leg

namespace ExtensionFocus

set_option maxHeartbeats 500000

variable {u v i j : Index} {G : Mat} {H : Index → Mat}
  {g : Coord → Mat} {p : Coord} {Ω : Set Coord} {f : Coord → ℝ}

open NullPenrose.Characteristic.Goursat.Chart Stereo Continuation

variable {O : Set ℝ} {D : Set Plane}

lemma component_eq {a b : Coord → ℝ} (w : Window O D)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (he : EqOn a b (Past O D)) (n : ℕ) (hp : p ∈ strip (O ∩ Iic 0) D) :
    iteratedFDeriv ℝ n a p = iteratedFDeriv ℝ n b p := by
  refine EqOn.closure (s := Past O D) ?_
    (ha.continuous_iteratedFDeriv (m := n) (by simp))
    (hb.continuous_iteratedFDeriv (m := n) (by simp)) (w.past_closure hp)
  intro q hq
  have h : a =ᶠ[𝓝 q] b := (w.past_open.eventually_mem hq).mono fun _ hz => he hz
  exact (h.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds

theorem flat (w : Window O D) (hg : matrixSmooth g) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ q ∈ Past O D, f q = 0) (hp : p ∈ strip (O ∩ Iic 0) D)
    (n : ℕ) (i j : Index) :
    iteratedFDeriv ℝ n (fun z => vary g f z i j) p =
      iteratedFDeriv ℝ n (fun z => g z i j) p := by
  refine component_eq w (smooth hg hf 0 1 i j) (hg i j) ?_ n hp
  intro q hq
  exact congrArg (fun M : Mat => M i j) (eq_of_zero (u:=0) (v:=1) (g:=g) (hz q hq))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Bool → Coord → E} {F : Bool → Force E}

theorem past_zero (w : Window O D)
    (P : Paths O D F Y) (h : ∀ i, Smooth (F i) O D)
    (hz : StartsFlat O D F) (hc : Convex ℝ O) (i : Bool) (L : E →L[ℝ] ℝ)
    (q : Coord) (hq : q ∈ Past O D) :
    L (Y i q) = 0 := by
  rw [P.vertical, P.past h hz hc w.zero i _
    (point_mem (show q 1 ∈ O ∩ Iic 0 from ⟨hq.1,hq.2.1.le⟩) hq.2.2),map_zero]

theorem flat_paths (w : Window O D) (hg : matrixSmooth g)
    (P : Paths O D F Y) (h : ∀ i, Smooth (F i) O D)
    (hz : StartsFlat O D F) (hc : Convex ℝ O) (i : Bool)
    (L : E →L[ℝ] ℝ) (hp : p ∈ strip (O ∩ Iic 0) D)
    (n : ℕ) (a b : Index) :
    iteratedFDeriv ℝ n (fun z => vary g (fun t => L (Y i t)) z a b) p =
      iteratedFDeriv ℝ n (fun z => g z a b) p := by
  exact flat w hg (L.contDiff.comp (P.smooth i)) (past_zero w P h hz hc i L) hp n a b

theorem agrees (w : Window O D) (G : MetricFamily) (A : PotentialFamily)
    (P : Paths O D F Y) (h : ∀ i, Smooth (F i) O D)
    (hz : StartsFlat O D F) (hc : Convex ℝ O) (L : E →L[ℝ] ℝ) :
    Agrees O D (fun i => vary (G i) (fun z => L (Y i z))) A G A := by
  intro i q ht hv hd
  exact ⟨eq_of_zero (past_zero w P h hz hc i L q ⟨ht,hv,hd⟩),rfl⟩

end ExtensionFocus

end NullPenrose.ShearedFit.RN.Pulse.Development
