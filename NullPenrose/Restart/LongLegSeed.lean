module

public import NullPenrose.Restart.CornerStereoPair
public import NullPenrose.Restart.LongLegOverlap

/-!
# Corner data for the incoming companion leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator
open GaugeData.Leg

open NullPenrose.Characteristic.Goursat.Chart
open Stereo

namespace LongLeg

open NullPenrose.Curvature (jacMat)

theorem Angular.static_pd (F : Angular) (i : Bool) (k : Index) (hk : k = 2 ∨ k = 3) :
    Companion.Static (pd k (F i)) := by
  intro p q hp hq
  have he : p k = q k := by rcases hk with rfl|rfl <;> assumption
  have hs : (fun t => F i (update p k t)) = fun t => F i (update q k t) := by
    funext t
    apply F.fixed
    · rcases hk with rfl|rfl <;> simp [hp]
    rcases hk with rfl|rfl <;> simp [hq]
  rw [pd,pd,hs,he]

namespace Data

variable (D : Data)

/-- The angular one-form has zero null components. The sign of P is the
outgoing convention, before reversal of the two null normals. -/
def seed (i : Bool) : Companion.Seed where
  s z := D.r₀^2 * σ (z 2) (z 3)^2
  p z := -(1 - D.M i z / D.r₀ + (D.G i z)^2 / D.r₀^2 + D.ν * D.r₀^2) / D.r₀
  θ _ := 2 / D.r₀
  P z := D.G i z / D.r₀^2
  a _ := 0
  b _ := 0
  e z := (1 / D.r₀ - 1 / D.R) * pd 2 (D.G i) z / 2
  f z := (1 / D.r₀ - 1 / D.R) * pd 3 (D.G i) z / 2
  pos _ := mul_pos (sq_pos_of_pos D.positive) (sq_pos_of_pos (scale_pos _ _))
  hs := contDiff_const.mul (Stereo.scale_smooth.pow 2)
  hp := (((contDiff_const.sub ((D.M.smooth i).div_const D.r₀)).add
    (((D.G.smooth i).pow 2).div_const _)).add contDiff_const).neg.div_const _
  hθ := contDiff_const
  hP := (D.G.smooth i).div_const _
  ha := contDiff_const
  hb := contDiff_const
  he := (contDiff_const.mul (pd_smooth (D.G.smooth i) 2)).div_const _
  hf := (contDiff_const.mul (pd_smooth (D.G.smooth i) 3)).div_const _
  ss p q h k := by simp only [h,k]
  sp p q h k := by simp only [D.M.fixed i p q h k,D.G.fixed i p q h k]
  sθ _ _ _ _ := rfl
  sP p q h k := by simp only [D.G.fixed i p q h k]
  sa _ _ _ _ := rfl
  sb _ _ _ _ := rfl
  se p q h k := by simp only [D.G.static_pd i 2 (.inl rfl) p q h k]
  sf p q h k := by simp only [D.G.static_pd i 3 (.inr rfl) p q h k]

variable {p : Coord} {i j : Bool}

theorem at_corner (i : Bool) (hu : p 1 = 0) (hv : p 0 = 0) :
    D.metric i p = metricTable 0 ((D.seed i).s p) ∧
    D.potential i p = 0 ∧
    GaugeData.Leg.expansion 1 0 (D.metric i p) (pdM (D.metric i) p) 1 = (D.seed i).p p ∧
    GaugeData.Leg.expansion 1 0 (D.metric i p) (pdM (D.metric i) p) 0 = (D.seed i).θ p ∧
    electric 1 0 (pdA (D.potential i) p) = (D.seed i).P p ∧
    D.η i p 2 = (D.seed i).e p ∧ D.η i p 3 = (D.seed i).f p := by
  have hr : p 0 ∈ D.interval := by rw [hv]; exact D.zero
  rw [D.potential_zero i hu,D.expansion i hu,D.theta i hu hr,D.electric_eq i hu]
  simp only [metric,D.height_eq i hu,trace,A,P,η,hv,D.r_zero,seed,and_self]

theorem seed_P_change (h : p ∈ Stereo.domain i j) :
    (D.seed j).P (Φ i j p) = (D.seed i).P p := by
  simp only [seed,D.G.overlap h]

theorem seed_p_change (h : p ∈ Stereo.domain i j) :
    (D.seed j).p (Φ i j p) = (D.seed i).p p := by
  simp only [seed,D.G.overlap h,D.M.overlap h]

theorem seed_s_change (h : p ∈ Stereo.domain i j) :
    metricTable 0 ((D.seed i).s p) =
      Rechart.pull (jacMat (Φ i j) p) (metricTable 0 ((D.seed j).s (Φ i j p))) :=
  metric_pull h _

def seed_eta (i : Bool) (p : Coord) : Coord :=
  ![0,0,(D.seed i).e p,(D.seed i).f p]

theorem seed_eta_eq (i : Bool) (p : Coord) (k : Index) :
    D.seed_eta i p k = (1 / D.r₀ - 1 / D.R) * pd k (D.G i) p / 2 := by
  fin_cases k <;> simp [seed_eta,seed,D.G.null_derivative i p 0 (.inl rfl),
    D.G.null_derivative i p 1 (.inr rfl)]

theorem seed_eta_change (h : p ∈ Stereo.domain i j) :
    D.seed_eta i p = Rechart.pullOne (Φ i j) (D.seed_eta j) p := by
  funext k
  rw [Rechart.pullOne_apply]
  simp only [D.seed_eta_eq,D.G.derivatives h,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem seed_mixed (i : Bool) (p : Coord) (k : Index) :
    pdM (D.metric i) p 1 0 k = 0 ∧ pdM (D.metric i) p 0 1 k = 0 := by
  refine ⟨D.mixed i p k,?_⟩
  rw [D.first]
  fin_cases k <;> rfl

/-- Corner readings required of a companion leg. All derivatives involving
the other generator are measured on their own target. -/
structure Opposite (H : Coord → Mat) (T : Coord → Coord) (i : Bool) (p : Coord) :
    Prop where
  metric : H p = metricTable 0 ((D.seed i).s p)
  potential : T p = 0
  expansion : GaugeData.Leg.expansion 0 1 (H p) (pdM H p) 1 = (D.seed i).p p
  transverse : GaugeData.Leg.expansion 0 1 (H p) (pdM H p) 0 = (D.seed i).θ p
  torsion : ∀ k ∈ screen 1 0, pdM H p 0 1 k = 0
  electric : GaugeData.Leg.electric 0 1 (pdA T p) = -(D.seed i).P p
  normal : pdA T p 1 0 = -(D.seed i).P p

theorem compatible {W : Set Plane} (hw : IsOpen W) {H : MetricFamily} {T : PotentialFamily}
    (h : ∀ i (p : Coord), p 0 = 0 → p 1 = 0 → (fromChart p).2.2 ∈ W → D.Opposite (H i) (T i) i p) :
    Compatible W D.metric H D.potential T := by
  intro i p hv hu hp
  obtain ⟨_,_,he,ht,hP,_⟩ := D.at_corner i hu hv
  have hh := h i p hv hu hp
  refine ⟨?_,he.trans hh.expansion.symm,ht.trans hh.transverse.symm,
    fun k hk => ⟨D.mixed i p k,hh.torsion k hk⟩,?_,?_⟩
  · filter_upwards [fromChart.continuous.snd.snd.continuousAt (hw.mem_nhds hp)] with q hq
    intro h₁ h₀
    have hc := h i q h₀ h₁ hq
    have heq := D.at_corner i h₁ h₀
    exact ⟨heq.1.trans hc.metric.symm,heq.2.1.trans hc.potential.symm⟩
  · rw [hh.electric,neg_neg, hP]
  rw [D.derivative i hu,hh.normal,hP]
  simp

theorem positive_screen {W : Set Plane} :
    ScreenPositive 1 0 D.interval W D.metric :=
  fun i _ hp => angularPositive_table (D.height_pos i hp.1)

theorem interval_contains (V : ℝ) : Icc 0 V ⊆ D.interval :=
  fun _ hv => lt_of_lt_of_le D.zero hv.1

end Data
end LongLeg
end NullPenrose.ShearedFit.RN.Pulse.Development
