module

public import NullPenrose.Characteristic.QuasilinearUpperReturnJets
public import NullPenrose.Restart.CornerActualLegCoordinate

/-!
# Metric and Maxwell jets in the original affine parameter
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

namespace Graph.Collar

variable {E Y : OpenPartialHomeomorph Site Site} {j : Bool}
  {l u : Stereo.Sphere → ℝ} {s₀ s₁ s₂ sTop δ : ℝ} {U : Set ℝ}

theorem expression_inverse_smooth (h : Smooth Y.symm) (hp : event i p ∈ Y.source)
    (hy : Y (event i p) ∈ valid i) :
    ContDiffAt ℝ ∞ (expression Y.symm i i) (expression Y i i p) := by
  refine expression_smooth h ?_ ?_
  · rw [event_expression hy]
    exact Y.map_source hp
  rw [event_expression hy,Y.left_inv hp]
  exact event_mem _ _

theorem expression_right (hp : event i p ∈ Y.source) (hy : Y (event i p) ∈ valid i) :
    expression Y i i ∘ expression Y.symm i i =ᶠ[𝓝 (expression Y i i p)] id := by
  apply expression_left (Y := Y.symm)
  · rw [event_expression hy]
    exact Y.map_source hp
  rw [event_expression hy,Y.left_inv hp]
  exact event_mem _ _

abbrev old (s₀ : ℝ) (l : Stereo.Sphere → ℝ) (i : Bool) : Spacetime → Spacetime :=
  coordinates i ∘ oldCoordinates s₀ l ∘ event i

theorem physical_comp (s₀ : ℝ) (hl : Factor l)
    (hp : event i p ∈ (physical E s₀ hl).target)
    (hy : (physical E s₀ hl).symm (event i p) ∈ valid i) :
    expression E i i ∘ expression (physical E s₀ hl).symm i i =ᶠ[𝓝 p] old s₀ l i := by
  let Y := (physical E s₀ hl).symm
  have ht := (Y.continuousAt hp).tendsto.comp ((event_continuous i).tendsto p)
  filter_upwards [ht.eventually ((valid_open i).eventually_mem hy),
    (event_continuous i).continuousAt.eventually (Y.open_source.eventually_mem hp)] with q hv hq
  change Y (event i q) ∈ valid i at hv
  change coordinates i (E (event i (coordinates i (Y (event i q))))) =
    coordinates i (oldCoordinates s₀ l (event i q))
  rw [event_coordinates hv]
  have h₁ : parameter s₀ hl (event i q) ∈ E.target := hq.2
  exact congrArg (coordinates i) (E.right_inv h₁)

variable {K : Set ℝ} (hl : Factor l)
  (he : Diffeomorphism χ (sTop - s₀) l u D K δ U E)
include he

theorem Diffeomorphism.return_change
    (hp : event i p ∈ (physical E s₀ hl).target)
    (hy : (physical E s₀ hl).symm (event i p) ∈ valid i)
    (hx : expression (physical E s₀ hl).symm i i p ∈ LegStrip 1 0 K D) :
    χ i ∘ expression (physical E s₀ hl).symm i i =ᶠ[𝓝 p] old s₀ l i := by
  have hs := expression_smooth (physical_smooth hl he).2 hp hy
  exact (Filter.EventuallyEq.comp_tendsto (he.charts i _ hx).symm hs.continuousAt.tendsto).trans
    (physical_comp s₀ hl hp hy)

theorem Diffeomorphism.return_jets
    (h : Normalized w L ν a O J D G A χ)
    (hc : Collared h.long ν b d V y)
    (hK : K ⊆ O) (hp : event i p ∈ (physical E s₀ hl).target)
    (hy : (physical E s₀ hl).symm (event i p) ∈ valid i)
    (hx : expression (physical E s₀ hl).symm i i p ∈ LegStrip 1 0 K D)
    (hv : expression (physical E s₀ hl).symm i i p 0 ∈ Ioo 0 V) (n : ℕ) :
    iteratedFDeriv ℝ n (pullMetric (expression (physical E s₀ hl).symm i i) (metric (y i))) p =
      iteratedFDeriv ℝ n (pullMetric (old s₀ l i) (metric (w i))) p ∧
    iteratedFDeriv ℝ n (pullMetric (expression (physical E s₀ hl).symm i i)
      (exterior (potential (y i)))) p =
      iteratedFDeriv ℝ n (pullMetric (old s₀ l i) (exterior (potential (w i)))) p :=
  h.return_jets hc i (strip_mono _ _ hK Subset.rfl hx) hv
    (expression_smooth (physical_smooth hl he).2 hp hy)
    (expression_inverse_smooth (Y := (physical E s₀ hl).symm) (physical_smooth hl he).1
      hp hy).continuousAt
    (expression_left hp hy).eq_of_nhds (expression_right hp hy)
    (he.return_change hl hp hy hx) n

omit he in
theorem physical_jets {A₀ H H' V' s : ℝ} {x : Plane}
    (h : Normalized w L ν a O J D G A χ) (hc : Collared h.long ν b d V y)
    (hu : Factor u) (he : Diffeomorphism χ (sTop - s₀) l u D (Icc 0 V) δ U E)
    (hm : Margins (sTop - s₀) (sTop - s₁) A₀ l u H H' V V')
    (hO : Icc 0 V ⊆ O) (hs₂ : s₂ < sTop)
    (hs : s ∈ Icc s₁ s₂) (i : Bool) (hx : x ∈ D) (n : ℕ) :
    iteratedFDeriv ℝ n (pullMetric (expression (physical E s₀ hl).symm i i) (metric (y i)))
      (toChart (0,s,x)) =
      iteratedFDeriv ℝ n (pullMetric (old s₀ l i) (metric (w i))) (toChart (0,s,x)) ∧
    iteratedFDeriv ℝ n (pullMetric (expression (physical E s₀ hl).symm i i)
      (exterior (potential (y i)))) (toChart (0,s,x)) =
      iteratedFDeriv ℝ n (pullMetric (old s₀ l i) (exterior (potential (w i))))
        (toChart (0,s,x)) := by
  obtain ⟨hp,heq,ht⟩ := meets_strip hl hu he hm hs₂ hs (Stereo.point i x)
  have hev : event i (toChart (0,s,x)) = (0,s,Stereo.point i x) := by rw [event,from_to]
  have hX : expression (physical E s₀ hl).symm i i (toChart (0,s,x)) =
      toChart (0,(sTop-s) / u (Stereo.point i x),x) := by
    simp only [expression,Function.comp_apply,hev,heq,coordinates,localData,Stereo.angular_point]
  apply he.return_jets hl h hc hO
  · rwa [hev]
  · rw [hev,heq]
    exact Stereo.point_away i x
  · rw [hX]
    exact ⟨rfl,Ioo_subset_Icc_self ht,by rw [from_to];exact hx⟩
  rw [hX]
  exact ht

end Graph.Collar

end NullPenrose.Characteristic.Goursat.Crossing.Upper
