module

public import NullPenrose.Restart.CornerActualLegCovariant
public import NullPenrose.Characteristic.QuasilinearUpperOriginalJets

/-!
# Metric and electromagnetic jets of the global field in the physical affine gauge
-/

@[expose] public section

namespace NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar

open Filter Topology Set Function
open scoped ContDiff

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open Transverse Chart Chart.TransverseFamily
open Leg (Parameters)
open NullPenrose.ShearedFit.RN
open Pulse.Development
open RadialChart (Index Mat pair)
open Matrix GaugeData.Leg NullPenrose.Curvature
open scoped Matrix.Norms.Operator

open Chart.Einstein

open Stereo Quasilinear.Wave

variable {Y E : OpenPartialHomeomorph Site Site} {w y : Bool → Slice → Value}
    {i j : Bool} {q : Slice} {ν a b d V : ℝ}

theorem pulled_maxwell (hY : Smooth Y) (hZ : Smooth Y.symm) (hw : Global.Coherent w)
    (hx : event i (toChart q) ∈ Y.source) (hj : Y (event i (toChart q)) ∈ valid j)
    (hs : ContDiffAt ℝ ∞ (w j) (fromChart (expression Y i j (toChart q))))
    (hp : Global.Physical ν (w j) (fromChart (expression Y i j (toChart q)))) :
    exterior (potential (pulled Y w i)) =ᶠ[𝓝 (toChart q)]
      pullMetric (expression Y i j) (exterior (potential (w j))) := by
  have he := hp.equations
  have hd := potential_smooth_at hs
  rw [to_from] at he hd
  exact (pulled_change hY hZ hw hx hj hs he.nonsingular).form_germ
    (potential_smooth_at (pulled_smooth hY hw hx hj hs)) hd (pulled_pair hY hw hx hj).2

/-- All components have their full physical jets, including derivatives
in directions transverse to the null hypersurface. -/
def Agreement (z w : Bool → Slice → Value) (s₀ : ℝ) (l : Sphere → ℝ) (i : Bool)
    (p : Spacetime) : Prop :=
  ∀ n, iteratedFDeriv ℝ n (metric (z i)) p =
      iteratedFDeriv ℝ n (pullMetric (old s₀ l i) (metric (w i))) p ∧
    iteratedFDeriv ℝ n (exterior (potential (z i))) p =
      iteratedFDeriv ℝ n (pullMetric (old s₀ l i) (exterior (potential (w i)))) p

variable {l u : Sphere → ℝ} {s₀ s₁ s₂ sTop δ s A H H' V' ε : ℝ} {U W O J : Set ℝ}
    {G : MetricFamily} {T : PotentialFamily} {D : Set Plane} {x : Plane}
    {χ : Bool → Spacetime → Spacetime} {L : Bool → LegJet Spacetime}

theorem agreement (hl : Factor l) (hu : Factor u) (h : Normalized w L ν a O J D G T χ)
    (hc : Collared h.long ν b d V y)
    (he : Diffeomorphism χ (sTop - s₀) l u D (Icc 0 V) δ U E)
    (hm : Margins (sTop - s₀) (sTop - s₁) A l u H H' V V')
    (ho : Icc 0 V ⊆ O) (hs₂ : s₂ < sTop)
    (hs : s ∈ Icc s₁ s₂) (i : Bool) (hx : x ∈ D) :
    Agreement (pulled (physical E s₀ hl).symm y) w s₀ l i (toChart (0,s,x)) := by
  let Z := (physical E s₀ hl).symm
  let q : Slice := (0,s,x)
  obtain ⟨hp,hx',ht⟩ := meets_strip hl hu he hm hs₂ hs (Stereo.point i x)
  have hev : event i (toChart q) = (0,s,Stereo.point i x) := by rw [event,from_to]
  have hd : event i (toChart q) ∈ Z.source := hev.symm ▸ hp
  have hj : Z (event i (toChart q)) ∈ valid i := by
    rw [hev,hx']
    exact Stereo.point_away _ _
  have hq : fromChart (expression Z i i (toChart q)) ∈ collar b d V univ := by
    rw [expression,Function.comp_apply,Function.comp_apply,hev,hx',coordinates,from_to]
    exact ⟨⟨hc.negative,hc.positive⟩,ht,mem_univ _⟩
  obtain ⟨h₁,h₂⟩ := physical_smooth (s₀ := s₀) hl he
  have hg := (pulled_pair h₂ hc.coherent hd hj).1
  have hf := pulled_maxwell h₂ h₁ hc.coherent hd hj (hc.smooth i _ hq) (hc.physical i _ hq)
  intro n
  obtain ⟨hm',hf'⟩ := physical_jets hl h hc hu he hm ho hs₂ hs i hx n
  exact ⟨(hg.iteratedFDeriv ℝ n).eq_of_nhds.trans hm',
         (hf.iteratedFDeriv ℝ n).eq_of_nhds.trans hf'⟩

theorem physical_solution (hl : Factor l) (hu : Factor u)
    (h : Normalized w (reversed w (sTop - s₀) l u) ν a O J D G T χ)
    (hc : Collared h.long ν b d V y)
    (hm : Margins (sTop - s₀) (sTop - s₁) A l u H H' V V')
    (ho : Icc 0 V ⊆ O) (hs₂ : s₂ < sTop) :
    ∃ ε W z, Icc s₁ s₂ ⊆ W ∧ Solved ν ε W z ∧
      ∀ s ∈ Icc s₁ s₂, ∀ i x, x ∈ D → Agreement z w s₀ l i (toChart (0,s,x)) := by
  obtain ⟨δ,U,E,he,ε,W,hW⟩ := physical_collar h hl hu hm ho hs₂ hc.negative hc.positive
  exact ⟨ε,W,_,hW.contains,hW.solved hc,
    fun _ hs i _ hx => agreement hl hu h hc he hm ho hs₂ hs i hx⟩


end

end NullPenrose.Characteristic.Goursat.Crossing.Upper.Graph.Collar
