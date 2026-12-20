module

public import NullPenrose.Characteristic.LegQuadratic

/-!
# Tangential differentiation of matching data on either null axis
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData.Leg

variable {u v i j k : Index} {g g₀ : Coord → Mat} {p : Coord} {Ω : Set Coord}

lemma Through.equal (T : Through u Ω p) (hk : k ≠ u) {f f₀ : Coord → ℝ} {d d₀ : ℝ}
    (hd : Directional p k f d) (hd₀ : Directional p k f₀ d₀)
    (he : EqOn f f₀ Ω) (hp : p ∈ Ω) : d = d₀ := by
  exact sub_eq_zero.mp (T.constant hk (hd.sub hd₀) (c := 0)
    (fun z hz => sub_eq_zero.mpr (he hz)) hp)

lemma Through.partial (T : Through u Ω p) (hk : k ≠ u) {f f₀ : Coord → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf₀ : ContDiff ℝ ∞ f₀)
    (he : EqOn f f₀ Ω) (hp : p ∈ Ω) : pd k f p = pd k f₀ p :=
  T.equal hk (Directional.of_smooth hf k) (Directional.of_smooth hf₀ k) he hp

/-- The fields agree on a leg and the transverse corrections are confined
to positive weights. This allows changes in the incoming second form. -/
structure Joined (u v : Index) (g g₀ : Coord → Mat) (Ω : Set Coord) : Prop where
  smooth : matrixSmooth g
  reference : matrixSmooth g₀
  through : ∀ z ∈ Ω, Through u Ω z
  same : EqOn g g₀ Ω
  matching : ∀ z ∈ Ω, Matched u v (g z) (pdM g z) (pdM g₀ z)
  affine : ∀ z ∈ Ω, pdM g₀ z u v v = 0

theorem joined_of_prescribed {B : GaugeData} {a₀ : Coord → Coord}
    (hg : matrixSmooth g) (hg₀ : matrixSmooth g₀) (hs : ∀ z, (g z).IsSymm)
    (hs₀ : ∀ z, (g₀ z).IsSymm) (hT : ∀ z ∈ Ω, Through u Ω z)
    (hP : ∀ z ∈ Ω, Prescription u v B g₀ a₀ z)
    (hG : EqOn g g₀ Ω) (hm : ∀ z ∈ Ω, ∀ i, i ≠ u → pdM g z u v i = pdM g₀ z u v i) :
    Joined u v g g₀ Ω := by
  refine ⟨hg,hg₀,hT,hG,?_,fun z hz => (hP z hz).affine⟩
  intro z hz
  have hl (q : Coord) (hq : q ∈ Ω) : NullBlock u v (g q) := by
    rw [hG hq]; exact (hP q hq).block
  refine ⟨blockJet hg hs hl hz (hT z hz),?_,?_,hm z hz⟩
  · rw [hG hz]
    exact blockJet hg₀ hs₀ (fun q hq => (hP q hq).block) hz (hT z hz)
  intro k hk
  ext i j
  exact (hT z hz).partial hk (hg i j) (hg₀ i j)
    (fun q hq => congrFun (congrFun (hG hq) i) j) hz

def mixed (u v : Index) (g : Coord → Mat) (p : Coord) (i j : Index) :=
  pd v (fun z => form (pdM g z) u i j) p

lemma mixed_eq (hg : matrixSmooth g) (u v i j : Index) (p : Coord) :
    mixed u v g p i j = pd v (fun z => pdM g z u i j) p / 2 :=
  ((Directional.of_smooth (p := p) (pdM_smooth hg u i j) v).div_const 2).pd_eq

lemma gamma_directional (hg : matrixSmooth g) (hu : IsUnit (g p)) (x k i j : Index) :
    Directional p x (fun z => christoffel g z k i j) ((metricJet g p).gammaDiff x k i j) :=
  gamma_diff hg hu x k i j

namespace Joined

variable (J : Joined u v g g₀ Ω) (hp : p ∈ Ω)
include J hp

lemma unit : IsUnit (g p) := (J.matching p hp).left.unit

lemma unit₀ : IsUnit (g₀ p) := (J.same hp) ▸ J.unit hp

lemma trace_pd (i : Index) (hi : i ≠ u) (j : Index) (hj : j ≠ u) :
    RadialChart.gradient (christoffel g) p i j =
      RadialChart.gradient (christoffel g₀) p i j := by
  have he : EqOn (fun z => RadialChart.contraction (christoffel g z) i)
      (fun z => RadialChart.contraction (christoffel g₀ z) i) Ω := by
    intro z hz
    change RadialChart.contraction (gamma (g z)⁻¹ (pdM g z)) i =
      RadialChart.contraction (gamma (g₀ z)⁻¹ (pdM g₀ z)) i
    rw [← J.same hz, (J.matching z hz).trace_tangent hi]
  have hd := Directional.sum (fun k => gamma_directional J.smooth (J.unit hp) j k k i)
  have hd₀ := Directional.sum (fun k => gamma_directional J.reference (J.unit₀ hp) j k k i)
  exact hd.pd_eq.trans (((J.through p hp).equal hj hd hd₀ he hp).trans hd₀.pd_eq.symm)

lemma screen_pd (hi : i ∈ screen u v) (hj : j ∈ screen u v) (hk : k ∈ screen u v) :
    pd k (fun z => christoffel g z k i j) p = pd k (fun z => christoffel g₀ z k i j) p := by
  have hd := gamma_directional J.smooth (J.unit hp) k k i j
  have hd₀ := gamma_directional J.reference (J.unit₀ hp) k k i j
  refine hd.pd_eq.trans (Eq.trans ?_ hd₀.pd_eq.symm)
  refine (J.through p hp).equal (mem_screen.mp hk).1 hd hd₀ ?_ hp
  intro z hz
  change gamma (g z)⁻¹ (pdM g z) k i j = gamma (g₀ z)⁻¹ (pdM g₀ z) k i j
  rw [← J.same hz, (J.matching z hz).connection_angular hk (mem_screen.mp hi).1
    (mem_screen.mp hj).1]

lemma generator_pd (hi : i ∈ screen u v) (hj : j ∈ screen u v) :
    pd v (fun z => christoffel g z v i j) p = mixed u v g p i j ∧
    pd v (fun z => christoffel g₀ z v i j) p = mixed u v g₀ p i j := by
  have aux {f : Coord → Mat} (hf : matrixSmooth f)
      (h : ∀ z ∈ Ω, BlockJet u v (f z) (pdM f z)) :
      pd v (fun z => christoffel f z v i j) p = mixed u v f p i j := by
    have hd := gamma_directional hf (h p hp).unit v v i j
    have hd' := (Directional.of_smooth (p := p) (pdM_smooth hf u i j) v).div_const 2
    exact hd.pd_eq.trans (((J.through p hp).equal (h p hp).distinct.symm hd hd'
      (fun z hz => (h z hz).normal_v hi hj) hp).trans hd'.pd_eq.symm)
  refine ⟨aux J.smooth (fun z hz => (J.matching z hz).left),aux J.reference ?_⟩
  intro z hz
  rw [← J.same hz]; exact (J.matching z hz).right

end Joined

end GaugeData.Leg

end NullPenrose.ShearedFit.RN.Pulse.Development
