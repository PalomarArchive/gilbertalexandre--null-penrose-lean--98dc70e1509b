module

public import NullPenrose.Characteristic.ReducedBoost

/-!
# Triangularity of the full reduced equations on a canonical null leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

namespace WeightedLeg

variable {B : GaugeData} {w : Index → ℤ} {p : Coord} {G I : Mat}
  {K : ℤ} {dG : ℝ → Index → Mat} {dA : ℝ → Mat}
  (L : WeightedLeg B w p G I) (J : JetPath w K dG dA)
include L J

lemma metricD (k l i : Index) :
    Weight K (w k + w l + w i) (fun t => B.Dg p G (dG t) k l i) := by
  have h (m i : Index) : Weight K (w m + w i) (fun _ => G m i) := by
    by_cases hz : G m i = 0
    · rw [hz]; exact Weight.zero
    · exact Weight.const _ (by have := L.metric m i hz; omega)
  unfold Dg
  refine (J.metric k l i).sub (Weight.sum fun m => Weight.add
    (Weight.restrictL fun h₁ => ?_) (Weight.restrictL fun h₂ => ?_))
  · have he := L.background m k l h₁
    exact (h m i).reweight (by omega)
  · have he := L.background m k i h₂
    exact (h l m).reweight (by omega)

lemma potentialD (A : Coord) (k l : Index) :
    Weight K (w k + w l) (fun t => B.Da p A (dA t) k l) := by
  unfold Da
  refine (J.potential k l).sub (Weight.sum fun m => Weight.restrictL fun h => ?_)
  exact Weight.const _ (by rw [← L.background m k l h]; exact L.lower m)

lemma metricCorrection (x k l i : Index) :
    SourceWeight K (w x + w k + w l + w i)
      (fun t => B.connectionG p G (dG t) x k l i) := by
  unfold connectionG
  refine SourceWeight.neg (SourceWeight.sum fun m => SourceWeight.add
    (SourceWeight.add (SourceWeight.const _) (SourceWeight.restrictL fun h₁ => ?_))
    (SourceWeight.add (SourceWeight.const _) (SourceWeight.restrictL fun h₂ => ?_)))
  · have he := L.background m k l h₁
    exact (J.metric x m i).source.reweight (by omega)
  · have he := L.background m k i h₂
    exact (J.metric x l m).source.reweight (by omega)

lemma potentialCorrection (A : Coord) (x k l : Index) :
    SourceWeight K (w x + w k + w l) (fun t => B.connectionA p A (dA t) x k l) := by
  unfold connectionA
  refine SourceWeight.neg (SourceWeight.sum fun m =>
    SourceWeight.add (SourceWeight.const _) (SourceWeight.restrictL fun h => ?_))
  have he := L.background m k l h
  exact (J.potential x m).source.reweight (by omega)

lemma wave (i : Index) : Weight K (w i) (fun t => B.waveGauge p G I (dG t) i) := by
  unfold waveGauge
  refine Weight.sub (Weight.sum fun k => Weight.sum fun l =>
    Weight.restrictL fun h => ?_) (Weight.const _ (L.lower i))
  have he := L.inverse k l h
  exact ((L.metricD J k l i).reweight (by omega)).sub
    (((L.metricD J i k l).div 2).reweight (by omega))

lemma waveVariation (x i : Index) :
    SourceWeight K (w x + w i) (fun t => B.waveFirst p G I (dG t) x i) := by
  unfold waveFirst
  refine SourceWeight.sub (SourceWeight.sum fun k => SourceWeight.sum fun l =>
    SourceWeight.add ?_ (SourceWeight.restrictL fun h => ?_)) (SourceWeight.const _)
  · have h := (L.metricD J k l i).sub (((L.metricD J i k l).div 2).reweight (by omega))
    exact ((L.inverseVariation J x k l).mul h J.nonneg).reweight (by omega)
  · have he := L.inverse k l h
    exact ((L.metricCorrection J x k l i).reweight (by omega)).sub
      (((L.metricCorrection J x i k l).div 2).reweight (by omega))

lemma covariant (x i : Index) :
    SourceWeight K (w x + w i) (fun t => B.covFirst p G I (dG t) x i) := by
  unfold covFirst
  exact (L.waveVariation J x i).sub (SourceWeight.sum fun k =>
    ((L.connection J k x i).mul (L.wave J k) J.nonneg).reweight (by omega))

lemma lorenz (A : Coord) (i : Index) :
    SourceWeight K (w i) (fun t => B.lorenzFirst p I A (dG t) (dA t) i) := by
  unfold lorenzFirst
  refine SourceWeight.sub (SourceWeight.sum fun k => SourceWeight.sum fun l =>
    SourceWeight.add ?_ (SourceWeight.restrictL fun h => ?_)) (SourceWeight.const _)
  · exact ((L.inverseVariation J i k l).mul (L.potentialD J A k l) J.nonneg).reweight (by omega)
  · have he := L.inverse k l h
    exact (L.potentialCorrection J A i k l).reweight (by omega)

theorem metric_source (ν : ℝ) (A : Coord) (i j : Index) :
    SourceWeight K (w i + w j) (fun t => B.rhsG ν p G I A (dG t) (dA t) i j) := by
  unfold rhsG
  exact (((((L.ricci J i j).add (SourceWeight.const _)).sub (L.stress J i j)).smul _).sub
    (L.covariant J i j)).sub ((L.covariant J j i).reweight (by omega))

theorem potential_source (A : Coord) (i : Index) :
    SourceWeight K (w i) (fun t => B.rhsA p G I A (dG t) (dA t) i) :=
  (L.maxwell J i).sub (L.lorenz J A i)

theorem metric_affine (ν : ℝ) (A : Coord) (i j : Index) (h : w i + w j + 1 ≤ K) :
    LinearAlong (fun t => B.rhsG ν p G I A (dG t) (dA t) i j) :=
  (L.metric_source J ν A i j).affine h

theorem potential_affine (A : Coord) (i : Index) (h : w i + 1 ≤ K) :
    LinearAlong (fun t => B.rhsA p G I A (dG t) (dA t) i) :=
  (L.potential_source J A i).affine h

end WeightedLeg

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
