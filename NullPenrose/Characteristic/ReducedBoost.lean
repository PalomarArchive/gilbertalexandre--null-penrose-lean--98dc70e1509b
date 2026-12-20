module

public import NullPenrose.Characteristic.ReducedWeight

/-!
# Weights of connection, Ricci and Maxwell terms on a null leg
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace NullPenrose.ShearedFit.RN.Pulse.Development

open RadialChart Matrix Set Filter Topology Function
open scoped ContDiff Matrix.Norms.Operator

namespace GaugeData

/-- Support of the metric, inverse and reference connection at a null leg.
For the two orientations one takes index weights `(-1,1,0,0)` and
`(1,-1,0,0)`, respectively. -/
structure WeightedLeg (B : GaugeData) (w : Index → ℤ) (p : Coord) (G I : Mat) : Prop where
  lower : ∀ i, -1 ≤ w i
  metric : ∀ i j, G i j ≠ 0 → w i + w j = 0
  inverse : ∀ i j, I i j ≠ 0 → w i + w j = 0
  background : ∀ m k l, B.D p m k l ≠ 0 → w m = w k + w l

structure JetPath (w : Index → ℤ) (K : ℤ)
    (dG : ℝ → Index → Mat) (dA : ℝ → Mat) : Prop where
  nonneg : 0 ≤ K
  metric : ∀ k i j, Weight K (w k + w i + w j) (fun t => dG t k i j)
  potential : ∀ i j, Weight K (w i + w j) (fun t => dA t i j)

namespace WeightedLeg

variable {B : GaugeData} {w : Index → ℤ} {p : Coord} {G I : Mat}
  {K : ℤ} {dG : ℝ → Index → Mat} {dA : ℝ → Mat}
  (L : WeightedLeg B w p G I) (J : JetPath w K dG dA)
include L J

lemma inverseVariation (x i j : Index) :
    Weight K (w x - w i - w j) (fun t => dInv I (dG t) x i j) := by
  simp only [dInv, Matrix.neg_apply, Matrix.mul_apply]
  refine Weight.neg (Weight.sum fun k => Weight.restrictR fun hk =>
    Weight.sum fun l => Weight.restrictL fun hl => ?_)
  have h₁ := L.inverse k j hk
  have h₂ := L.inverse i l hl
  exact (J.metric x l k).reweight (by omega)

lemma connection (k i j : Index) :
    Weight K (w i + w j - w k) (fun t => gamma I (dG t) k i j) := by
  simp only [gamma, Matrix.of_apply]
  refine Weight.div (Weight.sum fun l => Weight.restrictL fun hl => ?_) _
  have h := L.inverse k l hl
  exact ((J.metric i l j).reweight (by omega) |>.add
    ((J.metric j l i).reweight (by omega))).sub ((J.metric l i j).reweight (by omega))

lemma variation (x k i j : Index) :
    SourceWeight K (w x + w i + w j - w k)
      (fun t => gamma (dInv I (dG t) x) (dG t) k i j) := by
  simp only [gamma, Matrix.of_apply]
  refine SourceWeight.div (SourceWeight.sum fun l => ?_) _
  have h := ((J.metric i l j).add ((J.metric j l i).reweight (by omega))).sub
    ((J.metric l i j).reweight (by omega))
  exact ((L.inverseVariation J x k l).mul h J.nonneg).reweight (by omega)

lemma ricci (i j : Index) : SourceWeight K (w i + w j) (fun t => ricciFirst I (dG t) i j) := by
  simp only [ricciFirst, quadratic, Matrix.of_apply, RadialChart.contraction]
  refine ((SourceWeight.sum fun k => (L.variation J k k i j).reweight (by omega)).sub
    (SourceWeight.sum fun k => (L.variation J j k k i).reweight (by omega))).add
      (SourceWeight.sum fun k => ?_)
  have h : Weight K (w k) (fun t => ∑ l, gamma I (dG t) l l k) :=
    Weight.sum fun l => (L.connection J l l k).reweight (by omega)
  exact (((L.connection J k i j).mul h J.nonneg).reweight (by omega)).sub
    (SourceWeight.sum fun l => ((L.connection J k j l).mul (L.connection J l i k)
      J.nonneg).reweight (by omega))

omit L in
lemma field (i j : Index) : Weight K (w i + w j) (fun t => (dA t - (dA t)ᵀ) i j) :=
  (J.potential i j).sub ((J.potential j i).reweight (by omega))

lemma fieldUp (i j : Index) :
    Weight K (-w i - w j) (fun t => (I * (dA t - (dA t)ᵀ) * Iᵀ) i j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Weight.sum fun k => Weight.restrictR fun hk =>
    Weight.sum fun l => Weight.restrictL fun hl => ?_
  have h₁ := L.inverse j k hk
  have h₂ := L.inverse i l hl
  exact (field J l k).reweight (by omega)

lemma fieldMixed (i j : Index) :
    Weight K (w i - w j) (fun t => ((dA t - (dA t)ᵀ) * I) i j) := by
  simp only [Matrix.mul_apply]
  refine Weight.sum fun l => Weight.restrictR fun hl => ?_
  have h := L.inverse l j hl
  exact (field J i l).reweight (by omega)

lemma stress (i j : Index) :
    SourceWeight K (w i + w j) (fun t => stressFirst G I (dA t - (dA t)ᵀ) i j) := by
  simp only [stressFirst, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  refine SourceWeight.smul (SourceWeight.sub ?_ (SourceWeight.restrictR fun h => ?_)) _
  · exact SourceWeight.sum fun k =>
      ((L.fieldMixed J i k).mul (field J j k) J.nonneg).reweight (by omega)
  · have he := L.metric i j h
    exact SourceWeight.div (SourceWeight.sum fun k => SourceWeight.sum fun l =>
      ((field J k l).mul (L.fieldUp J k l) J.nonneg).reweight (by omega)) _

lemma maxwell (i : Index) :
    SourceWeight K (w i) (fun t => maxwellFirst I (dG t) (dA t - (dA t)ᵀ) i) := by
  unfold maxwellFirst
  refine SourceWeight.sum fun x => SourceWeight.sum fun y =>
    SourceWeight.restrictL fun h => SourceWeight.sum fun m => ?_
  have hs := L.inverse x y h
  exact (((L.connection J m x y).mul (field J m i) J.nonneg).reweight (by omega)).add
    (((L.connection J m x i).mul (field J y m) J.nonneg).reweight (by omega))

end WeightedLeg

end GaugeData

end NullPenrose.ShearedFit.RN.Pulse.Development
